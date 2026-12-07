//! What the prompt shows. In the scrollback: each line entered and what it gave, value and
//! type, errors and findings as the renderer writes them. At the bottom, redrawn in place: the
//! input, highlighted; a quiet status line; a panel for completions or the loaded file's
//! errors. Knows the session's answers, the renderer and ratatui; holds no state. Over 300
//! lines: the bottom area, and one text per kind of answer.

use std::{ops::Range, path::Path, time::Duration};

use ansi_to_tui::IntoText;
use ratatui::{
    Frame,
    layout::{Constraint, Layout, Position, Rect},
    style::{Modifier, Style, Stylize},
    text::{Line, Span, Text},
    widgets::Paragraph,
};

use super::{
    command::HELP,
    worker::{Done, Standing},
};
use nagelfluh_core::data::Names;

use crate::{
    language::{Completion, TokenKind},
    parse::{
        MAIN, Ran, listing, main_of, print_type, print_type_with, print_with, record,
        render_errors, render_findings_with, render_warnings,
    },
    session::{Answer, Change, Entered, Line as SessionLine, SessionError, StatementKind, Status},
};

/// Lines of the bottom area: the input, the status line, the panel.
pub const INPUT_LINES: u16 = 3;
pub const PANEL_LINES: u16 = 2;
pub const HEIGHT: u16 = INPUT_LINES + 1 + PANEL_LINES;

/// The prompt, and what continues it on the lines after the first.
const PROMPT: &str = "› ";
const CONTINUED: &str = "  ";

/// How long an evaluation runs before the status line says so.
pub const SHOWN_AFTER: Duration = Duration::from_millis(200);

fn quiet() -> Style {
    Style::new().dark_gray()
}

/// What the bottom area shows.
pub struct Bottom<'a> {
    pub input: &'a str,
    pub cursor: usize,
    pub highlights: &'a [(Range<usize>, TokenKind)],
    pub standing: &'a Standing,
    pub evaluating: Option<Duration>,
    pub message: Option<&'a str>,
    pub completions: &'a [Completion],
}

/// Draws the bottom area into `frame`.
pub fn draw(frame: &mut Frame, bottom: &Bottom) {
    let [input, status, panel] = Layout::vertical([
        Constraint::Length(INPUT_LINES),
        Constraint::Length(1),
        Constraint::Length(PANEL_LINES),
    ])
    .areas(frame.area());
    let (lines, (line, column)) = input_lines(bottom.input, bottom.cursor, bottom.highlights);
    let scroll = (line as u16).saturating_sub(INPUT_LINES - 1);
    frame.render_widget(Paragraph::new(lines).scroll((scroll, 0)), input);
    let width = PROMPT.chars().count() as u16 + column as u16;
    frame.set_cursor_position(Position::new(
        input.x + width,
        input.y + line as u16 - scroll,
    ));
    frame.render_widget(status_line(bottom, status.width), status);
    frame.render_widget(panel_text(bottom), panel);
}

/// The input as lines with the prompt, highlighted, and the cursor's line and column.
fn input_lines(
    input: &str,
    cursor: usize,
    highlights: &[(Range<usize>, TokenKind)],
) -> (Vec<Line<'static>>, (usize, usize)) {
    let mut lines = Vec::new();
    let mut at = (0, 0);
    let mut start = 0;
    for (index, text) in input.split('\n').enumerate() {
        let end = start + text.len();
        if (start..=end).contains(&cursor) {
            at = (index, input[start..cursor].chars().count());
        }
        let lead = if index == 0 { PROMPT } else { CONTINUED };
        let mut spans = vec![Span::styled(lead, quiet())];
        spans.extend(highlighted(input, start..end, highlights));
        lines.push(Line::from(spans));
        start = end + 1;
    }
    (lines, at)
}

/// The text of `range` in `input` as spans, each highlight in its style.
fn highlighted(
    input: &str,
    range: Range<usize>,
    highlights: &[(Range<usize>, TokenKind)],
) -> Vec<Span<'static>> {
    let mut spans = Vec::new();
    let mut at = range.start;
    let inside = highlights
        .iter()
        .filter(|(span, _)| span.start >= range.start && span.end <= range.end);
    for (span, kind) in inside {
        if span.start < at {
            continue;
        }
        spans.push(Span::raw(input[at..span.start].to_owned()));
        spans.push(Span::styled(input[span.clone()].to_owned(), style(*kind)));
        at = span.end;
    }
    spans.push(Span::raw(input[at..range.end].to_owned()));
    spans
}

/// The style of a kind of token: quiet colours, as an editor's.
fn style(kind: TokenKind) -> Style {
    match kind {
        TokenKind::Keyword => Style::new().magenta(),
        TokenKind::Comment => quiet(),
        TokenKind::Text => Style::new().green(),
        TokenKind::Number => Style::new().cyan(),
        TokenKind::Operator => Style::new(),
        TokenKind::Given | TokenKind::Parameter => Style::new().add_modifier(Modifier::ITALIC),
        TokenKind::Definition => Style::new().blue(),
        TokenKind::BaseType => Style::new().yellow(),
    }
}

/// The loaded file, the stale lines, and on the right what is running or a message.
fn status_line(bottom: &Bottom, width: u16) -> Line<'static> {
    let standing = bottom.standing;
    let mut left = vec![name_of(standing.loaded.as_deref())];
    if standing.stale > 0 {
        left.push(format!("{} stale", standing.stale));
    }
    if standing.broken.is_some() {
        left.push("file has errors".into());
    }
    let left = left.join(" · ");
    let right = match (bottom.message, bottom.evaluating) {
        (Some(message), _) => message.to_owned(),
        (None, Some(running)) if running >= SHOWN_AFTER => {
            format!("evaluating {:.1}s · Ctrl-C stops", running.as_secs_f32())
        }
        _ => String::new(),
    };
    let gap = (width as usize).saturating_sub(left.chars().count() + right.chars().count());
    Line::styled(format!("{left}{}{right}", " ".repeat(gap)), quiet())
}

fn name_of(path: Option<&Path>) -> String {
    let name = path.and_then(Path::file_name);
    name.map_or("no file".into(), |name| name.to_string_lossy().into_owned())
}

/// The completions, else the first error of a loaded file that does not check.
fn panel_text(bottom: &Bottom) -> Paragraph<'static> {
    if !bottom.completions.is_empty() {
        let labels: Vec<&str> = bottom
            .completions
            .iter()
            .map(|c| c.label.as_str())
            .collect();
        return Paragraph::new(Line::styled(labels.join("  "), quiet()));
    }
    let Some(broken) = &bottom.standing.broken else {
        return Paragraph::new("");
    };
    let first = broken
        .errors
        .first()
        .map(ToString::to_string)
        .unwrap_or_else(|| "does not check".into());
    Paragraph::new(Line::styled(
        format!("{first} · :errors"),
        Style::new().red(),
    ))
}

/// What reports call the session's file, whose lines count those of the loaded file first.
const SESSION: &str = "session";

/// An entered line as the scrollback keeps it.
pub fn entered(input: &str, highlights: &[(Range<usize>, TokenKind)]) -> Text<'static> {
    Text::from(input_lines(input, input.len(), highlights).0)
}

/// What a job gave, for the scrollback; nothing for a quiet one that changed nothing to tell.
pub fn done(done: &Done) -> Text<'static> {
    match done {
        Done::Entered(Ok(entered)) => entered_text(entered),
        Done::Typed(Ok(answer), spelled) => typed(answer, *spelled),
        Done::Changed(Ok(changes)) => changes_text(changes),
        Done::Browsed(modules, Ok(answer)) => browsed(modules, answer),
        Done::Shown(text) => Text::from(text.clone()),
        Done::Saved(Ok(path)) => note(&format!("wrote {}", path.display())),
        Done::Saved(Err(error)) => Text::styled(error.clone(), Style::new().red()),
        Done::Checked(Ok(answer)) => checked(answer),
        Done::Ran(Ok(answer)) => ran(answer),
        Done::Errors(Some(answer)) => answer_problems(answer),
        Done::Errors(None) => Text::styled("no errors", quiet()),
        Done::Stale(lines) => stale(lines),
        Done::Entered(Err(error))
        | Done::Typed(Err(error), _)
        | Done::Changed(Err(error))
        | Done::Browsed(_, Err(error))
        | Done::Checked(Err(error))
        | Done::Ran(Err(error)) => session_error(error),
    }
}

/// `:help`.
pub fn help() -> Text<'static> {
    let lines = HELP.iter().map(|(command, words)| {
        Line::from(vec![
            Span::raw(format!("{command:<14}")),
            Span::styled(*words, quiet()),
        ])
    });
    Text::from(lines.collect::<Vec<_>>())
}

/// A quiet line of text.
pub fn note(text: &str) -> Text<'static> {
    Text::styled(text.to_owned(), quiet())
}

fn entered_text(entered: &Entered) -> Text<'static> {
    match entered {
        Entered::Term(answer) => answered(None, answer),
        Entered::Kept {
            name,
            kind,
            answer,
            changes,
        } => {
            let mut text = match kind {
                StatementKind::Use => Text::from(Line::from(vec![
                    Span::styled(name.clone(), Style::new().blue()),
                    Span::styled(" module", quiet()),
                ])),
                StatementKind::Definition => answered(Some(name), answer),
            };
            text.lines.extend(changes_text(changes).lines);
            text
        }
        Entered::Refused(answer) => answer_problems(answer),
    }
}

/// `value :: Type`, after `name =` for a definition, then its warnings; the problems when it
/// does not check.
fn answered(name: Option<&str>, answer: &Answer) -> Text<'static> {
    if !answer.checks() {
        return answer_problems(answer);
    }
    let mut text = Text::from(value_line(name, answer));
    text.lines.extend(warned(answer).lines);
    text
}

/// The warnings of an answer, as the renderer writes them.
fn warned(answer: &Answer) -> Text<'static> {
    let rendered = render_warnings(SESSION, &answer.source, &answer.warnings);
    rendered.into_text().unwrap_or_else(|_| Text::raw(rendered))
}

/// What `nf check` prints of the session: each given and each entry with its type.
fn checked(answer: &Answer) -> Text<'static> {
    let (Some(parsed), Some(root), true) = (&answer.parsed, &answer.type_of, answer.checks())
    else {
        return answer_problems(answer);
    };
    let lines = listing(parsed, root, &answer.names());
    let mut text = Text::from(lines.into_iter().map(Line::raw).collect::<Vec<_>>());
    text.lines.extend(warned(answer).lines);
    text
}

/// What `nf run` prints of the session: its `main`, or why there is none.
fn ran(answer: &Answer) -> Text<'static> {
    if !answer.checks() {
        return answer_problems(answer);
    }
    let givens = answer
        .parsed
        .as_ref()
        .map_or(0, |parsed| parsed.givens.len());
    if givens > 0 {
        return note(&format!("{givens} argument(s) not supplied"));
    }
    match answer.value.as_ref().and_then(main_of) {
        Some(main) => Text::raw(print_with(&main, &answer.names())),
        None => note(&format!("no {MAIN}")),
    }
}

/// `value :: Type`, after `name =` for a definition.
/// A value that is a function is shown by its type alone, `name :: Type`: its body is how it
/// was written, which the line above shows.
fn value_line(name: Option<&str>, answer: &Answer) -> Line<'static> {
    let shown = answer
        .value
        .as_ref()
        .filter(|value| !value.takes_arguments());
    let mut spans = Vec::new();
    match (name, shown) {
        (Some(name), Some(_)) => {
            spans.push(Span::styled(format!("{name} = "), Style::new().blue()))
        }
        (Some(name), None) => spans.push(Span::styled(name.to_owned(), Style::new().blue())),
        (None, _) => {}
    }
    if let Some(value) = shown {
        spans.push(Span::raw(print_with(value, &answer.names())));
    }
    if let Some(type_of) = &answer.type_of {
        let type_text = print_type_with(type_of, &answer.names());
        let gap = if spans.is_empty() { "" } else { " " };
        spans.push(Span::styled(format!("{gap}:: {type_text}"), quiet()));
    }
    Line::from(spans)
}

/// `:: Type`, with the names in scope unless `spelled` out.
fn typed(answer: &Answer, spelled: bool) -> Text<'static> {
    let names = match spelled {
        true => Names::default(),
        false => answer.names(),
    };
    match (answer.checks(), &answer.type_of) {
        (true, Some(type_of)) => {
            Text::styled(format!(":: {}", print_type_with(type_of, &names)), quiet())
        }
        _ => answer_problems(answer),
    }
}

/// Every module used, then every name defined with its type.
fn browsed(modules: &[String], answer: &Answer) -> Text<'static> {
    let modules = modules.iter().map(|name| {
        Line::from(vec![
            Span::styled(name.clone(), Style::new().blue()),
            Span::styled(" module", quiet()),
        ])
    });
    let fields = answer
        .type_of
        .as_ref()
        .and_then(record::fields)
        .unwrap_or_default();
    let lines = fields.iter().map(|(name, type_of)| {
        Line::from(vec![
            Span::styled(name.clone(), Style::new().blue()),
            Span::styled(format!(" :: {}", print_type(type_of)), quiet()),
        ])
    });
    Text::from(modules.chain(lines).collect::<Vec<_>>())
}

fn stale(lines: &[SessionLine]) -> Text<'static> {
    let mut text = Text::default();
    for line in lines {
        text.lines.push(Line::raw(line.statement.text.clone()));
        if let Status::Stale(answer) = &line.status {
            text.lines.extend(answer_problems(answer).lines);
        }
    }
    text
}

/// What changed, a quiet line each.
fn changes_text(changes: &[Change]) -> Text<'static> {
    let line = |change: &Change| match change {
        Change::FileBroken(_) => "file has errors".to_owned(),
        Change::Stale { name, .. } => format!("{name} stale"),
        Change::ChecksAgain { name, type_of } => format!("{name} :: {}", print_type(type_of)),
        Change::Retyped { name, type_of } => format!("{name} :: {}", print_type(type_of)),
    };
    let lines = changes
        .iter()
        .map(|change| Line::styled(line(change), quiet()));
    Text::from(lines.collect::<Vec<_>>())
}

/// The syntax errors of an answer, else its findings, as the renderer writes them.
fn answer_problems(answer: &Answer) -> Text<'static> {
    let rendered = match &answer.parsed {
        Some(parsed) if answer.errors.is_empty() => render_findings_with(
            SESSION,
            &answer.source,
            parsed,
            &answer.findings,
            Ran::OnTypes,
            Some(&answer.seen),
        ),
        _ => render_errors(SESSION, &answer.source, &answer.errors),
    };
    rendered.into_text().unwrap_or_else(|_| Text::raw(rendered))
}

fn session_error(error: &SessionError) -> Text<'static> {
    match error {
        SessionError::Broken { answer, .. } => answer_problems(answer),
        other => Text::styled(other.to_string(), Style::new().red()),
    }
}

/// Lines `text` takes at `width`, wrapped.
pub fn height(text: &Text<'static>, width: u16) -> u16 {
    let wrapped = Paragraph::new(text.clone()).wrap(ratatui::widgets::Wrap { trim: false });
    u16::try_from(wrapped.line_count(width)).unwrap_or(u16::MAX)
}

/// Renders `text` wrapped into `area` of a buffer.
pub fn render(text: Text<'static>, area: Rect, buffer: &mut ratatui::buffer::Buffer) {
    use ratatui::widgets::Widget;
    let wrapped = Paragraph::new(text).wrap(ratatui::widgets::Wrap { trim: false });
    wrapped.render(area, buffer);
}
