//! Edits of a program as rewrites of its text. Each is a pure function from a source and an edit
//! to a new source, which changes only the bytes the edit concerns (comments, spacing and order
//! stay), and which is checked before it is returned: an edit that would not type-check is an
//! error, and the caller's file stays as it was.
//! Over 300 lines: one rewrite per kind of edit, each a short function over the outline.

use std::ops::Range;

use nagelfluh_module::{Type, Value as ModuleValue};

use crate::{
    editor::RESULT,
    environment::Environment,
    hole::HOLE,
    parse::{Call, Outline, outline},
    scene::editor_graph,
};

/// One edit, naming definitions by name (`RESULT` for the result) and arguments by position.
#[derive(Debug, Clone, PartialEq)]
pub enum Edit {
    /// Sets a literal or a knob's literal to `value`.
    SetValue {
        definition: String,
        argument: usize,
        value: f32,
    },
    /// A literal argument becomes a knob.
    ToKnob { definition: String, argument: usize },
    /// A knob argument becomes its literal.
    FromKnob { definition: String, argument: usize },
    /// The argument becomes the name of `source`, which must be defined before.
    Connect {
        definition: String,
        argument: usize,
        source: String,
    },
    /// The argument becomes `previous` if given, else the parameter's default as a knob, else a
    /// hole.
    Disconnect {
        definition: String,
        argument: usize,
        previous: Option<String>,
    },
    /// A new definition applying `callee`: numbers as knobs at their defaults, an input of a
    /// base type the one given or definition of that type, else a hole.
    Add { callee: String },
    /// Removes a definition; where it was read there is a hole.
    Delete { definition: String },
    /// Renames a definition and every use of it.
    Rename { from: String, to: String },
    /// In the value of `definition`, every use of the definition `from` becomes `source`: a
    /// cable dropped on a row of an expression node.
    Replace {
        definition: String,
        from: String,
        source: String,
    },
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum EditError {
    #[error("{0}")]
    Syntax(String),
    #[error("no definition {0}")]
    NoDefinition(String),
    #[error("{0} is not one call")]
    NotACall(String),
    #[error("{definition} has no argument {argument}")]
    NoArgument { definition: String, argument: usize },
    #[error("{0} is not a number")]
    NotANumber(String),
    #[error("{0} is not a knob")]
    NotAKnob(String),
    #[error("{from} reads something defined after {target}")]
    DefinedLater { from: String, target: String },
    #[error("{0} is taken")]
    Taken(String),
    #[error("no declaration {0}")]
    NoDeclaration(String),
    #[error("{0}")]
    Type(String),
}

/// The source after `edit`, checked; or why the edit cannot be made.
pub fn apply(source: &str, edit: &Edit, environment: &Environment) -> Result<String, EditError> {
    let outline = outline(source).map_err(syntax)?;
    let edited = match edit {
        Edit::SetValue {
            definition,
            argument,
            value,
        } => set_value(source, &outline, definition, *argument, *value)?,
        Edit::ToKnob {
            definition,
            argument,
        } => to_knob(source, &outline, definition, *argument)?,
        Edit::FromKnob {
            definition,
            argument,
        } => from_knob(source, &outline, definition, *argument)?,
        Edit::Connect {
            definition,
            argument,
            source: from,
        } => connect(source, definition, *argument, from)?,
        Edit::Disconnect {
            definition,
            argument,
            previous,
        } => disconnect(
            source,
            &outline,
            definition,
            *argument,
            previous.as_deref(),
            environment,
        )?,
        Edit::Add { callee } => add(source, &outline, callee, environment)?,
        Edit::Delete { definition } => delete(source, &outline, definition)?,
        Edit::Rename { from, to } => rename(source, &outline, from, to)?,
        Edit::Replace {
            definition,
            from,
            source: with,
        } => replace(source, definition, from, with)?,
    };
    editor_graph(&edited, environment).map_err(|e| EditError::Type(e.to_string()))?;
    Ok(edited)
}

/// The first of a source's syntax errors.
fn syntax(errors: Vec<crate::parse::SyntaxError>) -> EditError {
    EditError::Syntax(
        errors
            .first()
            .map_or("syntax error".into(), |e| e.message.clone()),
    )
}

/// `source` with `span` replaced by `text`.
fn replaced(source: &str, span: Range<usize>, text: &str) -> String {
    let mut edited = source.to_owned();
    edited.replace_range(span, text);
    edited
}

/// The call of a definition (or the result) and the span of its argument.
fn argument_span(
    outline: &Outline,
    definition: &str,
    argument: usize,
) -> Result<Range<usize>, EditError> {
    let call = call_of(outline, definition)?;
    call.arguments
        .get(argument)
        .cloned()
        .ok_or(EditError::NoArgument {
            definition: definition.into(),
            argument,
        })
}

fn call_of<'o>(outline: &'o Outline, definition: &str) -> Result<&'o Call, EditError> {
    let call = if definition == RESULT {
        outline.result_call.as_ref()
    } else {
        let found = outline.definitions.iter().find(|d| d.name == definition);
        found
            .ok_or_else(|| EditError::NoDefinition(definition.into()))?
            .call
            .as_ref()
    };
    call.ok_or_else(|| EditError::NotACall(definition.into()))
}

/// The span of the number literal in an argument (`0.3`, or the `0.3` of `knob 0.3 (..)`), and
/// whether it is a knob.
fn literal_in(source: &str, span: &Range<usize>) -> Option<(Range<usize>, bool)> {
    let text = &source[span.clone()];
    let (offset, knob) = match text.strip_prefix("knob") {
        Some(rest) => (
            span.start + 4 + (rest.len() - rest.trim_start().len()),
            true,
        ),
        None => (span.start, false),
    };
    let rest = &source[offset..span.end];
    let length = rest
        .find(|c: char| !(c.is_ascii_digit() || c == '.' || c == '-'))
        .unwrap_or(rest.len());
    rest[..length].parse::<f32>().ok()?;
    Some((offset..offset + length, knob))
}

/// A number as a literal of the same kind as `like` (whole when it has no point).
fn literal_text(value: f32, like: &str) -> Result<String, EditError> {
    crate::knob::literal(value, !like.contains('.'))
        .ok_or_else(|| EditError::NotANumber(format!("{value}")))
}

fn set_value(
    source: &str,
    outline: &Outline,
    definition: &str,
    argument: usize,
    value: f32,
) -> Result<String, EditError> {
    let span = argument_span(outline, definition, argument)?;
    let (literal, knob) = literal_in(source, &span)
        .ok_or_else(|| EditError::NotANumber(source[span.clone()].into()))?;
    let text = literal_text(value, &source[literal.clone()])?;
    // A negative argument needs parentheses; after `knob` it does not.
    let text = if value < 0.0 && !knob {
        format!("({text})")
    } else {
        text
    };
    Ok(replaced(source, literal, &text))
}

fn to_knob(
    source: &str,
    outline: &Outline,
    definition: &str,
    argument: usize,
) -> Result<String, EditError> {
    let span = argument_span(outline, definition, argument)?;
    match literal_in(source, &span) {
        Some((literal, false)) if literal == span => {
            Ok(replaced(source, span.start..span.start, "knob "))
        }
        _ => Err(EditError::NotANumber(source[span].into())),
    }
}

fn from_knob(
    source: &str,
    outline: &Outline,
    definition: &str,
    argument: usize,
) -> Result<String, EditError> {
    let span = argument_span(outline, definition, argument)?;
    match literal_in(source, &span) {
        Some((literal, true)) => {
            let text = source[literal].to_owned();
            Ok(replaced(source, span, &text))
        }
        _ => Err(EditError::NotAKnob(source[span].into())),
    }
}

/// The source with the definition `from` written before `target`: as it is when it already is,
/// else its statement moved up to just before `target`'s. Refused when `from` reads a definition
/// written from `target` on, which would then come after it.
fn defined_before(source: &str, from: &str, target: &str) -> Result<String, EditError> {
    let outline = outline(source).map_err(syntax)?;
    let position = |name: &str| outline.definitions.iter().position(|d| d.name == name);
    let from_at = position(from).ok_or_else(|| EditError::NoDefinition(from.into()))?;
    let to_at = match position(target) {
        Some(to_at) if target != RESULT && from_at >= to_at => to_at,
        _ => return Ok(source.to_owned()),
    };
    let moved = &outline.definitions[from_at];
    let reads_between = outline.definitions[to_at..from_at].iter().any(|d| {
        let uses = crate::parse::uses_of(source, &d.name).unwrap_or_default();
        uses.iter().any(|u| moved.value_span.contains(&u.start))
    });
    if from_at == to_at || reads_between {
        return Err(EditError::DefinedLater {
            from: from.into(),
            target: target.into(),
        });
    }
    let statement = moved.statement_span.clone();
    // The separator after the statement goes with it: its newline, or one space on a shared line.
    let end = statement.end + usize::from(source[statement.end..].starts_with(['\n', ' ']));
    let text = format!("{}\n", &source[statement.clone()]);
    let at = outline.definitions[to_at].statement_span.start;
    let mut edited = source.to_owned();
    edited.replace_range(statement.start..end, "");
    edited.insert_str(at, &text);
    Ok(edited)
}

fn connect(
    source: &str,
    definition: &str,
    argument: usize,
    from: &str,
) -> Result<String, EditError> {
    let source = defined_before(source, from, definition)?;
    let outline = crate::parse::outline(&source).map_err(syntax)?;
    let span = argument_span(&outline, definition, argument)?;
    Ok(replaced(&source, span, from))
}

fn disconnect(
    source: &str,
    outline: &Outline,
    definition: &str,
    argument: usize,
    previous: Option<&str>,
    environment: &Environment,
) -> Result<String, EditError> {
    let span = argument_span(outline, definition, argument)?;
    let text = match previous {
        Some(text) => text.to_owned(),
        None => {
            let call = call_of(outline, definition)?;
            // A function definition's parameter has no declared default.
            let Some(constant) = environment.constant(&call.head) else {
                return Ok(replaced(source, span, HOLE));
            };
            let parameter =
                constant
                    .constant
                    .parameters
                    .get(argument)
                    .ok_or(EditError::NoArgument {
                        definition: definition.into(),
                        argument,
                    })?;
            default_knob(&parameter.ty, parameter.control.default.as_ref())
        }
    };
    Ok(replaced(source, span, &text))
}

/// A parameter's default as a knob.
fn default_knob(ty: &Type, default: Option<&ModuleValue>) -> String {
    let number = default.and_then(|d| d.numbers().map(|n| n[0]));
    match (ty, number) {
        (Type::Nat, Some(x)) => knob(x, true),
        (Type::Num(_), Some(x)) => knob(x, false),
        _ => HOLE.into(),
    }
}

/// A knob at `value`, written the way the lexer reads it back; a hole for a value with no
/// literal.
fn knob(value: f32, whole: bool) -> String {
    crate::knob::literal(value, whole).map_or_else(|| HOLE.into(), |text| format!("knob {text}"))
}

/// What an input of base type `ty` is connected to when a node is added: the one given or
/// definition of that type, if there is exactly one; else a hole. Conservative on purpose: two
/// candidates, or none, leave the choice to the person.
fn only_of_type(source: &str, ty: &str, environment: &Environment) -> String {
    let givens = environment.givens_of_type(ty);
    let definitions: Vec<String> = editor_graph(source, environment)
        .map(|graph| {
            graph
                .nodes
                .into_iter()
                .filter(|node| node.ty == ty && node.key != RESULT)
                .map(|node| node.key)
                .collect()
        })
        .unwrap_or_default();
    match (givens.as_slice(), definitions.as_slice()) {
        ([one], []) | ([], [one]) => one.clone(),
        _ => HOLE.into(),
    }
}

fn add(
    source: &str,
    outline: &Outline,
    callee: &str,
    environment: &Environment,
) -> Result<String, EditError> {
    let constant = environment
        .constant(callee)
        .ok_or_else(|| EditError::NoDeclaration(callee.into()))?;
    let mut arguments = Vec::new();
    for parameter in &constant.constant.parameters {
        let argument = match &parameter.ty {
            Type::Named { name, .. } => only_of_type(source, name, environment),
            ty => default_knob(ty, parameter.control.default.as_ref()),
        };
        let argument = if argument.contains(' ') {
            format!("({argument})")
        } else {
            argument
        };
        arguments.push(argument);
    }
    let taken = |name: &str| {
        outline.definitions.iter().any(|d| d.name == name)
            || environment.lookup(name, 0..0).is_some()
    };
    let name = (1..)
        .map(|n| format!("{callee}_{n}"))
        .find(|n| !taken(n))
        .expect("a free name");
    let statement = format!("{name} = {callee} {};", arguments.join(" "));
    Ok(match outline.definitions.last() {
        Some(last) => replaced(
            source,
            last.statement_span.end..last.statement_span.end,
            &format!("\n{statement}"),
        ),
        None => replaced(
            source,
            outline.result.start..outline.result.start,
            &format!("{statement}\n"),
        ),
    })
}

/// The spans of every use of `name` as a name (not a field after a dot), in the whole source.
fn uses(source: &str, name: &str) -> Vec<Range<usize>> {
    let identifier = |c: char| c.is_alphanumeric() || c == '_';
    source
        .match_indices(name)
        .map(|(at, _)| at..at + name.len())
        .filter(|span| {
            let before = source[..span.start].chars().next_back();
            let after = source[span.end..].chars().next();
            before.is_none_or(|c| !identifier(c) && c != '.')
                && after.is_none_or(|c| !identifier(c))
        })
        .filter(|span| !in_comment(source, span.start))
        .collect()
}

/// Whether `at` is inside a `//` comment.
fn in_comment(source: &str, at: usize) -> bool {
    let line_start = source[..at].rfind('\n').map_or(0, |i| i + 1);
    source[line_start..at].contains("//")
}

fn delete(source: &str, outline: &Outline, definition: &str) -> Result<String, EditError> {
    let found = outline
        .definitions
        .iter()
        .find(|d| d.name == definition)
        .ok_or_else(|| EditError::NoDefinition(definition.into()))?;
    let statement = found.statement_span.clone();
    let end = statement.end + usize::from(source[statement.end..].starts_with('\n'));
    // Every use of it becomes a hole, then the statement goes: one edit.
    let uses = crate::parse::uses_of(source, definition).map_err(syntax)?;
    let mut edited = source.to_owned();
    let mut cut = Some(statement.start..end);
    for span in uses.into_iter().rev() {
        if let Some(statement) = cut.clone().filter(|s| s.start > span.start) {
            edited.replace_range(statement, "");
            cut = None;
        }
        if !(statement.start..end).contains(&span.start) {
            edited.replace_range(span, HOLE);
        }
    }
    if let Some(statement) = cut {
        edited.replace_range(statement, "");
    }
    Ok(edited)
}

fn rename(source: &str, outline: &Outline, from: &str, to: &str) -> Result<String, EditError> {
    if !outline.definitions.iter().any(|d| d.name == from) {
        return Err(EditError::NoDefinition(from.into()));
    }
    if !uses(source, to).is_empty() {
        return Err(EditError::Taken(to.into()));
    }
    let spans = crate::parse::uses_of(source, from).map_err(syntax)?;
    let mut edited = source.to_owned();
    for span in spans.into_iter().rev() {
        edited.replace_range(span, to);
    }
    Ok(edited)
}

fn replace(source: &str, definition: &str, from: &str, with: &str) -> Result<String, EditError> {
    let source = &defined_before(source, with, definition)?;
    let outline = &crate::parse::outline(source).map_err(syntax)?;
    let value = match definition == RESULT {
        true => outline.result.clone(),
        false => outline
            .definitions
            .iter()
            .find(|d| d.name == definition)
            .ok_or_else(|| EditError::NoDefinition(definition.into()))?
            .value_span
            .clone(),
    };
    let spans = crate::parse::uses_of(source, from).map_err(syntax)?;
    let mut edited = source.to_owned();
    for span in spans.into_iter().rev().filter(|s| value.contains(&s.start)) {
        edited.replace_range(span, with);
    }
    Ok(edited)
}
