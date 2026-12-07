//! What is being typed: text over one or more lines, the cursor in it, and the history of what
//! was entered, walked with up and down. When Enter sends it and when it opens a new line is
//! `complete`. Knows text; nothing of a terminal or of nagelfluh's grammar beyond brackets.

/// The text, and the cursor as a byte offset in it, always on a character boundary.
#[derive(Default, Debug)]
pub struct Input {
    text: String,
    cursor: usize,
    history: Vec<String>,
    /// Where in the history up and down are, and what was typed before walking it.
    walking: Option<(usize, String)>,
}

impl Input {
    /// An empty input with `history`, oldest first.
    pub fn with_history(history: Vec<String>) -> Input {
        Input {
            history,
            ..Input::default()
        }
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn cursor(&self) -> usize {
        self.cursor
    }

    pub fn is_empty(&self) -> bool {
        self.text.is_empty()
    }

    pub fn history(&self) -> &[String] {
        &self.history
    }

    pub fn insert(&mut self, text: &str) {
        self.text.insert_str(self.cursor, text);
        self.cursor += text.len();
        self.walking = None;
    }

    pub fn backspace(&mut self) {
        if let Some(before) = self.text[..self.cursor].chars().next_back() {
            self.cursor -= before.len_utf8();
            self.text.remove(self.cursor);
        }
    }

    pub fn delete(&mut self) {
        if self.cursor < self.text.len() {
            self.text.remove(self.cursor);
        }
    }

    pub fn left(&mut self) {
        if let Some(before) = self.text[..self.cursor].chars().next_back() {
            self.cursor -= before.len_utf8();
        }
    }

    pub fn right(&mut self) {
        if let Some(after) = self.text[self.cursor..].chars().next() {
            self.cursor += after.len_utf8();
        }
    }

    /// To the start of the cursor's line.
    pub fn home(&mut self) {
        self.cursor = self.line_start();
    }

    /// To the end of the cursor's line.
    pub fn end(&mut self) {
        let rest = &self.text[self.cursor..];
        self.cursor += rest.find('\n').unwrap_or(rest.len());
    }

    /// Deletes from the cursor to the end of its line.
    pub fn kill_line(&mut self) {
        let rest = &self.text[self.cursor..];
        let end = self.cursor + rest.find('\n').unwrap_or(rest.len());
        self.text.replace_range(self.cursor..end, "");
    }

    pub fn clear(&mut self) {
        self.text.clear();
        self.cursor = 0;
        self.walking = None;
    }

    /// Up a line, or on the first line to what was entered before.
    pub fn up(&mut self) {
        if self.text[..self.cursor].contains('\n') {
            self.vertical(-1);
            return;
        }
        let at = match &self.walking {
            Some((at, _)) => at.checked_sub(1),
            None => self.history.len().checked_sub(1),
        };
        if let Some(at) = at {
            let typed = self
                .walking
                .take()
                .map_or(self.text.clone(), |(_, typed)| typed);
            self.show(self.history[at].clone());
            self.walking = Some((at, typed));
        }
    }

    /// Down a line, or on the last line to what was entered after, and past the newest back to
    /// what was typed.
    pub fn down(&mut self) {
        if self.text[self.cursor..].contains('\n') {
            self.vertical(1);
            return;
        }
        let Some((at, typed)) = self.walking.take() else {
            return;
        };
        match self.history.get(at + 1) {
            Some(newer) => {
                self.show(newer.clone());
                self.walking = Some((at + 1, typed));
            }
            None => self.show(typed),
        }
    }

    /// The text taken out to be entered, and kept in the history unless it repeats the last.
    pub fn take(&mut self) -> String {
        let text = std::mem::take(&mut self.text);
        self.cursor = 0;
        self.walking = None;
        if !text.trim().is_empty() && self.history.last() != Some(&text) {
            self.history.push(text.clone());
        }
        text
    }

    /// The word before the cursor and where it starts: what a completion replaces.
    pub fn word(&self) -> (usize, &str) {
        let before = &self.text[..self.cursor];
        let start = before
            .rfind(|c: char| !(c.is_alphanumeric() || c == '_'))
            .map_or(0, |at| {
                at + before[at..].chars().next().map_or(1, char::len_utf8)
            });
        (start, &before[start..])
    }

    /// Replaces the word before the cursor with `with`.
    pub fn complete_word(&mut self, with: &str) {
        let (start, _) = self.word();
        self.text.replace_range(start..self.cursor, with);
        self.cursor = start + with.len();
    }

    fn show(&mut self, text: String) {
        self.cursor = text.len();
        self.text = text;
    }

    fn line_start(&self) -> usize {
        self.text[..self.cursor].rfind('\n').map_or(0, |at| at + 1)
    }

    /// The cursor `by` lines down, at the same column or the line's end.
    fn vertical(&mut self, by: isize) {
        let column = self.text[self.line_start()..self.cursor].chars().count();
        let starts: Vec<usize> = std::iter::once(0)
            .chain(self.text.match_indices('\n').map(|(at, _)| at + 1))
            .collect();
        let line = starts
            .iter()
            .rposition(|start| *start <= self.cursor)
            .unwrap_or(0);
        let Some(target) = line.checked_add_signed(by).filter(|t| *t < starts.len()) else {
            return;
        };
        let start = starts[target];
        let line_text = self.text[start..].split('\n').next().unwrap_or("");
        let offset: usize = line_text.chars().take(column).map(char::len_utf8).sum();
        self.cursor = start + offset;
    }
}

/// Whether `text` is whole, to be entered: its brackets close, and a definition ends with `;`.
pub fn complete(text: &str) -> bool {
    let mut depth: isize = 0;
    let mut in_text = false;
    let mut escaped = false;
    for c in text.chars() {
        match (in_text, escaped, c) {
            (true, false, '\\') => escaped = true,
            (true, false, '"') => in_text = false,
            (true, ..) => escaped = false,
            (false, _, '"') => in_text = true,
            (false, _, '(' | '{') => depth += 1,
            (false, _, ')' | '}') => depth -= 1,
            _ => {}
        }
    }
    let trimmed = text.trim_end();
    depth <= 0 && !in_text && (!defines(trimmed) || trimmed.ends_with(';'))
}

/// Whether `text` starts as a statement that ends in `;`: `let name =`, `mod`, `use`.
fn defines(text: &str) -> bool {
    let rest = text.trim_start();
    let keyword = |word: &str| {
        rest.strip_prefix(word)
            .is_some_and(|after| after.starts_with(' '))
    };
    if keyword("mod") || keyword("use") || keyword("native") {
        return true;
    }
    let Some(rest) = rest.strip_prefix("let ") else {
        return false;
    };
    let rest = rest.trim_start();
    let name_end = rest
        .find(|c: char| !(c.is_alphanumeric() || c == '_'))
        .unwrap_or(rest.len());
    let after = rest[name_end..].trim_start();
    let after = after
        .strip_prefix("::")
        .map_or(after, |typed| typed.find('=').map_or("", |at| &typed[at..]));
    name_end > 0 && after.starts_with('=') && !after.starts_with("=>") && !after.starts_with("==")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_definition_is_complete_with_its_semicolon() {
        assert!(!complete("let a = 1"));
        assert!(complete("let a = 1;"));
        assert!(complete("f 2"));
        assert!(complete("let f = x => x;"));
    }

    #[test]
    fn open_brackets_are_not_complete() {
        assert!(!complete("(1, 2"));
        assert!(complete("(1, 2)"));
        assert!(complete("\"(\""));
    }

    #[test]
    fn up_and_down_walk_the_history_and_come_back() {
        let mut input = Input::with_history(vec!["one".into(), "two".into()]);
        input.insert("typed");
        input.up();
        assert_eq!(input.text(), "two");
        input.up();
        assert_eq!(input.text(), "one");
        input.down();
        input.down();
        assert_eq!(input.text(), "typed");
    }

    #[test]
    fn a_word_is_completed_in_place() {
        let mut input = Input::default();
        input.insert("std.da 2");
        for _ in 0..2 {
            input.left();
        }
        assert_eq!(input.word(), (4, "da"));
        input.complete_word("data");
        assert_eq!(input.text(), "std.data 2");
    }
}
