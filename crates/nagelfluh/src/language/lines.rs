//! Places in a text as an editor counts them: a line, and a column in UTF-16 code units (what the
//! language server protocol counts by default), to and from the byte offsets the reader uses.
//! The one place that knows about lines and UTF-16; knows nothing of nagelfluh.

use crate::parse::Span;

/// A place as an editor names it: the line and the column, both from 0, the column in UTF-16
/// code units.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place {
    pub line: u32,
    pub column: u32,
}

/// One line's part of a span: where it starts and how many UTF-16 code units it covers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stretch {
    pub start: Place,
    pub length: u32,
}

/// A text with where each of its lines starts.
pub struct Lines<'a> {
    text: &'a str,
    /// The byte offset each line starts at; the first is 0.
    starts: Vec<usize>,
}

impl<'a> Lines<'a> {
    pub fn new(text: &'a str) -> Lines<'a> {
        let after_newlines = text.match_indices('\n').map(|(at, _)| at + 1);
        let starts = std::iter::once(0).chain(after_newlines).collect();
        Lines { text, starts }
    }

    /// The place of a byte offset. An offset past the end, or inside a character, is taken as
    /// the next character boundary before it.
    pub fn place(&self, offset: usize) -> Place {
        let offset = self.boundary(offset);
        let line = self.starts.partition_point(|start| *start <= offset) - 1;
        let column = utf16_length(&self.text[self.starts[line]..offset]);
        Place {
            line: count(line),
            column,
        }
    }

    /// The byte offset of a place. A line past the last is the end of the text; a column past
    /// the end of its line is the end of the line; a column inside a character is the start of
    /// that character.
    pub fn offset(&self, place: Place) -> usize {
        let Some(start) = self.starts.get(place.line as usize).copied() else {
            return self.text.len();
        };
        let line = self.line_text(start);
        let mut units = 0;
        for (at, character) in line.char_indices() {
            units += character.len_utf16() as u32;
            if units > place.column {
                return start + at;
            }
        }
        start + line.len()
    }

    /// The span cut at line ends, one stretch per line it touches; empty lines are left out.
    pub fn stretches(&self, span: Span) -> Vec<Stretch> {
        let (start, end) = (self.boundary(span.start), self.boundary(span.end));
        let mut stretches = vec![];
        let mut from = start;
        while from < end {
            let line_end = self.text[from..end]
                .find('\n')
                .map_or(end, |newline| from + newline);
            let length = utf16_length(&self.text[from..line_end]);
            if length > 0 {
                stretches.push(Stretch {
                    start: self.place(from),
                    length,
                });
            }
            from = line_end + 1;
        }
        stretches
    }

    /// The text of the line starting at `start`, without its line end.
    fn line_text(&self, start: usize) -> &'a str {
        let rest = &self.text[start..];
        let line = rest.split('\n').next().unwrap_or(rest);
        line.strip_suffix('\r').unwrap_or(line)
    }

    /// The character boundary at or before `offset`, within the text.
    fn boundary(&self, offset: usize) -> usize {
        let mut offset = offset.min(self.text.len());
        while !self.text.is_char_boundary(offset) {
            offset -= 1;
        }
        offset
    }
}

fn utf16_length(text: &str) -> u32 {
    text.chars()
        .map(|character| character.len_utf16() as u32)
        .sum()
}

/// A line number as the protocol counts it. A text has fewer than 2^32 lines wherever an editor
/// can hold it, so the saturation is never reached.
fn count(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}
