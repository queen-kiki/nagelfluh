//! Text laid out to a width (Wadler, "A prettier printer"): a document is text and the places
//! where it may break; a group lies on one line when it fits in what is left of the line, and
//! otherwise breaks every one of its own places, each group inside deciding again. Knows nothing
//! of the language.

/// A document to lay out.
#[derive(Clone, Debug)]
pub enum Doc {
    Text(String),
    /// A space on one line, else a new line.
    Line,
    /// Nothing on one line, else a new line.
    Break,
    /// Always a new line; the groups around it break.
    Hard,
    /// Nothing; the groups around it break.
    Force,
    /// The document with new lines in it indented by this many more columns.
    Nest(usize, Box<Doc>),
    /// The document on one line if it fits, else broken.
    Group(Box<Doc>),
    /// The document on one line, whether it fits or not.
    Flat(Box<Doc>),
    Cat(Vec<Doc>),
}

pub fn text(text: impl Into<String>) -> Doc {
    Doc::Text(text.into())
}

pub fn nest(indent: usize, doc: Doc) -> Doc {
    Doc::Nest(indent, Box::new(doc))
}

pub fn group(doc: Doc) -> Doc {
    Doc::Group(Box::new(doc))
}

pub fn flat(doc: Doc) -> Doc {
    Doc::Flat(Box::new(doc))
}

pub fn cat(docs: impl IntoIterator<Item = Doc>) -> Doc {
    Doc::Cat(docs.into_iter().collect())
}

/// `doc` laid out in lines of at most `width` characters where it can be, without spaces at
/// the ends of lines.
pub fn render(doc: &Doc, width: usize) -> String {
    let mut out = String::new();
    let mut column = 0;
    let mut indent_due: Option<usize> = None;
    let mut todo: Vec<(usize, bool, &Doc)> = vec![(0, false, doc)];
    while let Some((indent, flat, doc)) = todo.pop() {
        match doc {
            Doc::Text(text) => {
                if let Some(indent) = indent_due.take() {
                    out.extend(std::iter::repeat_n(' ', indent));
                    column = indent;
                }
                out.push_str(text);
                column += text.chars().count();
            }
            Doc::Line if flat => {
                out.push(' ');
                column += 1;
            }
            Doc::Break if flat => {}
            Doc::Line | Doc::Break | Doc::Hard => {
                out.push('\n');
                column = 0;
                indent_due = Some(indent);
            }
            Doc::Force => {}
            Doc::Nest(more, inside) => todo.push((indent + more, flat, inside)),
            Doc::Group(inside) => {
                let at = indent_due.unwrap_or(column);
                let left = width as isize - at as isize;
                let fits = flat || fits(left, inside, &todo);
                todo.push((indent, fits, inside));
            }
            Doc::Flat(inside) => todo.push((indent, true, inside)),
            Doc::Cat(docs) => todo.extend(docs.iter().rev().map(|d| (indent, flat, d))),
        }
    }
    out
}

/// Whether `doc` on one line, and what follows it to the next new line, take at most `left`
/// columns. `rest` is what follows, last first.
fn fits(mut left: isize, doc: &Doc, rest: &[(usize, bool, &Doc)]) -> bool {
    let mut todo: Vec<(bool, &Doc)> = vec![(true, doc)];
    let mut rest = rest.iter().rev();
    loop {
        if left < 0 {
            return false;
        }
        let next = todo
            .pop()
            .or_else(|| rest.next().map(|(_, flat, doc)| (*flat, *doc)));
        let Some((flat, doc)) = next else {
            return true;
        };
        match doc {
            Doc::Text(text) => left -= text.chars().count() as isize,
            Doc::Line if flat => left -= 1,
            Doc::Break if flat => {}
            Doc::Hard | Doc::Force if flat => return false,
            Doc::Line | Doc::Break | Doc::Hard => return true,
            Doc::Force => {}
            Doc::Nest(_, inside) | Doc::Group(inside) => todo.push((flat, inside)),
            Doc::Flat(inside) => todo.push((true, inside)),
            Doc::Cat(docs) => todo.extend(docs.iter().rev().map(|d| (flat, d))),
        }
    }
}
