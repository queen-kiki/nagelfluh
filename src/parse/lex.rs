//! The tokens of the surface syntax, lexed by logos. `//` starts a comment, a token of its own
//! to the end of the line, which the parser does not see and the formatter keeps; `↦` is `=>`,
//! `→` is `->` and `mu` is `μ`. A number is kept as written: after a dot, `0.1` is two indices.
//! A keyword is never a name: what the language gives a meaning of its own is not something a
//! definition can be in scope for. Knows nothing of the grammar.

use std::fmt::{self, Display, Formatter};

use logos::Logos;

#[derive(Logos, Clone, PartialEq, Debug)]
#[logos(skip r"\s+")]
pub enum Token<'s> {
    /// `// text`, as written, to the end of its line.
    #[regex(r"//[^\n]*", allow_greedy = true)]
    Comment(&'s str),
    #[regex(r"-?[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?")]
    Number(&'s str),
    /// A text literal, its escapes resolved.
    #[regex(r#""([^"\\]|\\.)*""#, |lex| unescape(lex.slice()))]
    Text(String),
    #[regex(r"[A-Za-z_][A-Za-z0-9_]*")]
    Name(&'s str),
    /// One of the base types, `Num`, `Int`, `Text`, `Atom` and `Any`, as written.
    #[token("Num", |lex| lex.slice())]
    #[token("Int", |lex| lex.slice())]
    #[token("Text", |lex| lex.slice())]
    #[token("Atom", |lex| lex.slice())]
    #[token("Any", |lex| lex.slice())]
    Base(&'s str),
    #[token("Univ")]
    Univ,
    #[token("unbox")]
    Unbox,
    #[token("fold")]
    Fold,
    #[token("key")]
    Key,
    #[token("lift")]
    Lift,
    #[token("lower")]
    Lower,
    /// `μ`, or `mu`, as written.
    #[token("μ", |lex| lex.slice())]
    #[token("mu", |lex| lex.slice())]
    Mu(&'s str),
    #[token("given")]
    Given,
    #[token("def")]
    Def,
    #[token("let")]
    Let,
    #[token("mod")]
    Mod,
    #[token("use")]
    Use,
    #[token("native")]
    Native,
    #[token("private")]
    Private,
    #[token("#")]
    Hash,
    #[token("!")]
    Bang,
    #[token("@")]
    At,
    #[token("=>")]
    #[token("↦")]
    FatArrow,
    #[token("->")]
    #[token("→")]
    Arrow,
    #[token("::")]
    DoubleColon,
    #[token(":")]
    Colon,
    #[token("=")]
    Assign,
    #[token(";")]
    Semicolon,
    #[token("|")]
    Bar,
    #[token("&")]
    Ampersand,
    #[token(",")]
    Comma,
    #[token(".")]
    Dot,
    #[token("*")]
    Star,
    #[token("(")]
    Open,
    #[token(")")]
    Close,
    #[token("{")]
    OpenBrace,
    #[token("}")]
    CloseBrace,
    #[token("[")]
    OpenBracket,
    #[token("]")]
    CloseBracket,
    /// Anything the lexer could not match.
    Error,
}

/// The text between the quotes of `quoted`, with `\"`, `\\`, `\n` and `\t` resolved; another
/// escape is not a text.
fn unescape(quoted: &str) -> Option<String> {
    let inside = &quoted[1..quoted.len() - 1];
    let mut text = String::new();
    let mut characters = inside.chars();
    while let Some(c) = characters.next() {
        if c != '\\' {
            text.push(c);
            continue;
        }
        text.push(match characters.next()? {
            '"' => '"',
            '\\' => '\\',
            'n' => '\n',
            't' => '\t',
            _ => return None,
        });
    }
    Some(text)
}

/// `text` between quotes, with `"`, `\\`, new lines and tabs escaped: the literal `unescape`
/// reads back as `text`.
pub fn quoted(text: &str) -> String {
    let mut out = String::from('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

impl Display for Token<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let fixed = match self {
            Token::Number(n)
            | Token::Name(n)
            | Token::Comment(n)
            | Token::Base(n)
            | Token::Mu(n) => {
                return f.write_str(n);
            }
            Token::Text(t) => return write!(f, "{t:?}"),
            Token::Univ => "Univ",
            Token::Unbox => "unbox",
            Token::Fold => "fold",
            Token::Key => "key",
            Token::Lift => "lift",
            Token::Lower => "lower",
            Token::Given => "given",
            Token::Def => "def",
            Token::Let => "let",
            Token::Mod => "mod",
            Token::Use => "use",
            Token::Native => "native",
            Token::Private => "private",
            Token::Hash => "#",
            Token::Bang => "!",
            Token::At => "@",
            Token::FatArrow => "=>",
            Token::Arrow => "->",
            Token::DoubleColon => "::",
            Token::Colon => ":",
            Token::Assign => "=",
            Token::Semicolon => ";",
            Token::Bar => "|",
            Token::Ampersand => "&",
            Token::Comma => ",",
            Token::Dot => ".",
            Token::Star => "*",
            Token::Open => "(",
            Token::Close => ")",
            Token::OpenBrace => "{",
            Token::CloseBrace => "}",
            Token::OpenBracket => "[",
            Token::CloseBracket => "]",
            Token::Error => "an unknown character",
        };
        f.write_str(fixed)
    }
}

/// The tokens of `source` with their byte ranges, comments left out: what the grammar reads.
pub fn tokens(source: &str) -> impl Iterator<Item = (Token<'_>, std::ops::Range<usize>)> {
    with_comments(source).filter(|(token, _)| !matches!(token, Token::Comment(_)))
}

/// Every token of `source` with its byte range, comments too; what logos cannot match is
/// `Token::Error`.
pub fn with_comments(source: &str) -> impl Iterator<Item = (Token<'_>, std::ops::Range<usize>)> {
    Token::lexer(source)
        .spanned()
        .map(|(token, span)| (token.unwrap_or(Token::Error), span))
}
