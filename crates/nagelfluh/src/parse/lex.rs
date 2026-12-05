//! The tokens of the surface syntax, lexed by logos. `//` starts a comment; `↦` is `=>` and `→`
//! is `->`. A number is kept as written: after a dot, `0.1` is two indices. Knows nothing of the
//! grammar.

use std::fmt::{self, Display, Formatter};

use logos::Logos;

#[derive(Logos, Clone, PartialEq, Debug)]
#[logos(skip r"\s+")]
#[logos(skip(r"//[^\n]*", allow_greedy = true))]
pub enum Token<'s> {
    #[regex(r"[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?")]
    Number(&'s str),
    /// A text literal, its escapes resolved.
    #[regex(r#""([^"\\]|\\.)*""#, |lex| unescape(lex.slice()))]
    Text(String),
    #[regex(r"[A-Za-z_][A-Za-z0-9_]*")]
    Name(&'s str),
    #[token("lift")]
    Lift,
    #[token("given")]
    Given,
    #[token("knob")]
    Knob,
    #[token("_", priority = 3)]
    Hole,
    #[token("provide")]
    Provide,
    #[token("use")]
    Use,
    #[token("native")]
    Native,
    #[token("private")]
    Private,
    #[token("intrinsic")]
    Intrinsic,
    #[token("Univ")]
    Univ,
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
    #[token(",")]
    Comma,
    #[token(".")]
    Dot,
    #[token("+")]
    Plus,
    #[token("-")]
    Minus,
    #[token("*")]
    Star,
    #[token("/")]
    Slash,
    #[token("(")]
    Open,
    #[token(")")]
    Close,
    #[token("{")]
    OpenBrace,
    #[token("}")]
    CloseBrace,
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

impl Display for Token<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let fixed = match self {
            Token::Number(n) | Token::Name(n) => return f.write_str(n),
            Token::Text(t) => return write!(f, "{t:?}"),
            Token::Lift => "lift",
            Token::Given => "given",
            Token::Knob => "knob",
            Token::Hole => "_",
            Token::Provide => "provide",
            Token::Use => "use",
            Token::Native => "native",
            Token::Private => "private",
            Token::Intrinsic => "intrinsic",
            Token::Univ => "Univ",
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
            Token::Comma => ",",
            Token::Dot => ".",
            Token::Plus => "+",
            Token::Minus => "-",
            Token::Star => "*",
            Token::Slash => "/",
            Token::Open => "(",
            Token::Close => ")",
            Token::OpenBrace => "{",
            Token::CloseBrace => "}",
            Token::Error => "an unknown character",
        };
        f.write_str(fixed)
    }
}

/// The tokens of `source` with their byte ranges; what logos cannot match is `Token::Error`.
pub fn tokens(source: &str) -> impl Iterator<Item = (Token<'_>, std::ops::Range<usize>)> {
    Token::lexer(source)
        .spanned()
        .map(|(token, span)| (token.unwrap_or(Token::Error), span))
}
