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
    /// A whole number, or positions after a dot, `0.1`: what a level or a position is written
    /// with.
    #[regex(r"-?[0-9]+(\.[0-9]+)*")]
    Number(&'s str),
    #[regex(r"[A-Za-z_][A-Za-z0-9_]*")]
    Name(&'s str),
    /// One of the core's types, `Atom` and `Univ`, as written.
    #[token("Atom", |lex| lex.slice())]
    #[token("Univ", |lex| lex.slice())]
    Base(&'s str),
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
    /// What the lexer could not match, as written.
    Error(&'s str),
}

/// Every keyword as written: a word the language gives a meaning of its own, which is never a
/// name. The `#[token]`s above spell them, since logos takes only literals there;
/// `every_keyword_is_one_token` holds the two together.
pub const KEYWORDS: &[&str] = &[
    "def", "let", "given", "mod", "use", "native", "private", "lift", "lower", "unbox", "fold",
    "key", "Atom", "Univ", "μ", "mu",
];

impl<'s> Token<'s> {
    /// The keyword this token is, as written.
    pub fn keyword(&self) -> Option<&'s str> {
        let fixed = match self {
            Token::Base(written) | Token::Mu(written) => return Some(written),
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
            _ => return None,
        };
        Some(fixed)
    }
}

impl Display for Token<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let written = match self {
            Token::Number(n) | Token::Name(n) | Token::Comment(n) | Token::Error(n) => n,
            token => token
                .keyword()
                .or_else(|| token.sign())
                .expect("a token not kept as written is a keyword or a sign"),
        };
        f.write_str(written)
    }
}

impl Token<'_> {
    /// The sign this token is: a mark that is no word.
    fn sign(&self) -> Option<&'static str> {
        let sign = match self {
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
            _ => return None,
        };
        Some(sign)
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
        .map(|(token, span)| (token.unwrap_or(Token::Error(&source[span.clone()])), span))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_keyword_is_one_token() {
        for keyword in KEYWORDS {
            let lexed: Vec<_> = tokens(keyword).map(|(token, _)| token).collect();
            assert!(
                matches!(lexed.as_slice(), [token] if token.keyword() == Some(keyword)),
                "{keyword}: {lexed:?}"
            );
        }
    }
}
