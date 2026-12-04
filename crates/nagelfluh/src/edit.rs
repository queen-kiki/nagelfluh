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
    /// The argument becomes `previous` if given, else the parameter's default as a knob.
    Disconnect {
        definition: String,
        argument: usize,
        previous: Option<String>,
    },
    /// A new definition applying `callee`, its numbers as knobs at their defaults.
    Add { callee: String },
    /// Removes a definition nothing reads.
    Delete { definition: String },
    /// Renames a definition and every use of it.
    Rename { from: String, to: String },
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
    #[error("{from} is defined after {target}; move it up first")]
    DefinedLater { from: String, target: String },
    #[error("{definition} is read by {readers}")]
    InUse { definition: String, readers: String },
    #[error("{0} is taken")]
    Taken(String),
    #[error("no declaration {0}")]
    NoDeclaration(String),
    #[error("{parameter} has no default")]
    NoDefault { parameter: String },
    #[error("{parameter} needs a {ty}; nothing given has that type")]
    NoInput { parameter: String, ty: String },
    #[error("{0}")]
    Type(String),
}

/// The source after `edit`, checked; or why the edit cannot be made.
pub fn apply(source: &str, edit: &Edit, environment: &Environment) -> Result<String, EditError> {
    let outline = outline(source).map_err(|e| {
        EditError::Syntax(
            e.first()
                .map_or("syntax error".into(), |e| e.message.clone()),
        )
    })?;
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
        } => connect(source, &outline, definition, *argument, from)?,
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
    };
    editor_graph(&edited, environment).map_err(|e| EditError::Type(e.to_string()))?;
    Ok(edited)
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

fn connect(
    source: &str,
    outline: &Outline,
    definition: &str,
    argument: usize,
    from: &str,
) -> Result<String, EditError> {
    let position = |name: &str| outline.definitions.iter().position(|d| d.name == name);
    let from_at = position(from).ok_or_else(|| EditError::NoDefinition(from.into()))?;
    if definition != RESULT && position(definition).is_some_and(|to_at| from_at >= to_at) {
        return Err(EditError::DefinedLater {
            from: from.into(),
            target: definition.into(),
        });
    }
    let span = argument_span(outline, definition, argument)?;
    Ok(replaced(source, span, from))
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
            let constant = environment
                .constant(&call.head)
                .ok_or_else(|| EditError::NoDeclaration(call.head.clone()))?;
            let parameter =
                constant
                    .constant
                    .parameters
                    .get(argument)
                    .ok_or(EditError::NoArgument {
                        definition: definition.into(),
                        argument,
                    })?;
            default_knob(
                &parameter.name,
                &parameter.ty,
                parameter.control.default.as_ref(),
            )?
        }
    };
    Ok(replaced(source, span, &text))
}

/// A parameter's default as a knob.
fn default_knob(
    parameter: &str,
    ty: &Type,
    default: Option<&ModuleValue>,
) -> Result<String, EditError> {
    let number = default.and_then(|d| d.numbers().map(|n| n[0]));
    match (ty, number) {
        (Type::Nat, Some(x)) => Ok(format!("knob {}", x.round() as i64)),
        (Type::Nat, None) => Ok("knob 0".into()),
        (Type::Num(_), Some(x)) => Ok(format!("knob {x:?}")),
        (Type::Num(_), None) => Ok("knob 0.0".into()),
        _ => Err(EditError::NoDefault {
            parameter: parameter.into(),
        }),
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
            Type::Named { name, .. } => {
                environment
                    .given_of_type(name)
                    .ok_or_else(|| EditError::NoInput {
                        parameter: parameter.name.clone(),
                        ty: name.clone(),
                    })?
            }
            ty => default_knob(&parameter.name, ty, parameter.control.default.as_ref())?,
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
    let readers: Vec<String> = outline
        .definitions
        .iter()
        .filter(|d| {
            d.name != definition && !uses(&source[d.value_span.clone()], definition).is_empty()
        })
        .map(|d| d.name.clone())
        .chain(
            (!uses(&source[outline.result.clone()], definition).is_empty())
                .then(|| RESULT.to_owned()),
        )
        .collect();
    if !readers.is_empty() {
        return Err(EditError::InUse {
            definition: definition.into(),
            readers: readers.join(", "),
        });
    }
    let end = if source[statement.end..].starts_with('\n') {
        statement.end + 1
    } else {
        statement.end
    };
    Ok(replaced(source, statement.start..end, ""))
}

fn rename(source: &str, outline: &Outline, from: &str, to: &str) -> Result<String, EditError> {
    if !outline.definitions.iter().any(|d| d.name == from) {
        return Err(EditError::NoDefinition(from.into()));
    }
    if !uses(source, to).is_empty() {
        return Err(EditError::Taken(to.into()));
    }
    let mut edited = source.to_owned();
    for span in uses(source, from).into_iter().rev() {
        edited.replace_range(span, to);
    }
    Ok(edited)
}
