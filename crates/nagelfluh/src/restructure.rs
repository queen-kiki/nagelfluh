//! Edits that change how a program is written, not what it computes or only by taking a step
//! out: a definition copied, an application bypassed, an argument reset to its default, an
//! application nested in an argument named as a definition of its own, a definition read once
//! written where it is read. Each gives the new source text; `edit::apply` checks that it
//! parses as before. Knows the outline and the spans of the source, not the kernel's values
//! beyond a parameter's declared default.

use std::ops::Range;

use nagelfluh_module::Value as ModuleValue;

use crate::{
    edit::{
        EditError, WITHIN, argument_of, call_of, callee_value, defaults, definition_of, free_name,
        literal, replaced, value_of,
    },
    editor::{NESTED, RESULT},
    host::Host,
    parse::{Outline, uses_of},
};

/// `source` with a copy of the definition `name` of the file under a free name after it.
pub(crate) fn duplicate(source: &str, outline: &Outline, name: &str) -> Result<String, EditError> {
    let found = definition_of(outline, name)?;
    let base = name.trim_end_matches(|c: char| c.is_ascii_digit());
    let base = base.strip_suffix('_').unwrap_or(name);
    let copy = free_name(source, outline, base);
    let value = &source[found.value.span.clone()];
    let end = found.statement_span.end;
    Ok(replaced(source, end..end, &format!("\n{copy} = {value};")))
}

/// Where the application `key` is written as a whole: the definition's value, or the argument
/// it is nested in.
fn written_span(outline: &Outline, key: &str) -> Result<Range<usize>, EditError> {
    match key.rsplit_once(NESTED) {
        Some((parent, position)) => {
            let position = position.parse::<usize>();
            let position = position.map_err(|_| EditError::NotACall(key.into()))?;
            Ok(argument_of(outline, parent, position)?.span.clone())
        }
        None => Ok(value_of(outline, key)?.span.clone()),
    }
}

/// `source` with the application `key` replaced by its first argument.
pub(crate) fn bypass(source: &str, outline: &Outline, key: &str) -> Result<String, EditError> {
    let call = call_of(outline, key)?;
    let first = call.arguments.first();
    let first = first.ok_or_else(|| EditError::NoFirstArgument(key.into()))?;
    let passed = source[first.span.clone()].to_owned();
    Ok(replaced(source, written_span(outline, key)?, &passed))
}

/// `source` with argument `argument` of the application `key` set to the number its module
/// declares as the parameter's default.
pub(crate) fn reset(
    source: &str,
    outline: &Outline,
    key: &str,
    argument: usize,
    host: &Host,
) -> Result<String, EditError> {
    let call = call_of(outline, key)?;
    let found = argument_of(outline, key, argument)?;
    let no_default = || EditError::NoDefault(source[found.span.clone()].into());
    let parameters = callee_value(&call.head, host).as_ref().and_then(defaults);
    let default = parameters.and_then(|p| p.into_iter().nth(argument)?.1);
    let number = match default {
        Some(ModuleValue::Number(values)) if values.len() == 1 => values[0],
        _ => return Err(no_default()),
    };
    let written = literal(number, "0.0").ok_or_else(no_default)?;
    Ok(replaced(source, found.span.clone(), &written))
}

/// The statement a key is written in: where it starts, and how a definition put before it is
/// separated from it (a line of its own in the file, the same line inside a function).
fn statement_of(outline: &Outline, key: &str) -> Result<(usize, &'static str), EditError> {
    let written = key.split(NESTED).next().unwrap_or(key);
    let missing = || EditError::NoDefinition(key.into());
    match written.rsplit_once(WITHIN) {
        None if written == RESULT => {
            let provided = outline.provided.as_ref().ok_or_else(missing)?;
            Ok((provided.statement_span.start, "\n"))
        }
        None => Ok((definition_of(outline, written)?.statement_span.start, "\n")),
        Some((functions, name)) => {
            let holder = value_of(outline, functions)?;
            let function = holder.function.as_ref().ok_or_else(missing)?;
            let definition = function.definitions.iter().find(|d| d.name == name);
            match (definition, name == RESULT, function.definitions.is_empty()) {
                (Some(definition), _, _) => Ok((definition.statement_span.start, " ")),
                (None, true, false) => Ok((function.result.span.start, " ")),
                _ => Err(missing()),
            }
        }
    }
}

/// `source` with the application `key`, nested in an argument, written as a definition of its
/// own under a free name before the statement it is in, and read by that name where it was.
pub(crate) fn name_this(source: &str, outline: &Outline, key: &str) -> Result<String, EditError> {
    if !key.contains(NESTED) {
        return Err(EditError::NotNested(key.into()));
    }
    let call = call_of(outline, key)?;
    let base = call.head.rsplit('.').next().unwrap_or(&call.head);
    let name = free_name(source, outline, base);
    let span = written_span(outline, key)?;
    let (at, separator) = statement_of(outline, key)?;
    let written = source[span.clone()].trim();
    let written = written
        .strip_prefix('(')
        .and_then(|inside| inside.strip_suffix(')'));
    let value = written.unwrap_or(&source[span.clone()]);
    let definition = format!("{name} = {value};{separator}");
    // The later span first, so the earlier one stays where it is.
    let read = replaced(source, span, &name);
    Ok(replaced(&read, at..at, &definition))
}

/// `source` with the definition `name` of the file written where it is read, in brackets, and
/// its statement gone; it must be read exactly once.
pub(crate) fn inline(source: &str, outline: &Outline, name: &str) -> Result<String, EditError> {
    let found = definition_of(outline, name)?;
    let statement = found.statement_span.clone();
    let uses: Vec<Range<usize>> = uses_of(source, name)
        .into_iter()
        .filter(|span| !statement.contains(&span.start))
        .collect();
    let [read] = uses.as_slice() else {
        return Err(EditError::NotReadOnce {
            name: name.into(),
            times: uses.len(),
        });
    };
    let value = &source[found.value.span.clone()];
    let simple = value
        .chars()
        .all(|c| c.is_alphanumeric() || "_.".contains(c));
    let written = match simple {
        true => value.to_owned(),
        false => format!("({value})"),
    };
    let end = statement.end + usize::from(source[statement.end..].starts_with('\n'));
    // From the back, so the spans stay: the read comes after the definition.
    let read_there = replaced(source, read.clone(), &written);
    Ok(replaced(&read_there, statement.start..end, ""))
}
