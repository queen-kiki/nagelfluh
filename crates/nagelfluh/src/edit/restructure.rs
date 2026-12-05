//! Edits that change how a program is written, not what it computes or only by taking a step
//! out: a definition copied, an application bypassed, an argument reset to its default, an
//! application nested in an argument named as a definition of its own, a definition read once
//! written where it is read, a definition just added moved into a function's body, a tuple or
//! record grown by a part, a label of a record renamed. Each gives the new source text; `edit::apply` checks that it
//! parses as before. Knows the outline and the spans of the source, not the kernel's values
//! beyond a parameter's declared default.

use std::ops::Range;

use nagelfluh_module::Value as ModuleValue;

use crate::{
    edit::{
        EditError, WITHIN, argument_of, call_of, callee_value, defaults, definition_of, free_name,
        function_of, literal, replaced, value_of,
    },
    editor::{NESTED, RESULT},
    host::Host,
    parse::{Outline, outline as outline_of, uses_of},
};

/// `source` with a copy of the definition `name` (at file level or inside a function via
/// `WITHIN`) under a free name right after it.
pub(crate) fn duplicate(source: &str, outline: &Outline, name: &str) -> Result<String, EditError> {
    let found = definition_of(outline, name)?;
    let short = found.name.as_str();
    let base = short.trim_end_matches(|c: char| c.is_ascii_digit());
    let base = base.strip_suffix('_').unwrap_or(short);
    let copy = free_name(source, outline, base);
    let value = &source[found.value.span.clone()];
    let end = found.statement_span.end;
    let inline = name.contains(WITHIN) && !source[end..].starts_with('\n');
    let inserted = match inline {
        true => format!(" {copy} = {value};"),
        false => {
            let line_start = source[..found.statement_span.start]
                .rfind('\n')
                .map_or(0, |at| at + 1);
            let indent: String = source[line_start..found.statement_span.start]
                .chars()
                .take_while(|c| *c == ' ' || *c == '\t')
                .collect();
            format!("\n{indent}{copy} = {value};")
        }
    };
    Ok(replaced(source, end..end, &inserted))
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

/// `added`, which is `before` with one definition more in the file, with that definition moved
/// into the body of the function `function` (`WITHIN` before the functions it is inside): after
/// the body's last definition, or, when it has none, before its result in a block `(d; r)`.
pub(crate) fn moved_inside(before: &str, added: &str, function: &str) -> Result<String, EditError> {
    let outline = outline_of(added);
    let known = outline_of(before).definitions;
    let new = outline
        .definitions
        .iter()
        .find(|d| !known.iter().any(|k| k.name == d.name));
    let new = new.ok_or(EditError::AddsNoDefinition)?;
    let taken = parameters_around(&outline, function)?;
    let statement = unshadowed(added, &outline, new, &taken);
    let cut = new.statement_span.start..line_end(added, new.statement_span.end);
    let mut edited = added.to_owned();
    edited.replace_range(cut, "");
    let outline = outline_of(&edited);
    let body = function_of(&outline, function)?;
    Ok(match body.definitions.last() {
        Some(last) => {
            let end = last.statement_span.end;
            replaced(&edited, end..end, &format!(" {statement}"))
        }
        None => {
            let result = body.result.span.clone();
            let text = format!("({statement} {})", &edited[result.clone()]);
            replaced(&edited, result, &text)
        }
    })
}

/// The parameters of the function `function` and of those it is inside.
fn parameters_around(outline: &Outline, function: &str) -> Result<Vec<String>, EditError> {
    let mut taken = Vec::new();
    let mut key = String::new();
    for name in function.split(WITHIN) {
        if !key.is_empty() {
            key.push(WITHIN);
        }
        key.push_str(name);
        let found = function_of(outline, &key)?;
        taken.extend(found.parameters.iter().map(|p| p.name.clone()));
    }
    Ok(taken)
}

/// The statement of the definition `new` of `source`, a function's parameter that one of
/// `taken` would hide renamed to a free name with every use in it. A definition just added is
/// the catalogue's text, whose parameters are read by name only.
fn unshadowed(
    source: &str,
    outline: &Outline,
    new: &crate::parse::OutlineDefinition,
    taken: &[String],
) -> String {
    let mut statement = source[new.statement_span.clone()].to_owned();
    let Some(function) = &new.value.function else {
        return statement;
    };
    for parameter in function
        .parameters
        .iter()
        .filter(|p| taken.contains(&p.name))
    {
        let free = free_name(source, outline, &parameter.name);
        statement = renamed_word(&statement, &parameter.name, &free);
    }
    statement
}

/// `text` with each whole word `from` written `to`.
fn renamed_word(text: &str, from: &str, to: &str) -> String {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find(from) {
        let before = rest[..at].chars().next_back();
        let after = rest[at + from.len()..].chars().next();
        out.push_str(&rest[..at]);
        match before.is_some_and(word) || after.is_some_and(word) {
            true => out.push_str(from),
            false => out.push_str(to),
        }
        rest = &rest[at + from.len()..];
    }
    out.push_str(rest);
    out
}

/// Past the newline after `end`, when one follows it.
fn line_end(source: &str, end: usize) -> usize {
    end + usize::from(source[end..].starts_with('\n'))
}

/// `source` with the tuple or record that is the value of `definition` one part longer: `_`,
/// or `label: _`, before its closing parenthesis.
pub(crate) fn add_part(
    source: &str,
    outline: &Outline,
    definition: &str,
    label: Option<&str>,
) -> Result<String, EditError> {
    let value = value_of(outline, definition)?;
    let text = &source[value.span.clone()];
    let tuple = value.call.is_none() && value.function.is_none() && text.ends_with(')');
    if !tuple || !text.starts_with('(') {
        return Err(EditError::NotATuple(definition.into()));
    }
    let part = match label {
        Some(label) => format!(", {label}: _"),
        None => ", _".to_owned(),
    };
    let close = value.span.end - 1;
    Ok(replaced(source, close..close, &part))
}

/// `source` with the label `from` of the record that is the value of `definition` written
/// `to`: the name before a single `:` at the record's own depth.
pub(crate) fn rename_label(
    source: &str,
    outline: &Outline,
    definition: &str,
    from: &str,
    to: &str,
) -> Result<String, EditError> {
    let value = value_of(outline, definition)?.span.clone();
    let no_label = || EditError::NoLabel {
        definition: definition.into(),
        label: from.into(),
    };
    let at = label_at(&source[value.clone()], from).ok_or_else(no_label)?;
    let start = value.start + at;
    Ok(replaced(source, start..start + from.len(), to))
}

/// Where the label `label` is written in the record `text`: at depth one of its parentheses,
/// after `(` or `,`, before a `:` that is not `::`.
fn label_at(text: &str, label: &str) -> Option<usize> {
    let mut depth = 0usize;
    let mut after_separator = false;
    for (at, c) in text.char_indices() {
        match c {
            '(' => {
                depth += 1;
                after_separator = depth == 1;
                continue;
            }
            ')' => depth = depth.saturating_sub(1),
            ',' if depth == 1 => {
                after_separator = true;
                continue;
            }
            c if c.is_whitespace() => continue,
            _ => {}
        }
        if after_separator && depth == 1 && text[at..].starts_with(label) {
            let rest = text[at + label.len()..].trim_start();
            if rest.starts_with(':') && !rest.starts_with("::") {
                return Some(at);
            }
        }
        after_separator = false;
    }
    None
}
