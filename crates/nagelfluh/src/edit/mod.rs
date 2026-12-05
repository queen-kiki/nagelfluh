//! Edits of a program as rewrites of its text. Each is a pure function from a source and an
//! edit to a new source that changes only the bytes the edit concerns (comments, spacing and
//! order stay), through the spans of `parse::outline`. The result is parsed before it is
//! returned: an edit is refused when the new text has a syntax error the old one did not, or
//! when the edit does not apply; one that leaves the program with new findings of the check is
//! made, and the editor shows them. Knows the outline, the host's modules and the builtins'
//! declarations. Over 300 lines: one rewrite per kind of edit, each a short function over the
//! outline.

pub mod blank;
mod restructure;

use std::ops::Range;

use nagelfluh_module::{Type, Value as ModuleValue};

use crate::{
    builtin::{declared_parameters, module_constant},
    editor::{NESTED, RESULT, editor_graph},
    host::Host,
    kernel::{
        Builtin, Closure, Identities, Iterate, Term, alternatives, anything, apply as applied, dom,
        get, unknowns,
    },
    parse::{
        ArgumentForm, BINARY, Call, NEGATION, Outline, OutlineDefinition, OutlineFunction,
        OutlineValue, SyntaxError, core_environment, names_in, outline, parse_file_recovering,
        print, uses_of, written_as,
    },
};

/// A hole, as written.
pub const HOLE: &str = "_";
/// In a key, separates the functions a definition is inside from its name, outermost first:
/// `shape>body` is `body` inside the function `shape`.
pub const WITHIN: char = '>';
/// The most parameters `Add` writes for a function that is no builtin.
const MOST_PARAMETERS: usize = 16;

/// One edit, naming definitions by name (`RESULT` for the result), those inside functions
/// with the functions' names before (`WITHIN`), and arguments by position.
#[derive(Debug, Clone, PartialEq)]
pub enum Edit {
    /// Sets a literal or a knob's literal to `value`.
    SetValue {
        definition: String,
        argument: usize,
        value: f64,
    },
    /// A literal argument becomes a knob, written in brackets.
    ToKnob { definition: String, argument: usize },
    /// A knob argument becomes its literal.
    FromKnob { definition: String, argument: usize },
    /// The argument becomes the name of `source`, which is moved up when written after the
    /// definition.
    Connect {
        definition: String,
        argument: usize,
        source: String,
    },
    /// The argument becomes `previous` if given, else the parameter's default as a knob, else
    /// a hole.
    Disconnect {
        definition: String,
        argument: usize,
        previous: Option<String>,
    },
    /// A new definition applying `callee`, a name of the core or a module's member `m.f`.
    Add { callee: String },
    /// A new definition named from `name` whose value is `value` as written; `uses` is the
    /// module the value reads, which the file then uses.
    Define {
        name: String,
        value: String,
        uses: Option<String>,
    },
    /// A copy of a definition of the file under a free name, right after it.
    Duplicate { definition: String },
    /// An application gives way to its first argument: the definition's value, or the
    /// argument it is nested in.
    Bypass { definition: String },
    /// A number argument becomes the default its module declares for the parameter.
    Reset { definition: String, argument: usize },
    /// An application nested in an argument becomes a definition of its own, under a free
    /// name, written before the definition it was in and read where it was.
    NameThis { definition: String },
    /// A definition of the file that is read once is written where it is read, and goes.
    Inline { definition: String },
    /// Removes a definition; where it was read there is a hole.
    Delete { definition: String },
    /// Renames a definition and every use it reaches.
    Rename { from: String, to: String },
    /// In the value of `definition`, every use of the definition `from` becomes `source`.
    Replace {
        definition: String,
        from: String,
        source: String,
    },
    /// Hole `hole` of the value of `definition` (or the result), counted in the order
    /// written, becomes the name of `source`, which is moved up when written after it.
    Fill {
        definition: String,
        hole: usize,
        source: String,
    },
    /// `edit`, which adds one definition, adds it to the body of the function `function`
    /// (with the functions it is inside before it, `WITHIN`) in place of the file.
    Inside { function: String, edit: Box<Edit> },
    /// The tuple or record that is the value of `definition` gets one part more: a hole, after
    /// `label:` when one is given.
    AddPart {
        definition: String,
        label: Option<String>,
    },
    /// The label `from` of the record that is the value of `definition` is written `to`.
    RenameLabel {
        definition: String,
        from: String,
        to: String,
    },
    /// `edit`, with each of `modules` used first.
    Uses {
        modules: Vec<String>,
        edit: Box<Edit>,
    },
    /// The file states the input `label` of type `ty` as `label = given ty;`;
    /// the module a type `m.T` names is used.
    Given { label: String, ty: String },
    /// Rewrites the entire value of `definition` (a plain-number definition at file level or
    /// inside a function).
    SetDefinition { definition: String, value: String },
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum EditError {
    #[error("{}", .0.first().map_or("syntax error".to_owned(), ToString::to_string))]
    Syntax(Vec<SyntaxError>),
    #[error("no definition {0}")]
    NoDefinition(String),
    #[error("{0} is not one application")]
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
    #[error("{0} is not a name")]
    NotAName(String),
    #[error("no function {0}")]
    NoDeclaration(String),
    #[error("{0} is not inside another application")]
    NotNested(String),
    #[error("{0} takes nothing to pass on")]
    NoFirstArgument(String),
    #[error("{0} has no default")]
    NoDefault(String),
    #[error("{0} is not a tuple or record")]
    NotATuple(String),
    #[error("{definition} has no label {label}")]
    NoLabel { definition: String, label: String },
    #[error("{0} is not a function")]
    NotAFunction(String),
    #[error("the edit adds no definition")]
    AddsNoDefinition,
    #[error("{definition} has no hole {hole}")]
    NoHole { definition: String, hole: usize },
    #[error("{name} is read {times} times, not once")]
    NotReadOnce { name: String, times: usize },
}

/// The source after `edit`; or why the edit is not made.
pub fn apply(source: &str, edit: &Edit, host: &Host) -> Result<String, EditError> {
    let edited = rewritten(source, edit, host)?;
    parses_as_before(source, &edited, host)?;
    Ok(edited)
}

/// The source after `edit`, not yet checked to parse as before.
fn rewritten(source: &str, edit: &Edit, host: &Host) -> Result<String, EditError> {
    let outline = outline(source);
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
            host,
        )?,
        Edit::Add { callee } => add(source, &outline, callee, host)?,
        Edit::Define { name, value, uses } => {
            let defined = insert(source, &outline, name, value, &[]);
            uses.as_ref()
                .map_or(defined.clone(), |module| used(&defined, module))
        }
        Edit::Duplicate { definition } => restructure::duplicate(source, &outline, definition)?,
        Edit::Bypass { definition } => restructure::bypass(source, &outline, definition)?,
        Edit::Reset {
            definition,
            argument,
        } => restructure::reset(source, &outline, definition, *argument, host)?,
        Edit::NameThis { definition } => restructure::name_this(source, &outline, definition)?,
        Edit::Inline { definition } => restructure::inline(source, &outline, definition)?,
        Edit::Delete { definition } => delete(source, &outline, definition)?,
        Edit::Rename { from, to } => rename(source, &outline, from, to, host)?,
        Edit::Replace {
            definition,
            from,
            source: with,
        } => replace(source, definition, from, with)?,
        Edit::Fill {
            definition,
            hole,
            source: from,
        } => fill(source, definition, *hole, from)?,
        Edit::Given { label, ty } => given(source, &outline, label, ty)?,
        Edit::SetDefinition { definition, value } => {
            let target = value_of(&outline, definition)?;
            replaced(source, target.span.clone(), value)
        }
        Edit::AddPart { definition, label } => {
            restructure::add_part(source, &outline, definition, label.as_deref())?
        }
        Edit::RenameLabel {
            definition,
            from,
            to,
        } => restructure::rename_label(source, &outline, definition, from, to)?,
        Edit::Uses { modules, edit } => {
            let used = modules.iter().fold(source.to_owned(), |s, m| used(&s, m));
            rewritten(&used, edit, host)?
        }
        Edit::Inside { function, edit } => {
            let added = rewritten(source, edit, host)?;
            restructure::moved_inside(source, &added, function)?
        }
    };
    Ok(edited)
}

/// Refuses `edited` when it has a syntax error, or a name not bound, that `source` has not.
fn parses_as_before(source: &str, edited: &str, host: &Host) -> Result<(), EditError> {
    let errors = |text: &str| parse_file_recovering(text, &core_environment(), host).1;
    let before: Vec<String> = errors(source).iter().map(ToString::to_string).collect();
    let new: Vec<SyntaxError> = errors(edited)
        .into_iter()
        .filter(|e| !before.contains(&e.to_string()))
        .collect();
    match new.is_empty() {
        true => Ok(()),
        false => Err(EditError::Syntax(new)),
    }
}

/// `source` with `span` replaced by `text`.
pub(crate) fn replaced(source: &str, span: Range<usize>, text: &str) -> String {
    let mut edited = source.to_owned();
    edited.replace_range(span, text);
    edited
}

pub(crate) fn definition_of<'o>(
    outline: &'o Outline,
    written: &str,
) -> Result<&'o OutlineDefinition, EditError> {
    let missing = || EditError::NoDefinition(written.into());
    let mut names: Vec<&str> = written.split(WITHIN).collect();
    let name = names.pop().ok_or_else(missing)?;
    let mut definitions = &outline.definitions;
    for function in names {
        let found = definitions.iter().find(|d| d.name == function);
        let inside = found.and_then(|d| d.value.function.as_ref());
        definitions = &inside.ok_or_else(missing)?.definitions;
    }
    definitions
        .iter()
        .find(|d| d.name == name)
        .ok_or_else(missing)
}

/// The value the key `written` names: a definition's, or the result's for `RESULT`; with the
/// names of functions before it (`shape>body`, see `WITHIN`), that definition or result inside
/// the last of them.
pub(crate) fn value_of<'o>(
    outline: &'o Outline,
    written: &str,
) -> Result<&'o OutlineValue, EditError> {
    let missing = || EditError::NoDefinition(written.into());
    let mut names: Vec<&str> = written.split(WITHIN).collect();
    let name = names.pop().ok_or_else(missing)?;
    let mut definitions = &outline.definitions;
    let mut result = outline.provided.as_ref().map(|p| &p.value);
    for function in names {
        let found = definitions.iter().find(|d| d.name == function);
        let inside = found.and_then(|d| d.value.function.as_ref());
        let inside = inside.ok_or_else(missing)?;
        definitions = &inside.definitions;
        result = Some(&*inside.result);
    }
    match name == RESULT {
        true => result.ok_or_else(missing),
        false => {
            let found = definitions.iter().find(|d| d.name == name);
            found.map(|d| &d.value).ok_or_else(missing)
        }
    }
}

/// The function the key `written` names: a definition of the file, or with the names of the
/// functions it is inside before it (`WITHIN`), one inside the last of them.
pub(crate) fn function_of<'o>(
    outline: &'o Outline,
    written: &str,
) -> Result<&'o OutlineFunction, EditError> {
    let not_a_function = || EditError::NotAFunction(written.into());
    let mut definitions = &outline.definitions;
    let mut function = None;
    for name in written.split(WITHIN) {
        let found = definitions.iter().find(|d| d.name == name);
        let inside = found.and_then(|d| d.value.function.as_ref());
        let inside = inside.ok_or_else(not_a_function)?;
        definitions = &inside.definitions;
        function = Some(inside);
    }
    function.ok_or_else(not_a_function)
}

/// The application a definition's value (or the result) is; for a key `name/2/0` (see
/// `editor::NESTED`), the application nested in argument 2 of it, and in argument 0 of that.
pub(crate) fn call_of<'o>(outline: &'o Outline, definition: &str) -> Result<&'o Call, EditError> {
    let mut path = definition.split(NESTED);
    let name = path.next().unwrap_or(definition);
    let value = value_of(outline, name)?;
    let not_a_call = || EditError::NotACall(definition.into());
    let mut call = value.call.as_ref().ok_or_else(not_a_call)?;
    for position in path {
        let argument = position
            .parse::<usize>()
            .ok()
            .and_then(|p| call.arguments.get(p));
        call = argument
            .and_then(|a| a.call.as_deref())
            .ok_or_else(not_a_call)?;
    }
    Ok(call)
}

pub(crate) fn argument_of<'o>(
    outline: &'o Outline,
    definition: &str,
    argument: usize,
) -> Result<&'o crate::parse::Argument, EditError> {
    call_of(outline, definition)?
        .arguments
        .get(argument)
        .ok_or(EditError::NoArgument {
            definition: definition.into(),
            argument,
        })
}

/// `value` as a literal the lexer reads back: whole when `like` is whole, `None` when it has no
/// finite value.
pub fn literal(value: f64, like: &str) -> Option<String> {
    if !value.is_finite() {
        return None;
    }
    let whole = !like.contains(['.', 'e', 'E']);
    Some(match whole && value.fract() == 0.0 && value.abs() < 1e15 {
        true => format!("{}", value as i64),
        false => format!("{value:?}"),
    })
}

fn set_value(
    source: &str,
    outline: &Outline,
    definition: &str,
    argument: usize,
    value: f64,
) -> Result<String, EditError> {
    let found = argument_of(outline, definition, argument)?;
    let written = &source[found.span.clone()];
    let not_a_number = || EditError::NotANumber(written.into());
    match &found.form {
        ArgumentForm::Knob(knob) => {
            let text = literal(value, &source[knob.span.clone()]).ok_or_else(not_a_number)?;
            Ok(replaced(source, knob.span.clone(), &text))
        }
        ArgumentForm::Number(_) => {
            let text = literal(value, written).ok_or_else(not_a_number)?;
            Ok(replaced(source, found.span.clone(), &parenthesised(text)))
        }
        _ if negative_literal(written).is_some() => {
            let text = literal(value, written).ok_or_else(not_a_number)?;
            Ok(replaced(source, found.span.clone(), &parenthesised(text)))
        }
        _ => Err(not_a_number()),
    }
}

/// A negative literal argument is written in parentheses.
fn parenthesised(text: String) -> String {
    match text.starts_with('-') {
        true => format!("({text})"),
        false => text,
    }
}

/// The number of `(-0.5)`, a negative literal as an argument is written.
fn negative_literal(written: &str) -> Option<f64> {
    let inside = written.strip_prefix("(-")?.strip_suffix(')')?;
    inside.trim().parse::<f64>().ok().map(|x| -x)
}

fn to_knob(
    source: &str,
    outline: &Outline,
    definition: &str,
    argument: usize,
) -> Result<String, EditError> {
    let found = argument_of(outline, definition, argument)?;
    match found.form {
        // In brackets: a record written after the knob would else be read as its settings.
        ArgumentForm::Number(_) => {
            let knob = format!("(knob {})", &source[found.span.clone()]);
            Ok(replaced(source, found.span.clone(), &knob))
        }
        _ => Err(EditError::NotANumber(source[found.span.clone()].into())),
    }
}

fn from_knob(
    source: &str,
    outline: &Outline,
    definition: &str,
    argument: usize,
) -> Result<String, EditError> {
    let found = argument_of(outline, definition, argument)?;
    match &found.form {
        ArgumentForm::Knob(knob) => {
            let text = parenthesised(source[knob.span.clone()].to_owned());
            Ok(replaced(source, found.span.clone(), &text))
        }
        _ => Err(EditError::NotAKnob(source[found.span.clone()].into())),
    }
}

/// The source with the definition `from` written before `target`: as it is when it already
/// is, else its statement moved up to just before `target`'s. `target` is a key (`WITHIN`):
/// inside a function both are definitions of its body. Refused when `from` reads a definition
/// written from `target` on, which would then come after it.
/// The source with every definition the value `from` reads written before `target`, each as
/// `defined_before` writes one, in the order they are written: a value written whole, a name
/// alone among them.
fn read_before(source: &str, from: &str, target: &str) -> Result<String, EditError> {
    let mut names = names_in(from);
    names.dedup();
    let written_at = |name: &String| source.find(&format!("{name} =")).unwrap_or(usize::MAX);
    names.sort_by_key(written_at);
    names.iter().try_fold(source.to_owned(), |moved, name| {
        defined_before(&moved, name, target)
    })
}

fn defined_before(source: &str, from: &str, target: &str) -> Result<String, EditError> {
    let outline = outline(source);
    let (scope, name) = match target.rsplit_once(WITHIN) {
        Some((function, name)) => (Some(function), name),
        None => (None, target),
    };
    let definitions = match scope {
        Some(function) => &function_of(&outline, function)?.definitions,
        None => &outline.definitions,
    };
    let position = |name: &str| definitions.iter().position(|d| d.name == name);
    // What is no definition of the same body (an input, a parameter, a definition outside) is
    // where it is.
    let Some(from_at) = position(from) else {
        return Ok(source.to_owned());
    };
    let to_at = match position(name) {
        Some(to_at) if name != RESULT && from_at >= to_at => to_at,
        _ => return Ok(source.to_owned()),
    };
    let moved = &definitions[from_at];
    let reads_between = definitions[to_at..from_at].iter().any(|d| {
        let uses = uses_of(source, &d.name);
        uses.iter().any(|u| moved.value.span.contains(&u.start))
    });
    if from_at == to_at || reads_between {
        return Err(EditError::DefinedLater {
            from: from.into(),
            target: target.into(),
        });
    }
    // A body is written on one line, the file a statement per line.
    let separator = if scope.is_some() { ' ' } else { '\n' };
    let statement = moved.statement_span.clone();
    // The separator after the statement goes with it: its newline, or one space on a shared
    // line.
    let end = statement.end + usize::from(source[statement.end..].starts_with(['\n', ' ']));
    let text = format!("{}{separator}", &source[statement.clone()]);
    let at = definitions[to_at].statement_span.start;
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
    let written = definition.split(NESTED).next().unwrap_or(definition);
    let source = read_before(source, from, written)?;
    let outline = outline(&source);
    let span = argument_of(&outline, definition, argument)?.span.clone();
    Ok(replaced(&source, span, from))
}

fn disconnect(
    source: &str,
    outline: &Outline,
    definition: &str,
    argument: usize,
    previous: Option<&str>,
    host: &Host,
) -> Result<String, EditError> {
    let span = argument_of(outline, definition, argument)?.span.clone();
    let text = match previous {
        Some(text) => text.to_owned(),
        None => {
            let head = &call_of(outline, definition)?.head;
            let parameters = callee_value(head, host)
                .as_ref()
                .and_then(defaults)
                .unwrap_or_default();
            parameters.get(argument).map_or_else(
                || HOLE.to_owned(),
                |(ty, default)| default_knob(ty, default.as_ref()),
            )
        }
    };
    Ok(replaced(source, span, &text))
}

/// The value of a name of the core or a module's member `m.f`.
pub(crate) fn callee_value(callee: &str, host: &Host) -> Option<Term> {
    match callee.split_once('.') {
        Some((module, member)) => get(&host.module(module).ok()?, member).ok(),
        None => core_environment().get(callee).cloned(),
    }
}

/// The declared parameters of a module's constant or filter: each type and default.
pub(crate) fn defaults(value: &Term) -> Option<Vec<(Type, Option<ModuleValue>)>> {
    let parameters = declared_parameters(value)?;
    Some(
        parameters
            .iter()
            .map(|p| (p.ty.clone(), p.control.default.clone()))
            .collect(),
    )
}

/// A parameter's default as a knob; a hole without one.
fn default_knob(ty: &Type, default: Option<&ModuleValue>) -> String {
    let number = default.and_then(|d| d.numbers().and_then(|n| n.first().copied()));
    match (ty, number.and_then(|x| literal(x, "0.0"))) {
        (Type::Num(1), Some(text)) => format!("knob {text}"),
        _ => HOLE.into(),
    }
}

/// The argument `Add` writes for each parameter of `value`: a module constant's number with a
/// default a knob at it, a value of a base type the one input or definition of that type if
/// there is exactly one, else a hole; another function's a hole each.
fn arguments_for(source: &str, value: &Term, host: &Host) -> Vec<String> {
    let Some(parameters) = declared_parameters(value) else {
        return blank_arguments(value);
    };
    let constant = value
        .get::<Builtin>()
        .and_then(|(builtin, _)| module_constant(builtin.primitive.as_ref()));
    let type_atoms = constant.map_or_else(Vec::new, |c| c.parameter_types.clone());
    parameters
        .iter()
        .enumerate()
        .map(
            |(index, parameter)| match type_atoms.get(index).cloned().flatten() {
                Some(type_atom) => only_of_type(source, &print(&type_atom), host),
                None => default_knob(&parameter.ty, parameter.control.default.as_ref()),
            },
        )
        .collect()
}

/// The arguments a function takes one after another, written blank: applied to an unknown of
/// its domain until it gives no function. A domain with no unknowns, as of `x => e` written
/// without one, or none known, as of `iterate`, takes anything. A record is written with a hole per label.
fn blank_arguments(value: &Term) -> Vec<String> {
    let mut identities = Identities::new();
    let mut function = value.clone();
    let mut blanks = Vec::new();
    while blanks.len() < MOST_PARAMETERS && is_function(&function) {
        let domain = dom(&function).ok();
        blanks.push(domain.as_ref().map_or_else(|| HOLE.to_owned(), blank));
        let argument = domain
            .and_then(|d| unknowns(&d, &mut identities).ok())
            .unwrap_or_else(anything);
        let next = applied(&function, &argument).ok();
        match next {
            Some(next) => function = next,
            None => break,
        }
    }
    blanks
}

/// A value of the type `domain` written blank: a record as its labels with holes, else a hole.
fn blank(domain: &Term) -> String {
    let labels = crate::host::labels(domain);
    match labels.is_empty() {
        true => HOLE.to_owned(),
        false => {
            let fields: Vec<String> = labels.iter().map(|l| format!("{l}: {HOLE}")).collect();
            format!("({})", fields.join(", "))
        }
    }
}

fn is_function(value: &Term) -> bool {
    let words = alternatives(value);
    let applies = |atom: &Term| {
        atom.get::<Closure>().is_some()
            || atom.get::<Builtin>().is_some()
            || atom.get::<Iterate>().is_some()
    };
    matches!(words.as_slice(), [word] if matches!(word.as_slice(), [atom] if applies(atom)))
}

/// What a parameter of the type printed `ty` is connected to when a node is added: the one
/// input or definition of that type, if there is exactly one; else a hole. Conservative on
/// purpose: two candidates, or none, leave the choice to the person.
fn only_of_type(source: &str, ty: &str, host: &Host) -> String {
    let Ok(graph) = editor_graph(source, host) else {
        return HOLE.into();
    };
    let outline = outline(source);
    let candidates: Vec<String> = graph
        .nodes
        .iter()
        .filter(|node| node.ty == ty && node.key != RESULT)
        .filter_map(|node| match node.key.strip_prefix(crate::editor::GIVEN) {
            None => Some(node.key.clone()),
            Some(label) => {
                let given = node.span.as_ref()?;
                let holder = outline
                    .definitions
                    .iter()
                    .find(|d| d.value.span.contains(&given.start))?;
                Some(format!("{}.{label}", holder.name))
            }
        })
        .collect();
    match candidates.as_slice() {
        [one] => one.clone(),
        _ => HOLE.into(),
    }
}

fn add(source: &str, outline: &Outline, callee: &str, host: &Host) -> Result<String, EditError> {
    if !host.givens_of(callee).is_empty() {
        return Ok(add_applied(source, callee, host));
    }
    if let Some((module, member)) = callee.split_once('.') {
        if !host.givens_of(module).is_empty() {
            return Ok(add_through_givens(source, outline, module, member, host));
        }
        if let Some(applied) = applied_module(outline, module, host) {
            let arguments = host
                .constant_of(&applied, member)
                .map_or_else(Vec::new, |value| arguments_for(source, &value, host));
            return Ok(insert(source, outline, member, callee, &arguments));
        }
    }
    let value =
        callee_value(callee, host).ok_or_else(|| EditError::NoDeclaration(callee.into()))?;
    let arguments = arguments_for(source, &value, host);
    let base = callee.rsplit('.').next().unwrap_or(callee);
    let added = insert(source, outline, base, callee, &arguments);
    Ok(match callee.split_once('.') {
        Some((module, _)) => used(&added, module),
        None => added,
    })
}

/// The native module with givens the definition `name` applies, if it is one.
fn applied_module(outline: &Outline, name: &str, host: &Host) -> Option<String> {
    let definition = outline.definitions.iter().find(|d| d.name == name)?;
    let head = &definition.value.call.as_ref()?.head;
    (!host.givens_of(head).is_empty()).then(|| head.clone())
}

/// A native module with givens applied to the record of them, each the one input or definition
/// of its type, else a hole: `audio_1 = audio (audio: in.sound);`.
fn add_applied(source: &str, module: &str, host: &Host) -> String {
    let fields: Vec<String> = host
        .givens_of(module)
        .iter()
        .map(|(label, ty)| {
            let argument = ty
                .as_ref()
                .map_or(HOLE.into(), |ty| only_of_type(source, &print(ty), host));
            format!("{label}: {argument}")
        })
        .collect();
    let record = format!("({})", fields.join(", "));
    let with_mod = used(source, module);
    let with_outline = crate::parse::outline(&with_mod);
    insert(&with_mod, &with_outline, module, module, &[record])
}

/// A member of a native module with givens, read from the module applied: from the first
/// definition that applies it, else from one added for it.
fn add_through_givens(
    source: &str,
    outline: &Outline,
    module: &str,
    member: &str,
    host: &Host,
) -> String {
    let applies = |outline: &Outline| {
        let found = outline.definitions.iter().find(|d| {
            d.value
                .call
                .as_ref()
                .is_some_and(|call| call.head == module)
        });
        found.map(|d| d.name.clone())
    };
    let (source, holder) = match applies(outline) {
        Some(holder) => (source.to_owned(), holder),
        None => {
            let applied = add_applied(source, module, host);
            let holder = applies(&crate::parse::outline(&applied)).unwrap_or_default();
            (applied, holder)
        }
    };
    let arguments = host
        .constant_of(module, member)
        .map_or_else(Vec::new, |value| arguments_for(&source, &value, host));
    let callee = format!("{holder}.{member}");
    insert(
        &source,
        &crate::parse::outline(&source),
        member,
        &callee,
        &arguments,
    )
}

/// `source` with `name_n = callee arguments;` after its last definition, `name_n` the first
/// free name from `base`.
fn insert(
    source: &str,
    outline: &Outline,
    base: &str,
    callee: &str,
    arguments: &[String],
) -> String {
    let arguments: Vec<String> = arguments
        .iter()
        .map(|a| match a.contains(' ') && !a.starts_with('(') {
            true => format!("({a})"),
            false => a.clone(),
        })
        .collect();
    let name = free_name(source, outline, base);
    let statement = match BINARY.iter().find(|(op, _, _)| *op == callee) {
        Some((_, symbol, _)) if arguments.len() == 2 => {
            format!("{name} = {} {symbol} {};", arguments[0], arguments[1])
        }
        _ if callee == NEGATION && arguments.len() == 1 => {
            format!("{name} = -{};", arguments[0])
        }
        _ if arguments.is_empty() => format!("{name} = {callee};"),
        _ => format!("{name} = {callee} {};", arguments.join(" ")),
    };
    match (outline.definitions.last(), &outline.provided) {
        (Some(last), _) => {
            let end = last.statement_span.end;
            replaced(source, end..end, &format!("\n{statement}"))
        }
        (None, Some(provided)) => {
            let start = provided.statement_span.start;
            replaced(source, start..start, &format!("{statement}\n"))
        }
        (None, None) => format!("{source}{statement}\n"),
    }
}

/// The first free name from `base` (`base`, else `base_1`, `base_2`, ...) that `source` writes
/// nowhere and that neither the core nor a `use` line has.
pub(crate) fn free_name(source: &str, outline: &Outline, base: &str) -> String {
    let environment = core_environment();
    let written = names_in(source);
    let taken = |name: &str| {
        matches!(
            name,
            "use" | "native" | "given" | "provide" | "knob" | "private" | "intrinsic"
        ) || written.iter().any(|n| n == name)
            || outline.uses.iter().any(|u| u.name == name)
            || environment.contains_key(name)
    };
    std::iter::once(base.to_owned())
        .chain((1..).map(|n| format!("{base}_{n}")))
        .find(|n| !taken(n))
        .expect("a free name among infinitely many")
}

/// `source` with `use module;` unless it has it.
fn used(source: &str, module: &str) -> String {
    let outline = crate::parse::outline(source);
    match outline.uses.iter().any(|u| u.name == module) {
        true => source.to_owned(),
        false => with_use(source, &outline, module),
    }
}

/// `source` with `use module;` after its other `use` lines, or else after its header comment.
fn with_use(source: &str, outline: &Outline, module: &str) -> String {
    with_statement(source, outline, &format!("use {module};"))
}

/// Where the file's header ends: after its leading comment lines and the blank lines after
/// them.
fn after_header(source: &str) -> usize {
    let mut at = 0;
    for line in source.split_inclusive('\n') {
        let trimmed = line.trim();
        if !(trimmed.is_empty() || trimmed.starts_with("//")) {
            break;
        }
        at += line.len();
    }
    at
}

/// The spans where `definition` (file-level or inside a function via `WITHIN`) is read after
/// its statement (and, when `include_name`, its own name span).
fn definition_uses(
    source: &str,
    outline: &Outline,
    definition: &str,
    found: &OutlineDefinition,
    include_name: bool,
) -> Result<Vec<Range<usize>>, EditError> {
    let Some((enclosing, _)) = definition.rsplit_once(WITHIN) else {
        let mut spans = uses_of(source, definition);
        if !include_name {
            spans.retain(|s| *s != found.name_span);
        }
        return Ok(spans);
    };
    let function = function_of(outline, enclosing)?;
    let body_end = function.result.span.end;
    let rest_start = found.statement_span.end;
    let mut spans = Vec::new();
    if include_name {
        spans.push(found.name_span.clone());
    }
    if rest_start < body_end {
        for at in written_as(&source[rest_start..body_end], &found.name) {
            spans.push(rest_start + at.start..rest_start + at.end);
        }
    }
    Ok(spans)
}

fn delete(source: &str, outline: &Outline, definition: &str) -> Result<String, EditError> {
    let found = definition_of(outline, definition)?;
    let statement = found.statement_span.clone();
    let mut start = statement.start;
    let mut end = statement.end;
    if source[end..].starts_with('\n') {
        end += 1;
        let line_start = source[..start].rfind('\n').map_or(0, |at| at + 1);
        if source[line_start..start]
            .chars()
            .all(|c| c == ' ' || c == '\t')
        {
            start = line_start;
        }
    } else if definition.contains(WITHIN) && source[end..].starts_with(' ') {
        end += 1;
    }
    let cut = start..end;
    // Every use of it becomes a hole and the statement goes, from the back, so spans stay.
    let mut spans: Vec<(Range<usize>, &str)> =
        definition_uses(source, outline, definition, found, false)?
            .into_iter()
            .filter(|span| !cut.contains(&span.start))
            .map(|span| (span, HOLE))
            .collect();
    spans.push((cut, ""));
    spans.sort_by_key(|(span, _)| span.start);
    let mut edited = source.to_owned();
    for (span, text) in spans.into_iter().rev() {
        edited.replace_range(span, text);
    }
    Ok(edited)
}

fn rename(
    source: &str,
    outline: &Outline,
    from: &str,
    to: &str,
    host: &Host,
) -> Result<String, EditError> {
    let found = definition_of(outline, from)?;
    let is_name = to
        .chars()
        .next()
        .is_some_and(|c| c.is_alphabetic() || c == '_')
        && to.chars().all(|c| c.is_alphanumeric() || c == '_');
    if !is_name || to == HOLE {
        return Err(EditError::NotAName(to.into()));
    }
    let written = names_in(source).iter().any(|n| n == to);
    let known = core_environment().contains_key(to) || host.names().iter().any(|n| n == to);
    if written || known {
        return Err(EditError::Taken(to.into()));
    }
    let mut edited = source.to_owned();
    for span in definition_uses(source, outline, from, found, true)?
        .into_iter()
        .rev()
    {
        edited.replace_range(span, to);
    }
    Ok(edited)
}

fn replace(source: &str, definition: &str, from: &str, with: &str) -> Result<String, EditError> {
    let source = &read_before(source, with, definition)?;
    let outline = &outline(source);
    let value = value_of(outline, definition)?.span.clone();
    // A definition of the file is read through its uses, which know what binds them; one
    // inside a function is read where its name is written in the value.
    let uses = match definition.contains(WITHIN) {
        false => uses_of(source, from),
        true => written_as(&source[value.clone()], from)
            .into_iter()
            .map(|at| value.start + at.start..value.start + at.end)
            .collect(),
    };
    let mut edited = source.to_owned();
    for span in uses.into_iter().rev().filter(|s| value.contains(&s.start)) {
        edited.replace_range(span, with);
    }
    Ok(edited)
}

/// Hole `hole` of the value of `definition` as the name `from`.
fn fill(source: &str, definition: &str, hole: usize, from: &str) -> Result<String, EditError> {
    let source = read_before(source, from, definition)?;
    let outline = outline(&source);
    let value = value_of(&outline, definition)?.span.clone();
    let mut holes = outline.holes.iter().filter(|h| value.contains(&h.start));
    let no_hole = || EditError::NoHole {
        definition: definition.into(),
        hole,
    };
    let span = holes.nth(hole).ok_or_else(no_hole)?.clone();
    Ok(replaced(&source, span, from))
}

/// `source` stating the input `label = given ty;` after the `use` lines (or header comment);
/// the module of a type `m.T` is used.
fn given(source: &str, outline: &Outline, label: &str, ty: &str) -> Result<String, EditError> {
    if outline.definitions.iter().any(|d| d.name == label) {
        return Err(EditError::Taken(label.into()));
    }
    let stated = with_statement(source, outline, &format!("{label} = given {ty};"));
    Ok(match ty.split_once('.') {
        Some((module, _)) => used(&stated, module),
        None => stated,
    })
}

/// `source` with `statement` on a line of its own after the `use` lines, or else after the
/// header comment.
fn with_statement(source: &str, outline: &Outline, statement: &str) -> String {
    match outline.uses.last() {
        Some(last) => {
            let end = last.statement_span.end;
            replaced(source, end..end, &format!("\n{statement}"))
        }
        None => {
            let at = after_header(source);
            replaced(source, at..at, &format!("{statement}\n"))
        }
    }
}
