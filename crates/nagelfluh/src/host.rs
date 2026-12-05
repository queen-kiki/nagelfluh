//! The host: where the modules a file `use`s come from, and their values. It serves the native
//! modules it is given (a library's `Module`), the files of the explicit sources and of the
//! directories it is constructed with, and nothing else: which files are modules is its
//! decision. Reading a directory is its edge; everything after takes text.
//!
//! A module is evaluated once and its value shared. A file's value is cached by the hash of its
//! content and of the modules it uses (BLAKE3), so an edited module is loaded again and an
//! unchanged one is not. A file without givens provides its value; a file with givens is a
//! function from the record of them. A name served as a native module and as a file is the file;
//! `native use name;` reads the native side. A cycle of `use` is `ModuleError::Cycle`. Knows the
//! parser, the kernel's programs and the bridge; no particular module. Over 300 lines: one
//! loader, its cache and its errors.

use std::{
    cell::RefCell,
    collections::{BTreeMap, HashMap},
    path::PathBuf,
    sync::Arc,
};

use nagelfluh_module::{Declaration, Kind, Module};

use crate::{
    builtin::{Unmapped, member},
    kernel::{
        AlgebraError, Boxed, Finding, Named, OpaqueType, Program, Severity, Term, alternatives,
        field, levels, run, tuple,
    },
    parse::{
        Environment, Qualifier, Span, Supply, SupplyError, SyntaxError, core_environment,
        evaluate_parsed, outline, parse_file, parse_term,
    },
};

/// Why a module could not be loaded.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum ModuleError {
    #[error("no module {name}, known: {}", .known.join(", "))]
    Unknown { name: String, known: Vec<String> },
    #[error("modules use each other in a cycle: {}", .cycle.join(" -> "))]
    Cycle { cycle: Vec<String> },
    #[error("{name}: cannot read {path}: {message}")]
    Unreadable {
        name: String,
        path: PathBuf,
        message: String,
    },
    #[error("{name}: {}", .errors.first().map_or(String::new(), ToString::to_string))]
    Syntax {
        name: String,
        errors: Vec<SyntaxError>,
    },
    #[error("{name}: {}", first_error(.findings))]
    Check {
        name: String,
        findings: Vec<Finding>,
    },
    #[error("{name}: {error}")]
    Supply { name: String, error: SupplyError },
    #[error("{name}: a given without a label")]
    Unlabelled { name: String, span: Span },
    #[error("{name}: holes")]
    Open { name: String },
    #[error("{name}: {error}")]
    Record { name: String, error: AlgebraError },
}

/// The first error among `findings`, in words; a module that fails says why.
fn first_error(findings: &[Finding]) -> String {
    let error = findings.iter().find(|f| f.severity() == Severity::Error);
    error.map_or("errors".into(), |f| crate::parse::message(&f.kind))
}

/// What the host has under a name.
enum Found<'a> {
    Native(&'a Module),
    File(String),
}

/// What identifies a loaded module's value: its content and those of the modules it uses.
type Key = blake3::Hash;

/// A file's name, value, the key of each module it used, and its own key.
#[derive(Clone)]
struct Loaded {
    name: String,
    uses: Vec<(String, Key)>,
    value: Term,
    key: Key,
}

/// A native module's value, the members a module requiring it sees (those that need no given),
/// the names it offers, and the declarations it does not map.
#[derive(Clone)]
struct Native {
    members: Vec<(String, Term)>,
    value: Term,
    offers: Vec<String>,
    /// Its givens: each label and its base type, `None` for numbers.
    givens: Vec<(String, Option<Term>)>,
    unmapped: Vec<(String, Unmapped)>,
}

#[derive(Default)]
struct State {
    /// Files by the hash of their source.
    files: HashMap<Key, Loaded>,
    natives: HashMap<String, Native>,
    /// The files being loaded, outermost first.
    loading: Vec<String>,
    /// Per file being loaded, the modules it used so far.
    frames: Vec<Vec<(String, Key)>>,
    loads: usize,
}

/// Where modules come from. See the module comment.
#[derive(Default)]
pub struct Host {
    natives: BTreeMap<String, Module>,
    sources: BTreeMap<String, String>,
    directories: Vec<PathBuf>,
    /// The open scene's file: its directory is served too, the scene itself is not a module.
    beside: RefCell<Option<PathBuf>>,
    state: RefCell<State>,
}

/// The label under which a module may say how its types look on a canvas: a record with, per
/// type it provides, a record of what an editor reads (`colour`, `preview`).
pub const CANVAS_STYLE: &str = "canvas_style";

/// The extension of a module's file in a directory.
const EXTENSION: &str = "nf";

impl Host {
    pub fn new() -> Host {
        Host::default()
    }

    /// The host also serving `module` under its name.
    pub fn with_native(mut self, module: Module) -> Host {
        self.natives.insert(module.name.clone(), module);
        self
    }

    /// The host also serving the file `name` with the text `source`.
    pub fn with_source(mut self, name: &str, source: &str) -> Host {
        self.set_source(name, source);
        self
    }

    /// The host also serving every `<name>.nf` in `directory`.
    pub fn with_directory(mut self, directory: impl Into<PathBuf>) -> Host {
        self.directories.push(directory.into());
        self
    }

    /// The host also serving the standard library (`std`, `math`, `sdf` and `math`'s native
    /// intrinsics).
    pub fn with_std(self) -> Host {
        self.with_native(crate::modules::arithmetic::math_module())
            .with_directory(crate::modules::DIRECTORY)
    }

    /// Serves the directory of the scene at `scene` too, but not the scene itself, in place of
    /// the directory of the scene served before.
    pub fn serve_beside(&self, scene: &std::path::Path) {
        *self.beside.borrow_mut() = Some(scene.to_owned());
    }

    /// The directories served: those constructed with, then the open scene's.
    fn served_directories(&self) -> Vec<PathBuf> {
        let mut directories = self.directories.clone();
        let beside = self.beside.borrow();
        let parent = beside.as_ref().and_then(|scene| scene.parent());
        if let Some(parent) = parent {
            let parent = match parent.as_os_str().is_empty() {
                true => std::path::Path::new("."),
                false => parent,
            };
            directories.push(parent.to_owned());
        }
        directories
    }

    /// Whether `name` is the open scene's own file.
    fn is_scene(&self, name: &str) -> bool {
        let beside = self.beside.borrow();
        let stem = beside.as_ref().and_then(|scene| scene.file_stem());
        stem.is_some_and(|stem| stem == name)
    }

    /// The file `name` now has the text `source`.
    pub fn set_source(&mut self, name: &str, source: &str) {
        self.sources.insert(name.to_owned(), source.to_owned());
    }

    /// How many times a module was loaded: parsed and evaluated, or bridged.
    pub fn loads(&self) -> usize {
        self.state.borrow().loads
    }

    /// The names of the modules the host serves, sorted.
    pub fn names(&self) -> Vec<String> {
        let mut names: Vec<String> = self
            .natives
            .keys()
            .chain(self.sources.keys())
            .cloned()
            .collect();
        for directory in &self.served_directories() {
            let Ok(entries) = std::fs::read_dir(directory) else {
                continue;
            };
            for entry in entries.flatten() {
                let path = entry.path();
                if path.extension().is_some_and(|e| e == EXTENSION)
                    && let Some(stem) = path.file_stem().and_then(|s| s.to_str())
                {
                    names.push(stem.to_owned());
                }
            }
        }
        names.retain(|name| !self.is_scene(name));
        names.sort();
        names.dedup();
        names
    }

    /// The value of the native module `name`, whatever file is served under that name: what
    /// `native use name;` reads. It is the same for as long as the host lives, so the file
    /// being loaded does not record it.
    pub fn native_side(&self, name: &str) -> Result<Term, ModuleError> {
        let Some(module) = self.natives.get(name) else {
            return Err(ModuleError::Unknown {
                name: name.to_owned(),
                known: self.natives.keys().cloned().collect(),
            });
        };
        Ok(self.native(module)?.value)
    }

    /// The value of the module `name`, recorded as used by the file being loaded.
    pub fn module(&self, name: &str) -> Result<Term, ModuleError> {
        let (value, key) = self.load(name)?;
        if let Some(frame) = self.state.borrow_mut().frames.last_mut() {
            frame.push((name.to_owned(), key));
        }
        Ok(value)
    }

    /// The declarations of the native module `name` that are not values of the language.
    pub fn unmapped(&self, name: &str) -> Vec<(String, Unmapped)> {
        let module = self.natives.get(name);
        module
            .and_then(|m| self.native(m).ok())
            .map_or_else(Vec::new, |n| n.unmapped)
    }

    /// Whether the module `name` is a file, which may wrap a native side of the same name.
    fn is_file(&self, name: &str) -> bool {
        matches!(self.find(name), Ok(Some(Found::File(_))))
    }

    /// The modules `used` and those they use in turn, each once with its value, those named
    /// first; one that does not load reaches no further.
    pub fn reached(&self, used: &[String]) -> Vec<(String, Term)> {
        let mut waiting: std::collections::VecDeque<String> = used.iter().cloned().collect();
        let mut reached: Vec<(String, Term)> = Vec::new();
        while let Some(name) = waiting.pop_front() {
            if reached.iter().any(|(seen, _)| *seen == name) {
                continue;
            }
            let Ok((value, key)) = self.load(&name) else {
                continue;
            };
            let state = self.state.borrow();
            let file = state.files.values().find(|loaded| loaded.key == key);
            waiting.extend(file.iter().flat_map(|l| l.uses.iter().map(|u| u.0.clone())));
            let native = self.natives.get(&name);
            waiting.extend(native.iter().flat_map(|m| m.requires.iter().cloned()));
            reached.push((name, value));
        }
        reached
    }

    /// What the modules `used`, and those they use, say of how their types look on a canvas:
    /// per type a module provides and names in its optional record `canvas_style`, the type
    /// and its style.
    pub fn canvas_styles(&self, used: &[String]) -> Vec<(Term, Term)> {
        let mut styles = Vec::new();
        for (_, value) in self.reached(used) {
            let Ok(declared) = crate::kernel::get(&value, CANVAS_STYLE) else {
                continue;
            };
            for label in labels(&declared) {
                let ty = crate::kernel::get(&value, &label);
                let style = crate::kernel::get(&declared, &label);
                if let (Ok(ty), Ok(style)) = (ty, style) {
                    styles.push((ty, style));
                }
            }
        }
        styles
    }

    /// The labels of the module `name`'s value, in order: what `name.label` can read; for a
    /// native module with givens, what the record it gives for them offers. Loads the module.
    pub fn members(&self, name: &str) -> Result<Vec<String>, ModuleError> {
        if let Some(module) = self.natives.get(name).filter(|_| !self.is_file(name)) {
            return Ok(self.native(module)?.offers);
        }
        Ok(labels(&self.load(name)?.0))
    }

    /// Whether the member `member` of the module `name` is a type: a native module's declared
    /// type, or a value every name of which is above level 0, a record of types too.
    pub fn is_type(&self, name: &str, member: &str) -> bool {
        if let Some(module) = self.natives.get(name).filter(|_| !self.is_file(name)) {
            let declared = module.declarations.iter().find(|d| d.name == member);
            return declared.is_some_and(|d| matches!(d.kind, Kind::Type));
        }
        let Ok((value, _)) = self.load(name) else {
            return false;
        };
        let Ok(found) = crate::kernel::get(&value, member) else {
            return false;
        };
        let found = levels(&found);
        !found.is_empty() && found.iter().all(|&level| level >= 1)
    }

    /// The givens of the native module `name`, each label with its base type (`None` for
    /// numbers): what the record it is applied to holds. Empty for a module that is a record.
    pub fn givens_of(&self, name: &str) -> Vec<(String, Option<Term>)> {
        let module = self.natives.get(name);
        module
            .and_then(|m| self.native(m).ok())
            .map_or_else(Vec::new, |n| n.givens)
    }

    /// The member `member` of the native module `name` that needs none of its givens: a type or
    /// a constant.
    pub fn constant_of(&self, name: &str, member: &str) -> Option<Term> {
        let native = self.native(self.natives.get(name)?).ok()?;
        let found = native.members.into_iter().find(|(m, _)| m == member);
        found.map(|(_, term)| term)
    }

    /// Whether `member` of module `name` is marked `private` or `intrinsic` (and so hidden from
    /// editor add menus). If the file defines `member`, its qualifier decides; otherwise a native
    /// constant's `intrinsic` flag decides.
    pub fn is_hidden(&self, name: &str, member: &str) -> bool {
        if let Some(source) = self.source_of(name)
            && let Some(def) = outline(&source)
                .definitions
                .into_iter()
                .find(|d| d.name == member)
        {
            return def.qualifier != Qualifier::Public;
        }
        self.declaration(name, member)
            .is_some_and(|d| match &d.kind {
                Kind::Constant(c) | Kind::Uncurried(c) => c.realisations.intrinsic,
                _ => false,
            })
    }

    /// The declaration `member` of the native module `name`.
    pub fn declaration(&self, name: &str, member: &str) -> Option<&Declaration> {
        let declarations = &self.natives.get(name)?.declarations;
        declarations.iter().find(|d| d.name == member)
    }

    /// The first module, by name, that provides `label`, among the native modules and the files
    /// loaded so far, other than those being loaded: a file not loaded yet is not read for it.
    pub fn provider_of(&self, label: &str) -> Option<String> {
        let provides = |value: &Term| labels(value).iter().any(|l| l == label);
        let mut candidates: Vec<(String, Term)> = self
            .natives
            .values()
            .filter_map(|module| Some((module.name.clone(), self.native(module).ok()?.value)))
            .collect();
        let state = self.state.borrow();
        candidates.extend(
            state
                .files
                .values()
                .map(|loaded| (loaded.name.clone(), loaded.value.clone())),
        );
        candidates.sort_by(|a, b| a.0.cmp(&b.0));
        candidates
            .into_iter()
            .find(|(name, value)| !state.loading.contains(name) && provides(value))
            .map(|(name, _)| name)
    }

    /// The source of the module `name` when it is a file, for an editor reading how its
    /// definitions are written.
    pub fn source_of(&self, name: &str) -> Option<String> {
        match self.find(name).ok()?? {
            Found::File(source) => Some(source),
            Found::Native(_) => None,
        }
    }

    fn find(&self, name: &str) -> Result<Option<Found<'_>>, ModuleError> {
        if let Some(source) = self.sources.get(name) {
            return Ok(Some(Found::File(source.clone())));
        }
        if name.chars().all(|c| c.is_alphanumeric() || c == '_') && !self.is_scene(name) {
            for directory in &self.served_directories() {
                let path = directory.join(format!("{name}.{EXTENSION}"));
                if !path.is_file() {
                    continue;
                }
                return match std::fs::read_to_string(&path) {
                    Ok(source) => Ok(Some(Found::File(source))),
                    Err(error) => Err(ModuleError::Unreadable {
                        name: name.to_owned(),
                        path,
                        message: error.to_string(),
                    }),
                };
            }
        }
        if let Some(module) = self.natives.get(name) {
            return Ok(Some(Found::Native(module)));
        }
        Ok(None)
    }

    fn load(&self, name: &str) -> Result<(Term, Key), ModuleError> {
        match self.find(name)? {
            None => Err(ModuleError::Unknown {
                name: name.to_owned(),
                known: self.names(),
            }),
            Some(Found::Native(module)) => {
                let native = self.native(module)?;
                let key = blake3::hash(format!("native {name}").as_bytes());
                Ok((native.value, key))
            }
            Some(Found::File(source)) => self.file(name, &source),
        }
    }

    fn file(&self, name: &str, source: &str) -> Result<(Term, Key), ModuleError> {
        let loading = self.state.borrow().loading.clone();
        if let Some(start) = loading.iter().position(|n| n == name) {
            let mut cycle = loading[start..].to_vec();
            cycle.push(name.to_owned());
            return Err(ModuleError::Cycle { cycle });
        }
        let hash = blake3::hash(source.as_bytes());
        if let Some(loaded) = self.cached(&hash) {
            return Ok((loaded.value, loaded.key));
        }
        {
            let mut state = self.state.borrow_mut();
            state.loading.push(name.to_owned());
            state.frames.push(Vec::new());
        }
        let value = evaluate_file(name, source, &core_environment(), self);
        let mut state = self.state.borrow_mut();
        state.loading.pop();
        let mut uses = state.frames.pop().unwrap_or_default();
        uses.dedup();
        let value = value?;
        let mut hasher = blake3::Hasher::new();
        hasher.update(hash.as_bytes());
        for (used, key) in &uses {
            hasher.update(used.as_bytes());
            hasher.update(key.as_bytes());
        }
        let key = hasher.finalize();
        state.loads += 1;
        let loaded = Loaded {
            name: name.to_owned(),
            uses,
            value,
            key,
        };
        state.files.insert(hash, loaded.clone());
        Ok((loaded.value, loaded.key))
    }

    /// The cached value of a source, when every module it used still has the key it had.
    fn cached(&self, hash: &Key) -> Option<Loaded> {
        let loaded = self.state.borrow().files.get(hash).cloned()?;
        let current = loaded
            .uses
            .iter()
            .all(|(name, key)| self.load(name).is_ok_and(|(_, now)| now == *key));
        current.then_some(loaded)
    }

    fn native(&self, module: &Module) -> Result<Native, ModuleError> {
        if let Some(native) = self.state.borrow().natives.get(&module.name) {
            return Ok(native.clone());
        }
        let native = self.bridge_native(module)?;
        let mut state = self.state.borrow_mut();
        state.loads += 1;
        state.natives.insert(module.name.clone(), native.clone());
        Ok(native)
    }

    /// Each declaration in order: a definition is parsed and run with the members before it and
    /// those of the required modules in scope. A module that declares givens is a function from
    /// the record of them, as a file with givens is: its definitions are a file whose givens are
    /// the module's (`with_givens`).
    fn bridge_native(&self, module: &Module) -> Result<Native, ModuleError> {
        let mut environment = core_environment();
        for required in &module.requires {
            if let Some(other) = self.natives.get(required) {
                environment.extend(self.native(other)?.members);
            }
        }
        let givens: Vec<(&str, &nagelfluh_module::Given)> = module
            .declarations
            .iter()
            .filter_map(|d| match &d.kind {
                Kind::Given(given) => Some((d.name.as_str(), given)),
                _ => None,
            })
            .collect();
        let mut members = Vec::new();
        let mut unmapped = Vec::new();
        let mut definitions = Vec::new();
        for declaration in &module.declarations {
            let mapped = match &declaration.kind {
                Kind::Given(_) if !givens.is_empty() => continue,
                Kind::Definition { source } if !givens.is_empty() => {
                    definitions.push((declaration.name.as_str(), source.as_str()));
                    continue;
                }
                Kind::Definition { source } => definition(source, &environment),
                _ => {
                    let types = |name: &str| {
                        let found = environment.get(name);
                        found.filter(|t| t.get::<OpaqueType>().is_some()).cloned()
                    };
                    let bridged = member(&module.name, declaration, &types);
                    match &declaration.kind {
                        Kind::Uncurried(constant) => {
                            bridged.and_then(|curried| uncurried(constant, curried, &environment))
                        }
                        _ => bridged,
                    }
                }
            };
            match mapped {
                Ok(term) => {
                    environment.insert(declaration.name.clone(), term.clone());
                    members.push((declaration.name.clone(), term));
                }
                Err(why) => unmapped.push((declaration.name.clone(), why)),
            }
        }
        let record_error = |error| ModuleError::Record {
            name: module.name.clone(),
            error,
        };
        let mut given_types: Vec<(String, Option<Term>)> = givens
            .iter()
            .map(|(name, given)| {
                let base = match &given.ty {
                    nagelfluh_module::Type::Named(ty) => environment.get(ty).cloned(),
                    _ => None,
                };
                ((*name).to_owned(), base)
            })
            .collect();
        let constants: Vec<&str> = members.iter().map(|(name, _)| name.as_str()).collect();
        let mut offers: Vec<String> = constants.iter().map(|&n| n.to_owned()).collect();
        let value = if givens.is_empty() {
            given_types.clear();
            record(&members).map_err(record_error)?
        } else {
            let source = givens_file(&givens, &constants, &definitions);
            match source.and_then(|source| {
                evaluate_file(&module.name, &source, &environment, self).map_err(unmapped_of)
            }) {
                Ok(function) => {
                    offers.extend(definitions.iter().map(|(name, _)| (*name).to_owned()));
                    function
                }
                Err(why) => {
                    given_types.clear();
                    unmapped.extend(givens.iter().map(|(n, _)| ((*n).to_owned(), why.clone())));
                    unmapped.extend(
                        definitions
                            .iter()
                            .map(|(n, _)| ((*n).to_owned(), why.clone())),
                    );
                    record(&members).map_err(record_error)?
                }
            }
        };
        Ok(Native {
            members,
            value,
            offers,
            givens: given_types,
            unmapped,
        })
    }
}

/// The label of the record of a native module's givens inside the file `givens_file` writes.
const GIVENS_RECORD: &str = "module_givens";

/// The file of a native module with givens: its givens stated as a file states them, each bound
/// to its name, the definitions in order, and the record of the constants and the definitions
/// provided.
fn givens_file(
    givens: &[(&str, &nagelfluh_module::Given)],
    constants: &[&str],
    definitions: &[(&str, &str)],
) -> Result<String, Unmapped> {
    let mut stated = Vec::new();
    for (name, given) in givens {
        let ty = type_source(&given.ty).ok_or_else(|| Unmapped::Function {
            parameter: (*name).to_owned(),
        })?;
        stated.push(format!("{name}: {ty}"));
    }
    let mut lines = vec![format!("{GIVENS_RECORD} = given ({});", stated.join(", "))];
    lines.extend(
        givens
            .iter()
            .map(|(name, _)| format!("{name} = {GIVENS_RECORD}.{name};")),
    );
    lines.extend(
        definitions
            .iter()
            .map(|(name, source)| format!("{name} = {source};")),
    );
    let provided: Vec<String> = constants
        .iter()
        .chain(definitions.iter().map(|(name, _)| name))
        .map(|name| format!("{name}: {name}"))
        .collect();
    lines.push(format!("provide ({})", provided.join(", ")));
    Ok(lines.join("\n"))
}

/// A declared type as source: numbers as `Num` or a tuple of them, a base type by its name in
/// scope; `None` for a function.
fn type_source(ty: &nagelfluh_module::Type) -> Option<String> {
    use nagelfluh_module::Type;
    match ty {
        Type::Num(1) => Some("Num".into()),
        Type::Num(width) => Some(format!("({})", vec!["Num"; *width].join(", "))),
        Type::Named(name) => Some(name.clone()),
        Type::Function { .. } => None,
    }
}

/// The name the builtin of an uncurried constant has inside the function written around it.
const CURRIED: &str = "curried";
/// The parameter of that function: the record of the constant's parameters.
const ARGUMENTS: &str = "arguments";

/// The function from the record of `constant`'s parameters, each under its name, that applies
/// the builtin `curried` to them in order.
fn uncurried(
    constant: &nagelfluh_module::Constant,
    curried: Term,
    environment: &Environment,
) -> Result<Term, Unmapped> {
    let read = |p: &nagelfluh_module::Parameter| format!(" {ARGUMENTS}.{}", p.name);
    let applied: String = constant.parameters.iter().map(read).collect();
    let source = format!("{ARGUMENTS} => {CURRIED}{applied}");
    let mut inside = environment.clone();
    inside.insert(CURRIED.to_owned(), curried);
    definition(&source, &inside)
}

/// Why the file of a native module's definitions failed, for each of its definitions.
fn unmapped_of(error: ModuleError) -> Unmapped {
    match error {
        ModuleError::Syntax { errors, .. } => Unmapped::DefinitionSyntax { errors },
        ModuleError::Check { findings, .. } => Unmapped::DefinitionRuns { findings },
        _ => Unmapped::DefinitionRuns { findings: vec![] },
    }
}

/// A native module's definition: its source run in `environment`.
fn definition(source: &str, environment: &Environment) -> Result<Term, Unmapped> {
    let parsed =
        parse_term(source, environment).map_err(|errors| Unmapped::DefinitionSyntax { errors })?;
    let ran = run(&parsed.program.without_places(), &[]);
    let failed = ran.findings.iter().any(|f| f.severity() == Severity::Error);
    match ran.value {
        Some(value) if !failed && parsed.givens.is_empty() => Ok(value),
        _ => Err(Unmapped::DefinitionRuns {
            findings: ran.findings,
        }),
    }
}

/// The record of `members`: each a label on the level of its value, the lowest when several.
fn record(members: &[(String, Term)]) -> Result<Term, AlgebraError> {
    let fields: Vec<Term> = members
        .iter()
        .map(|(name, value)| {
            let level = levels(value).first().copied().unwrap_or(0);
            field(name, level, value)
        })
        .collect::<Result<_, _>>()?;
    tuple(&fields)
}

/// The labels of the boxes of a value's first alternative.
pub(crate) fn labels(value: &Term) -> Vec<String> {
    let words = alternatives(value);
    let Some(word) = words.first() else {
        return Vec::new();
    };
    word.iter()
        .filter_map(|atom| {
            let (Boxed, content) = atom.get::<Boxed>()?;
            let (Named { name, .. }, ()) = content.first()?.get::<Named>()?;
            Some(name.to_string())
        })
        .collect()
}

/// A file's value: parsed in `environment` with `host` for its `use`s, checked, and run; a
/// function of the record of its givens when it has any.
fn evaluate_file(
    name: &str,
    source: &str,
    environment: &Environment,
    host: &Host,
) -> Result<Term, ModuleError> {
    let parsed = parse_file(source, environment, host).map_err(|errors| syntax(name, errors))?;
    if !parsed.holes.is_empty() {
        return Err(ModuleError::Open { name: name.into() });
    }
    let supply = |error| ModuleError::Supply {
        name: name.into(),
        error,
    };
    let checked = evaluate_parsed(&parsed, Supply::Types).map_err(supply)?;
    failing(name, &checked.findings)?;
    let program = offered(name, &parsed)?;
    let ran = run(&program, &[]);
    failing(name, &ran.findings)?;
    ran.value.ok_or_else(|| ModuleError::Check {
        name: name.into(),
        findings: ran.findings,
    })
}

/// The syntax errors of a module; a cycle met inside it is the cycle itself.
fn syntax(name: &str, errors: Vec<SyntaxError>) -> ModuleError {
    if let [SyntaxError::Module { error, .. }] = errors.as_slice()
        && let ModuleError::Cycle { .. } = **error
    {
        return (**error).clone();
    }
    ModuleError::Syntax {
        name: name.into(),
        errors,
    }
}

fn failing(name: &str, findings: &[Finding]) -> Result<(), ModuleError> {
    if findings.iter().any(|f| f.severity() == Severity::Error) {
        return Err(ModuleError::Check {
            name: name.into(),
            findings: findings.to_vec(),
        });
    }
    Ok(())
}

/// The program a file offers, without its places: its value, or with givens
/// `(x :: (l0: T0, ..)) => (g0 = x.l0; ..; program)`, given i bound to `x.li`.
fn offered(name: &str, parsed: &crate::parse::Parsed) -> Result<Program, ModuleError> {
    let body = parsed.program.without_places();
    if parsed.givens.is_empty() {
        return Ok(body);
    }
    let mut labels = Vec::new();
    for given in &parsed.givens {
        let label = given.label.clone().ok_or_else(|| ModuleError::Unlabelled {
            name: name.into(),
            span: given.span.clone(),
        })?;
        labels.push(Arc::<str>::from(label));
    }
    let domain = Program::Tuple(
        parsed
            .givens
            .iter()
            .zip(&labels)
            .map(|(given, label)| Program::Field {
                name: label.clone(),
                content: Arc::new(given.type_of.clone()),
                unlevelled: 0,
            })
            .collect(),
    );
    let bound = labels
        .iter()
        .enumerate()
        .rev()
        .fold(body, |body, (index, label)| Program::Define {
            value: Arc::new(Program::Get(
                Arc::new(Program::Variable(index)),
                label.clone(),
            )),
            body: Arc::new(body),
        });
    Ok(Program::lambda(domain, bound))
}
