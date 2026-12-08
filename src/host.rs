//! The host: where the modules a file `use`s come from, and their values. It serves the native
//! modules it is given (`native::NativeModule`), the files of the explicit sources and of the
//! directories it is constructed with, and nothing else: which files are modules is its
//! decision. Reading a directory is its edge; everything after takes text.
//!
//! A module is evaluated once and its value shared. A file's value is cached by the hash of its
//! content and of the modules it uses (BLAKE3), so an edited module is loaded again and an
//! unchanged one is not. A file without givens provides its value; a file with givens is a
//! function from the record of them. A name served as a native module and as a file is the file;
//! `native mod name;` reads the native side, the record of its members. A `native def` in the
//! file of a module, or in the open file, is the member of that name of the native module of the
//! same name (`declared`); each function of a native module must be declared so by its file.
//! Checking natives, their functions fail where they do not keep their declarations. A cycle of
//! `use` is `ModuleError::Cycle`. Knows the parser and the core's programs; no particular module. Over
//! 300 lines: one loader, its cache and its errors.

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, HashMap},
    path::PathBuf,
    sync::Arc,
};

use nagelfluh_core::{
    data::DataError,
    findings::Finding,
    program::{Operation, Operator},
    run::run,
    value::Value,
};

use crate::{
    native::{Lifted, Member, NativeModule, Whole},
    parse::{
        Environment, Parsed, Qualifier, Ran, Severity, Supply, SupplyError, SyntaxError,
        core_environment, evaluate_parsed, outline, parse_file, parse_native_term,
        record::{labels, record},
        severity,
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
    #[error("{name}: {error}")]
    Record { name: String, error: DataError },
    #[error("{name}: native {member} is not declared")]
    Undeclared { name: String, member: String },
}

/// What a `native def` is, by its native module.
#[derive(Clone)]
pub enum Declared {
    /// A value the host made.
    Value(Value),
    /// A function on data, as an operation: given the bound of its result, then its `arity`
    /// arguments.
    Function { operator: Operator, arity: usize },
}

/// The first error among `findings`, in words; a module that fails says why.
fn first_error(findings: &[Finding]) -> String {
    let error = findings
        .iter()
        .find(|f| severity(f.kind) == Severity::Error);
    error.map_or("errors".into(), |f| {
        crate::parse::message(f.kind, f.misfit.as_ref(), Ran::OnTypes)
    })
}

/// What the host has under a name.
enum Found<'a> {
    Native(&'a NativeModule),
    /// A file's source, and its path when it is read from a directory.
    File(String, Option<PathBuf>),
}

/// What identifies a loaded module's value: its content and those of the modules it uses.
type Key = blake3::Hash;

/// A file's name, value, the key of each module it used, and its own key.
#[derive(Clone)]
struct Loaded {
    name: String,
    uses: Vec<(String, Key)>,
    value: Value,
    key: Key,
}

#[derive(Default)]
struct State {
    /// Files by the hash of their source.
    files: HashMap<Key, Loaded>,
    /// Native modules' values by name.
    natives: HashMap<String, Value>,
    /// The files being loaded, outermost first.
    loading: Vec<String>,
    /// Per file being loaded, the modules it used so far.
    frames: Vec<Vec<(String, Key)>>,
    /// The files read from directories to load a module.
    paths: BTreeSet<PathBuf>,
    loads: usize,
    /// The operation of each native function declared so far, by module and member.
    operators: HashMap<(String, String), Operator>,
}

/// Where modules come from. See the module comment.
/// What the host's owner says about a name that is not defined: why, when it knows.
pub type Absent = Box<dyn Fn(&str) -> Option<String> + Send>;

#[derive(Default)]
pub struct Host {
    /// Why a name is not defined, when the host's owner knows (`set_absent`).
    absent: Option<Absent>,
    natives: BTreeMap<String, NativeModule>,
    /// Whether native functions fail where they do not keep their declarations.
    checks_natives: bool,
    sources: BTreeMap<String, String>,
    directories: Vec<PathBuf>,
    /// The open file: its directory is served too, the file itself is not a module.
    beside: RefCell<Option<PathBuf>>,
    state: RefCell<State>,
}

/// The extension of a module's file in a directory.
const EXTENSION: &str = "nf";

impl Host {
    pub fn new() -> Host {
        Host::default()
    }

    /// The host also serving `module` under its name.
    pub fn with_native(mut self, module: NativeModule) -> Host {
        self.natives.insert(module.name.clone(), module);
        self
    }

    /// The host with native functions that fail where they do not keep their declarations: a
    /// result outside the declared result type, or an argument of the declared domain they
    /// cannot read.
    pub fn checking_natives(mut self) -> Host {
        self.checks_natives = true;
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

    /// The host also serving the standard library (`std`, its `prelude`, and `tiny_std` with
    /// its native side).
    pub fn with_std(self) -> Host {
        self.with_directory(crate::modules::DIRECTORY)
            .with_native(crate::modules::tiny_std::module())
    }

    /// Serves the directory of the open file at `file` too, but not the file itself, in place
    /// of the directory of the file open before.
    pub fn serve_beside(&self, file: &std::path::Path) {
        *self.beside.borrow_mut() = Some(file.to_owned());
    }

    /// The directories served: those constructed with, then the open file's.
    fn served_directories(&self) -> Vec<PathBuf> {
        let mut directories = self.directories.clone();
        let beside = self.beside.borrow();
        let parent = beside.as_ref().and_then(|file| file.parent());
        if let Some(parent) = parent {
            let parent = match parent.as_os_str().is_empty() {
                true => std::path::Path::new("."),
                false => parent,
            };
            directories.push(parent.to_owned());
        }
        directories
    }

    /// Whether `name` is the open file's own.
    fn is_open_file(&self, name: &str) -> bool {
        let beside = self.beside.borrow();
        let stem = beside.as_ref().and_then(|file| file.file_stem());
        stem.is_some_and(|stem| stem == name)
    }

    /// The file `name` now has the text `source`.
    pub fn set_source(&mut self, name: &str, source: &str) {
        self.sources.insert(name.to_owned(), source.to_owned());
    }

    /// Asks `absent` why a name that a program reads is not defined; where it answers, that is
    /// the error, in place of the name not being defined.
    pub fn set_absent(&mut self, absent: Absent) {
        self.absent = Some(absent);
    }

    /// Why `name` is not defined, when the host's owner says.
    pub fn absent(&self, name: &str) -> Option<String> {
        self.absent.as_ref().and_then(|absent| absent(name))
    }

    /// The files on disk read to load modules so far, sorted: what to watch for a change.
    pub fn files(&self) -> Vec<PathBuf> {
        self.state.borrow().paths.iter().cloned().collect()
    }

    /// How many times a module was loaded: a file parsed and evaluated, or a native module's
    /// members made a record.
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
        names.retain(|name| !self.is_open_file(name));
        names.sort();
        names.dedup();
        names
    }

    /// The value of the native module `name`, whatever file is served under that name: what
    /// `native mod name;` reads, the record of its members. It is the same for as long as the
    /// host lives, so the file being loaded does not record it.
    pub fn native_side(&self, name: &str) -> Result<Value, ModuleError> {
        let Some(module) = self.natives.get(name) else {
            return Err(ModuleError::Unknown {
                name: name.to_owned(),
                known: self.natives.keys().cloned().collect(),
            });
        };
        self.native(module)
    }

    /// The value of the module `name`, recorded as used by the file being loaded.
    pub fn module(&self, name: &str) -> Result<Value, ModuleError> {
        let (value, key) = self.load(name)?;
        if let Some(frame) = self.state.borrow_mut().frames.last_mut() {
            frame.push((name.to_owned(), key));
        }
        Ok(value)
    }

    /// What `native def member` is in the file being loaded, or in the open file when none is:
    /// the member of that name of the native module of the file's name.
    pub fn declared(&self, member: &str) -> Option<Declared> {
        let module = self.own_name()?;
        let found = self.natives.get(&module)?.member(member)?;
        let name = format!("{module}.{member}");
        let checked = self.checks_natives;
        let (operation, arity): (Arc<dyn Operation>, usize) = match found {
            Member::Value(value) => return Some(Declared::Value(value.clone())),
            Member::Definition(_) => return None,
            Member::Function(function) => {
                let lifted = Lifted::new(name, function.clone(), checked);
                (Arc::new(lifted), function.arity())
            }
            Member::Operation { operation, arity } => (
                Arc::new(Whole::new(name, operation.clone(), checked)),
                *arity,
            ),
        };
        // The first operation made for a member stays: one member is one operator.
        let named = (module, member.to_owned());
        let mut state = self.state.borrow_mut();
        let operator = state.operators.entry(named).or_insert(Operator(operation));
        let operator = operator.clone();
        Some(Declared::Function { operator, arity })
    }

    /// The name of the file being loaded, or of the open file when none is.
    fn own_name(&self) -> Option<String> {
        if let Some(loading) = self.state.borrow().loading.last() {
            return Some(loading.clone());
        }
        let beside = self.beside.borrow();
        let stem = beside.as_ref()?.file_stem()?.to_str()?;
        Some(stem.to_owned())
    }

    /// The first function of the native module `name` that its file does not declare.
    fn undeclared(&self, name: &str) -> Result<(), ModuleError> {
        let Some(module) = self.natives.get(name) else {
            return Ok(());
        };
        let state = self.state.borrow();
        let declared = |member: &str| state.operators.contains_key(&(name.into(), member.into()));
        match module.functions().find(|member| !declared(member)) {
            None => Ok(()),
            Some(member) => Err(ModuleError::Undeclared {
                name: name.to_owned(),
                member: member.to_owned(),
            }),
        }
    }

    /// The labels of the module `name`'s value, in order: what `name.label` can read. Loads the
    /// module.
    pub fn members(&self, name: &str) -> Result<Vec<String>, ModuleError> {
        Ok(labels(&self.load(name)?.0))
    }

    /// The member `member` of the native module `name`: what `native mod name;` reads as
    /// `name.member`.
    pub fn native_member(&self, name: &str, member: &str) -> Option<Value> {
        let value = self.native(self.natives.get(name)?).ok()?;
        value.got(&Some(member.into())).ok()
    }

    /// Whether the file of the module `name` marks `member` `private` or `intrinsic`, and so
    /// does not offer it in completions.
    pub fn is_hidden(&self, name: &str, member: &str) -> bool {
        let Some(source) = self.source_of(name) else {
            return false;
        };
        let definitions = outline(&source).definitions;
        let written = definitions.into_iter().find(|d| d.name == member);
        written.is_some_and(|d| d.qualifier != Qualifier::Public)
    }

    /// The first module, by name, that provides `label`, among the native modules and the files
    /// loaded so far, other than those being loaded: a file not loaded yet is not read for it.
    pub fn provider_of(&self, label: &str) -> Option<String> {
        let provides = |value: &Value| labels(value).iter().any(|l| l == label);
        let mut candidates: Vec<(String, Value)> = self
            .natives
            .values()
            .filter_map(|module| Some((module.name.clone(), self.native(module).ok()?)))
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
            Found::File(source, _) => Some(source),
            Found::Native(_) => None,
        }
    }

    fn find(&self, name: &str) -> Result<Option<Found<'_>>, ModuleError> {
        if let Some(source) = self.sources.get(name) {
            return Ok(Some(Found::File(source.clone(), None)));
        }
        if name.chars().all(|c| c.is_alphanumeric() || c == '_') && !self.is_open_file(name) {
            for directory in &self.served_directories() {
                let path = directory.join(format!("{name}.{EXTENSION}"));
                if !path.is_file() {
                    continue;
                }
                return match std::fs::read_to_string(&path) {
                    Ok(source) => Ok(Some(Found::File(source, Some(path)))),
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

    fn load(&self, name: &str) -> Result<(Value, Key), ModuleError> {
        match self.find(name)? {
            None => Err(ModuleError::Unknown {
                name: name.to_owned(),
                known: self.names(),
            }),
            Some(Found::Native(module)) => {
                let value = self.native(module)?;
                let key = blake3::hash(format!("native {name}").as_bytes());
                Ok((value, key))
            }
            Some(Found::File(source, path)) => {
                if let Some(path) = path {
                    self.state.borrow_mut().paths.insert(path);
                }
                let loaded = self.file(name, &source)?;
                self.undeclared(name)?;
                Ok(loaded)
            }
        }
    }

    fn file(&self, name: &str, source: &str) -> Result<(Value, Key), ModuleError> {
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

    /// The value of the native module `module`, made once.
    fn native(&self, module: &NativeModule) -> Result<Value, ModuleError> {
        if let Some(value) = self.state.borrow().natives.get(&module.name) {
            return Ok(value.clone());
        }
        let value = native_value(module)?;
        let mut state = self.state.borrow_mut();
        state.loads += 1;
        state.natives.insert(module.name.clone(), value.clone());
        Ok(value)
    }
}

/// A native module's value: the record of its members in order, a value of the host as it is,
/// a definition run with the core and the members before it in scope. A function has no value
/// without its declaration, and is left out.
fn native_value(module: &NativeModule) -> Result<Value, ModuleError> {
    let mut environment = core_environment();
    let mut members = Vec::new();
    for (member, made) in &module.members {
        let value = match made {
            Member::Value(value) => value.clone(),
            Member::Definition(source) => {
                let name = format!("{}.{member}", module.name);
                definition(&module.name, &name, source, &environment)?
            }
            Member::Function(_) | Member::Operation { .. } => continue,
        };
        environment.insert(member.clone(), value.clone());
        members.push((member.clone(), value));
    }
    record(&members).map_err(|error| ModuleError::Record {
        name: module.name.clone(),
        error,
    })
}

/// The definition `name` of the native module `module`: `source` run in `environment`, its
/// `key` the module's.
fn definition(
    module: &str,
    name: &str,
    source: &str,
    environment: &Environment,
) -> Result<Value, ModuleError> {
    let parsed =
        parse_native_term(source, environment, module).map_err(|errors| syntax(name, errors))?;
    ran(name, &without_places(&parsed), Supply::Values(&[]))
}

/// `parsed` without its places: what a module finds is found where the module is used.
fn without_places(parsed: &Parsed) -> Parsed {
    Parsed {
        program: parsed.program.without_places(),
        ..parsed.clone()
    }
}

/// The value of `parsed` supplied so, when the run drops nothing.
fn ran(name: &str, parsed: &Parsed, supply: Supply) -> Result<Value, ModuleError> {
    let outcome = evaluate_parsed(parsed, supply).map_err(|error| ModuleError::Supply {
        name: name.into(),
        error,
    })?;
    failing(name, &outcome.findings)?;
    Ok(outcome.value)
}

/// A file's value: parsed in `environment` with `host` for its `use`s, checked, and run; a
/// function of the record of its givens when it has any.
fn evaluate_file(
    name: &str,
    source: &str,
    environment: &Environment,
    host: &Host,
) -> Result<Value, ModuleError> {
    let parsed = parse_file(source, environment, host).map_err(|errors| syntax(name, errors))?;
    ran(name, &parsed, Supply::Types)?;
    if parsed.givens.is_empty() {
        return ran(name, &without_places(&parsed), Supply::Values(&[]));
    }
    offered(name, &parsed)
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
    if findings.iter().any(|f| severity(f.kind) == Severity::Error) {
        return Err(ModuleError::Check {
            name: name.into(),
            findings: findings.to_vec(),
        });
    }
    Ok(())
}

/// What a file with givens offers: the function of the record of its givens that its program
/// is, made among what the file reads from around it.
fn offered(name: &str, parsed: &Parsed) -> Result<Value, ModuleError> {
    let around: Vec<Value> = parsed.around().collect();
    let made =
        run(&parsed.program.without_places(), &around).map_err(|error| ModuleError::Supply {
            name: name.into(),
            error: error.into(),
        })?;
    failing(name, &made.findings)?;
    Ok(made.value)
}
