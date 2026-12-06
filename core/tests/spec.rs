//! The SPEC, the Lean core and this crate name the same rules. A rule of `model/SPEC.md` ends
//! with the Lean declarations it is taken from; each exists in a file of the rule's section and
//! carries the rule's number in its doc comment. No Lean doc comment and no comment of this
//! crate carries a number that is not a rule.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

/// A rule of the SPEC: its number, the Lean names after its `·`, the files of its section.
struct Rule {
    number: String,
    names: Vec<String>,
    files: Vec<String>,
}

fn model() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../model")
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

/// The texts between backticks.
fn backticked(text: &str) -> Vec<String> {
    text.split('`')
        .skip(1)
        .step_by(2)
        .map(str::to_owned)
        .collect()
}

/// Every `[section.rule]` in a text, without the brackets.
fn numbers(text: &str) -> Vec<String> {
    text.split('[')
        .skip(1)
        .filter_map(|rest| rest.split_once(']'))
        .map(|(inside, _)| inside)
        .filter(|inside| {
            inside.split_once('.').is_some_and(|(section, rule)| {
                let digits =
                    |part: &str| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
                digits(section) && digits(rule)
            })
        })
        .map(str::to_owned)
        .collect()
}

fn rules() -> Vec<Rule> {
    let spec = read(&model().join("SPEC.md"));
    let mut files = Vec::new();
    let mut found: Vec<(String, String, Vec<String>)> = Vec::new();
    let mut open = false;
    for line in spec.lines() {
        if let Some(named) = line.strip_prefix("Lean: ") {
            files = backticked(named)
                .into_iter()
                .filter(|name| name.ends_with(".lean"))
                .collect();
            open = false;
        } else if let Some(rest) = line.strip_prefix("- **[") {
            let (number, _) = rest.split_once(']').expect("a rule number closes");
            found.push((number.to_owned(), line.to_owned(), files.clone()));
            open = true;
        } else if open && line.starts_with("  ") {
            let (_, text, _) = found.last_mut().expect("a rule is open");
            text.push(' ');
            text.push_str(line.trim());
        } else {
            open = false;
        }
    }
    found
        .into_iter()
        .map(|(number, text, files)| {
            let names = text.rsplit_once(" · ").map(|(_, names)| backticked(names));
            let names = names.unwrap_or_else(|| panic!("[{number}] names no Lean declaration"));
            Rule {
                number,
                names,
                files,
            }
        })
        .collect()
}

/// The name a line declares: of a declaration, or of a constructor of the inductive it is in.
fn declared(line: &str, inductive: &mut Option<String>) -> Option<String> {
    const KEYWORDS: [&str; 7] = [
        "theorem",
        "def",
        "abbrev",
        "inductive",
        "structure",
        "class",
        "instance",
    ];
    const MODIFIERS: [&str; 3] = ["private", "protected", "noncomputable"];
    let mut rest = line.trim_start();
    while let Some(attribute) = rest.strip_prefix("@[") {
        rest = attribute.split_once(']')?.1.trim_start();
    }
    while let Some(modifier) = MODIFIERS.iter().find_map(|m| rest.strip_prefix(m)) {
        rest = modifier.trim_start();
    }
    let name_of = |text: &str| {
        let end = text.find(|c: char| c.is_whitespace() || ":({[".contains(c));
        text[..end.unwrap_or(text.len())].to_owned()
    };
    for keyword in KEYWORDS {
        if let Some(after) = rest
            .strip_prefix(keyword)
            .and_then(|after| after.strip_prefix(' '))
        {
            let name = name_of(after.trim_start());
            *inductive = (keyword == "inductive").then(|| name.clone());
            return Some(name);
        }
    }
    let constructor = rest.strip_prefix("| ").filter(|_| line.starts_with(' '))?;
    let name = name_of(constructor);
    let is_name = name.chars().all(|c| c.is_alphanumeric() || c == '_');
    inductive
        .as_ref()
        .filter(|_| is_name)
        .map(|of| format!("{of}.{name}"))
}

/// Each declaration of a Lean file with the rule numbers in the doc comment right above it.
fn declarations(lean: &str) -> BTreeMap<String, Vec<String>> {
    let mut found = BTreeMap::new();
    let mut inductive = None;
    let mut comment: Option<String> = None;
    let mut above: Option<String> = None;
    for line in lean.lines() {
        if comment.is_none() && line.contains("/--") {
            comment = Some(String::new());
        }
        if let Some(text) = &mut comment {
            text.push_str(line);
            if line.trim_end().ends_with("-/") {
                above = comment.take();
            }
            continue;
        }
        if let Some(name) = declared(line, &mut inductive) {
            found
                .entry(name)
                .or_insert_with(|| numbers(above.as_deref().unwrap_or("")));
        }
        above = None;
    }
    found
}

fn lean_files() -> BTreeMap<String, BTreeMap<String, Vec<String>>> {
    let directory = model().join("Core");
    fs::read_dir(&directory)
        .expect("model/Core is a directory")
        .map(|entry| entry.expect("an entry of model/Core").path())
        .filter(|path| {
            path.extension()
                .is_some_and(|extension| extension == "lean")
        })
        .map(|path| {
            let name = path
                .file_name()
                .expect("a file name")
                .to_string_lossy()
                .into_owned();
            (name, declarations(&read(&path)))
        })
        .collect()
}

#[test]
fn every_rule_names_lean_declarations_that_carry_its_number() {
    let lean = lean_files();
    let mut wrong = Vec::new();
    for rule in rules() {
        for name in &rule.names {
            let carried: Vec<_> = rule
                .files
                .iter()
                .filter_map(|file| lean.get(file)?.get(name))
                .collect();
            if carried != [&vec![rule.number.clone()]] {
                wrong.push(format!("[{}] {name}: {carried:?}", rule.number));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[test]
fn every_number_in_the_lean_core_is_named_by_its_rule() {
    let named: BTreeSet<(String, String)> = rules()
        .into_iter()
        .flat_map(|rule| {
            rule.names
                .into_iter()
                .map(move |name| (rule.number.clone(), name))
        })
        .collect();
    let mut wrong = Vec::new();
    for (file, declarations) in lean_files() {
        for (name, carried) in declarations {
            for number in carried {
                if !named.contains(&(number.clone(), name.clone())) {
                    wrong.push(format!("{file}: {name} carries [{number}]"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

fn rust_files(directory: &Path, into: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(directory).expect("a source directory") {
        let path = entry.expect("an entry of the sources").path();
        if path.is_dir() {
            rust_files(&path, into);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            into.push(path);
        }
    }
}

#[test]
fn every_rule_this_crate_cites_is_in_the_spec() {
    let known: BTreeSet<String> = rules().into_iter().map(|rule| rule.number).collect();
    let mut files = Vec::new();
    rust_files(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("src"),
        &mut files,
    );
    let mut wrong = Vec::new();
    for file in files {
        for line in read(&file)
            .lines()
            .filter(|line| line.trim_start().starts_with("//"))
        {
            for number in numbers(line)
                .into_iter()
                .filter(|number| !known.contains(number))
            {
                wrong.push(format!("{}: [{number}]", file.display()));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}
