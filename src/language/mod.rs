//! Language intelligence for nagelfluh documents: diagnostics, hover types, go-to-definition,
//! document symbols, completions (including module members), semantic tokens, and what the
//! document provides. Built on the
//! checker's findings, `editor::editor_graph` types, `parse::outline`, and `Host` modules.
//! Over 300 lines: one method per request of the editor, and the walks they share.

pub mod lines;
pub mod server;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::editor::{EditorGraph, EditorNode, GIVEN, Preview, editor_graph};
use crate::host::Host;
use crate::parse::{
    BASE_TYPES, KEYWORDS, MAIN, Outline, OutlineDefinition, OutlineFunction, Severity, Span,
    StatementKind, Token, WIDTH, core_environment, outline, print_lines, print_type_lines, related,
    with_comments,
};

/// A diagnostic at a byte span, and the other places it points at with what it says there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Span,
    pub message: String,
    pub severity: Severity,
    pub related: Vec<(Span, String)>,
}

/// Hover text and the span it covers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hover {
    pub span: Span,
    pub text: String,
}

/// What an expression is, as lines to show below where it ends, at `after`: `= value` or
/// `:: type` (`editor::Preview`), formatted to the width of a file, and its tokens.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreviewLines {
    pub after: usize,
    pub text: String,
    pub highlights: Vec<Highlight>,
}

/// The most lines of a preview shown; a longer one is cut.
const MAX_PREVIEW: usize = 40;

/// One completion item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Completion {
    pub label: String,
    pub kind: CompletionKind,
    pub detail: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompletionKind {
    Given,
    Definition,
    Parameter,
    BaseType,
    Keyword,
    Module,
    Function,
}

/// One document symbol.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Symbol {
    pub name: String,
    pub detail: String,
    pub kind: SymbolKind,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolKind {
    Given,
    Definition,
    Provides,
}

/// One semantic token.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Highlight {
    pub span: Span,
    pub kind: TokenKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Keyword,
    Comment,
    Number,
    Operator,
    Given,
    Definition,
    Parameter,
    BaseType,
}

/// A parsed and analysed nagelfluh document.
pub struct Document {
    text: String,
    host: Host,
    outline: Outline,
    graph: EditorGraph,
    diagnostics: Vec<Diagnostic>,
    /// Checked types by name (top-level and inner definitions, inputs, parameters).
    types: BTreeMap<String, String>,
    /// Input names (`name = given ...`).
    givens: BTreeSet<String>,
    /// Parameter names anywhere in the file.
    parameters: BTreeSet<String>,
}

impl Document {
    /// Analyses `text` against the standard modules.
    pub fn new(text: &str) -> Document {
        Document::with_host(text, Host::new().with_std())
    }

    /// Analyses `text` for a document URI, adding its parent directory to the host when it is a
    /// `file://` URI so sibling modules resolve.
    pub fn for_uri(uri: &str, text: &str) -> Document {
        let mut host = Host::new().with_std();
        if let Some(path) = uri.strip_prefix("file://")
            && let Some(dir) = Path::new(path).parent()
            && dir.is_dir()
        {
            host = host.with_directory(dir);
        }
        Document::with_host(text, host)
    }

    /// Analyses `text` with a caller-provided host.
    pub fn with_host(text: &str, host: Host) -> Document {
        let outline = outline(text);
        let graph = editor_graph(text, &host).unwrap_or_default();
        let mut diagnostics = Vec::new();
        for error in &graph.errors {
            let related = related(error).into_iter();
            diagnostics.push(Diagnostic {
                span: error.span(),
                message: error.to_string(),
                severity: Severity::Error,
                related: related.map(|(at, said)| (at, said.to_owned())).collect(),
            });
        }
        collect_findings(&graph, &mut diagnostics);
        diagnostics.sort_by_key(|d| d.span.start);
        diagnostics.dedup();

        let mut types = BTreeMap::new();
        let mut givens = BTreeSet::new();
        collect_types(&graph, &mut types, &mut givens);
        let mut parameters = BTreeSet::new();
        collect_parameters(&outline.definitions, &mut parameters);

        Document {
            text: text.to_owned(),
            host,
            outline,
            graph,
            diagnostics,
            types,
            givens,
            parameters,
        }
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    /// Hover information at byte `offset`: on the name of a definition, what it is; on a
    /// module's member, an input, a parameter or a core name, its type; anywhere else, what the
    /// innermost expression around it is.
    pub fn hover(&self, offset: usize) -> Option<Hover> {
        let Some((word, span)) = word_at(&self.text, offset) else {
            let (span, text) = self.expression_at(offset)?;
            return Some(Hover { span, text });
        };
        if let Some(text) = self.definition_preview(word) {
            return Some(Hover { span, text });
        }
        let expression = || {
            let (span, text) = self.expression_at(offset)?;
            Some(Hover { span, text })
        };
        if let Some((module, member)) = qualified_at(&self.text, &span)
            && !self.host.is_hidden(module, member)
            && let Some(ty) = self.member_type(module, member)
        {
            return Some(Hover {
                span,
                text: format!("{module}.{member} :: {ty}"),
            });
        }
        if let Some(ty) = self.types.get(word) {
            let prefix = if self.givens.contains(word) {
                "given "
            } else {
                ""
            };
            return Some(Hover {
                span,
                text: format!("{prefix}{word} :: {ty}"),
            });
        }
        if let Some(term) = core_environment().get(word) {
            return Some(Hover {
                span,
                text: format!("{word} :: {}", crate::parse::print(term)),
            });
        }
        expression()
    }

    /// What is at byte `offset`, as lines to show below it: on the name of a definition, the
    /// definition, else the innermost expression around it. Nothing on the value of `main`,
    /// which `provided` shows.
    pub fn preview_at(&self, offset: usize) -> Option<PreviewLines> {
        if !self.graph.errors.is_empty() {
            return None;
        }
        let named = word_at(&self.text, offset)
            .and_then(|(word, span)| Some((span, self.definition_preview(word)?)));
        let (span, text) = named.or_else(|| self.expression_at(offset))?;
        let provided = self.main().map(|main| &main.value.span);
        if provided.is_some_and(|provided| {
            self.text[provided.clone()].trim() == self.text[span.clone()].trim()
        }) {
            return None;
        }
        Some(PreviewLines {
            after: span.end,
            highlights: highlights(&text, |_| None),
            text,
        })
    }

    /// What the top-level definition `name` is, when the run reached its value.
    fn definition_preview(&self, name: &str) -> Option<String> {
        let definitions = self.outline.definitions.iter();
        let mut definitions = definitions.filter(|d| d.kind != StatementKind::Given);
        let definition = definitions.find(|d| d.name == name)?;
        let within = &definition.value.span;
        let (_, preview) = self
            .graph
            .previews
            .iter()
            .filter(|(span, _)| span.start >= within.start && span.end <= within.end)
            .max_by_key(|(span, _)| span.len())?;
        let prefix = match self.givens.contains(name) {
            true => format!("given {name} "),
            false => format!("{name} "),
        };
        Some(preview_text(&prefix, preview, WIDTH))
    }

    /// The innermost expression around `offset` that the run reached, and what it is.
    fn expression_at(&self, offset: usize) -> Option<(Span, String)> {
        let (span, preview) = self
            .graph
            .previews
            .iter()
            .filter(|(span, _)| span.start <= offset && offset < span.end)
            .min_by_key(|(span, _)| span.len())?;
        Some((span.clone(), preview_text("", preview, WIDTH)))
    }

    /// The definition of `main`, the file's result by convention.
    fn main(&self) -> Option<&OutlineDefinition> {
        let mut mains = self.outline.definitions.iter();
        mains.rfind(|d| d.name == MAIN)
    }

    /// What the document's `main` is, when it parses and `main` runs.
    pub fn provided(&self) -> Option<PreviewLines> {
        if !self.graph.errors.is_empty() {
            return None;
        }
        let statement = &self.main()?.statement_span;
        let text = preview_text("", self.graph.provided.as_ref()?, WIDTH);
        Some(PreviewLines {
            after: statement.end,
            highlights: highlights(&text, |_| None),
            text,
        })
    }

    /// Where the definitions of the identifier at byte `offset` are written, innermost first:
    /// a name is every definition of it in scope.
    pub fn definitions(&self, offset: usize) -> Vec<Span> {
        let Some((word, _)) = word_at(&self.text, offset) else {
            return Vec::new();
        };
        let mut found = Vec::new();
        find_definitions(
            &self.text,
            &self.outline.definitions,
            word,
            offset,
            &mut found,
        );
        found
    }

    /// Document symbols: top-level definitions and `provide`.
    pub fn symbols(&self) -> Vec<Symbol> {
        let mut out = Vec::new();
        for def in &self.outline.definitions {
            let is_given = self.givens.contains(&def.name);
            let detail = self.types.get(&def.name).cloned().unwrap_or_default();
            out.push(Symbol {
                name: def.name.clone(),
                detail,
                kind: if is_given {
                    SymbolKind::Given
                } else {
                    SymbolKind::Definition
                },
                span: def.statement_span.clone(),
                name_span: def.name_span.clone(),
            });
        }
        out
    }

    /// Completions at byte `offset`: module members after `m.`, otherwise in-scope names,
    /// builtins, modules, base types, and keywords.
    pub fn completions(&self, offset: usize) -> Vec<Completion> {
        self.completions_in(&self.text, offset)
    }

    /// Completions at byte `offset` of `text`, written at the end of the document: what a
    /// prompt typing after it is offered.
    pub fn completions_in(&self, text: &str, offset: usize) -> Vec<Completion> {
        if let Some(module) = dot_prefix(text, offset) {
            return self.module_completions(module);
        }
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        for (name, ty) in &self.types {
            if seen.insert(name.clone()) {
                let kind = if self.givens.contains(name) {
                    CompletionKind::Given
                } else if self.parameters.contains(name) {
                    CompletionKind::Parameter
                } else {
                    CompletionKind::Definition
                };
                out.push(Completion {
                    label: name.clone(),
                    kind,
                    detail: ty.clone(),
                });
            }
        }
        for name in BASE_TYPES {
            if seen.insert((*name).to_owned()) {
                out.push(Completion {
                    label: (*name).to_owned(),
                    kind: CompletionKind::BaseType,
                    detail: "builtin".to_owned(),
                });
            }
        }
        for (name, value) in core_environment() {
            if seen.insert(name.clone()) {
                let kind = match value {
                    nagelfluh_core::value::Value::Data { .. } => CompletionKind::BaseType,
                    _ => CompletionKind::Function,
                };
                out.push(Completion {
                    label: name.clone(),
                    kind,
                    detail: "builtin".to_owned(),
                });
            }
        }
        for module in self.host.names() {
            if seen.insert(module.clone()) {
                out.push(Completion {
                    label: module,
                    kind: CompletionKind::Module,
                    detail: "module".to_owned(),
                });
            }
        }
        for kw in KEYWORDS {
            if seen.insert((*kw).to_owned()) {
                out.push(Completion {
                    label: (*kw).to_owned(),
                    kind: CompletionKind::Keyword,
                    detail: "keyword".to_owned(),
                });
            }
        }
        out
    }

    fn module_completions(&self, module: &str) -> Vec<Completion> {
        let mut out = Vec::new();
        let Ok(members) = self.host.members(module) else {
            return out;
        };
        for member in members {
            if self.host.is_hidden(module, &member) {
                continue;
            }
            let detail = self.member_type(module, &member).unwrap_or_default();
            out.push(Completion {
                label: member,
                kind: CompletionKind::Function,
                detail,
            });
        }
        out
    }

    fn member_type(&self, module: &str, member: &str) -> Option<String> {
        let value = self.host.native_member(module, member)?;
        Some(crate::parse::print(&value))
    }

    /// Semantic tokens across the document, in the order written.
    pub fn tokens(&self) -> Vec<Highlight> {
        self.tokens_of(&self.text)
    }

    /// Semantic tokens of `text`, written at the end of the document, its names as the
    /// document has them: what a prompt typing after it shows.
    pub fn tokens_of(&self, text: &str) -> Vec<Highlight> {
        highlights(text, |name| {
            if self.givens.contains(name) {
                Some(TokenKind::Given)
            } else if self.parameters.contains(name) {
                Some(TokenKind::Parameter)
            } else if self.types.contains_key(name) {
                Some(TokenKind::Definition)
            } else {
                None
            }
        })
    }
}

/// `head` and `= value` or `:: type`, laid out to `width`, its lines after the first indented
/// under the value, at most `MAX_PREVIEW` of them.
fn preview_text(head: &str, preview: &Preview, width: usize) -> String {
    let sign = match preview {
        Preview::Value(_) => "= ",
        Preview::Type(_) => ":: ",
    };
    let head = format!("{head}{sign}");
    let indent = " ".repeat(head.chars().count());
    let width = width.saturating_sub(indent.len()).max(1);
    let lines = match preview {
        Preview::Value(value) => print_lines(value, width),
        Preview::Type(type_of) => print_type_lines(type_of, width),
    };
    let mut text = head;
    for (n, line) in lines.lines().enumerate() {
        if n == MAX_PREVIEW {
            text.push_str(&format!("\n{indent}…"));
            break;
        }
        if n > 0 {
            text.push_str(&format!("\n{indent}"));
        }
        text.push_str(line);
    }
    text
}

/// The tokens of `text` by kind; a name that is not a core type is what `name` says of it.
fn highlights(text: &str, name: impl Fn(&str) -> Option<TokenKind>) -> Vec<Highlight> {
    let mut out = Vec::new();
    for (tok, span) in with_comments(text) {
        let kind = match tok {
            Token::Comment(_) => TokenKind::Comment,
            Token::Lift
            | Token::Lower
            | Token::Mu(_)
            | Token::Unbox
            | Token::Fold
            | Token::Key
            | Token::Given
            | Token::Def
            | Token::Let
            | Token::Mod
            | Token::Use
            | Token::Native
            | Token::Private => TokenKind::Keyword,
            Token::Number(_) => TokenKind::Number,
            Token::Star
            | Token::Assign
            | Token::FatArrow
            | Token::Arrow
            | Token::DoubleColon
            | Token::Bar
            | Token::Bang
            | Token::At
            | Token::Hash => TokenKind::Operator,
            Token::Base(_) => TokenKind::BaseType,
            Token::Name(found) => match name(found) {
                Some(kind) => kind,
                None => continue,
            },
            _ => continue,
        };
        out.push(Highlight { span, kind });
    }
    out
}

fn collect_findings(graph: &EditorGraph, out: &mut Vec<Diagnostic>) {
    for (span, message) in &graph.warnings {
        out.push(Diagnostic {
            span: span.clone(),
            message: message.clone(),
            severity: Severity::Warning,
            related: Vec::new(),
        });
    }
    for finding in &graph.findings {
        if let Some(span) = &finding.span {
            out.push(Diagnostic {
                span: span.clone(),
                message: finding.message.clone(),
                severity: finding.severity,
                related: Vec::new(),
            });
        }
    }
    for node in &graph.nodes {
        for finding in &node.findings {
            if let Some(span) = &finding.span {
                out.push(Diagnostic {
                    span: span.clone(),
                    message: finding.message.clone(),
                    severity: finding.severity,
                    related: Vec::new(),
                });
            }
        }
        if let Some(inner) = &node.inner {
            collect_findings(inner, out);
        }
    }
}

fn collect_types(
    graph: &EditorGraph,
    types: &mut BTreeMap<String, String>,
    givens: &mut BTreeSet<String>,
) {
    for (name, ty) in &graph.parameters {
        if !ty.is_empty() {
            types.entry(name.clone()).or_insert_with(|| ty.clone());
        }
    }
    for node in &graph.nodes {
        collect_node_type(node, types, givens);
        if let Some(inner) = &node.inner {
            collect_types(inner, types, givens);
        }
    }
}

fn collect_node_type(
    node: &EditorNode,
    types: &mut BTreeMap<String, String>,
    givens: &mut BTreeSet<String>,
) {
    if let Some(label) = node.key.strip_prefix(GIVEN) {
        givens.insert(label.to_owned());
        if !node.ty.is_empty() {
            types.insert(label.to_owned(), node.ty.clone());
        }
    } else if !node.ty.is_empty() {
        types
            .entry(node.key.clone())
            .or_insert_with(|| node.ty.clone());
    }
}

fn collect_parameters(definitions: &[OutlineDefinition], out: &mut BTreeSet<String>) {
    for def in definitions {
        if let Some(func) = &def.value.function {
            collect_func_parameters(func, out);
        }
    }
}

fn collect_func_parameters(func: &OutlineFunction, out: &mut BTreeSet<String>) {
    for p in &func.parameters {
        out.insert(p.name.clone());
    }
    collect_parameters(&func.definitions, out);
    if let Some(nested) = &func.result.function {
        collect_func_parameters(nested, out);
    }
}

/// The definitions of `name` in scope at `offset` among `definitions` and inside those of them
/// whose function `offset` is in, innermost first, into `found`.
fn find_definitions(
    text: &str,
    definitions: &[OutlineDefinition],
    name: &str,
    offset: usize,
    found: &mut Vec<Span>,
) {
    for def in definitions {
        if def.statement_span.start <= offset
            && offset <= def.statement_span.end
            && let Some(func) = &def.value.function
        {
            find_in_function(text, func, &def.value.span, name, offset, found);
        }
    }
    let here = definitions.iter().filter(|d| d.name == name);
    found.extend(here.map(|d| d.name_span.clone()));
}

/// The definitions of `name` that the function `func`, written at `func_span`, binds around
/// `offset`: its parameters, and those inside it.
fn find_in_function(
    text: &str,
    func: &OutlineFunction,
    func_span: &Span,
    name: &str,
    offset: usize,
    found: &mut Vec<Span>,
) {
    find_definitions(text, &func.definitions, name, offset, found);
    if let Some(nested) = &func.result.function {
        find_in_function(text, nested, &func.result.span, name, offset, found);
    }
    if func.parameters.iter().any(|p| p.name == name)
        && let Some(slice) = text.get(func_span.clone())
        && let Some(at) = crate::parse::written_as(slice, name).into_iter().next()
    {
        found.push(func_span.start + at.start..func_span.start + at.end);
    }
}

fn is_ident(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn word_at(text: &str, offset: usize) -> Option<(&str, Span)> {
    let bytes = text.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let mut pos = offset.min(bytes.len());
    if pos == bytes.len() || !is_ident(bytes[pos]) {
        if pos > 0 && is_ident(bytes[pos - 1]) {
            pos -= 1;
        } else {
            return None;
        }
    }
    let mut start = pos;
    while start > 0 && is_ident(bytes[start - 1]) {
        start -= 1;
    }
    let mut end = pos + 1;
    while end < bytes.len() && is_ident(bytes[end]) {
        end += 1;
    }
    Some((&text[start..end], start..end))
}

fn qualified_at<'a>(text: &'a str, word_span: &Span) -> Option<(&'a str, &'a str)> {
    let bytes = text.as_bytes();
    if word_span.start < 2 || bytes[word_span.start - 1] != b'.' {
        return None;
    }
    let mod_end = word_span.start - 1;
    let mut mod_start = mod_end;
    while mod_start > 0 && is_ident(bytes[mod_start - 1]) {
        mod_start -= 1;
    }
    if mod_start == mod_end {
        return None;
    }
    Some((&text[mod_start..mod_end], &text[word_span.clone()]))
}

fn dot_prefix(text: &str, offset: usize) -> Option<&str> {
    let before = &text[..offset.min(text.len())];
    let trimmed = before.trim_end_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
    let without_dot = trimmed.strip_suffix('.')?;
    let mod_start = without_dot
        .rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .map_or(0, |at| at + 1);
    let module = &without_dot[mod_start..];
    (!module.is_empty()).then_some(module)
}
