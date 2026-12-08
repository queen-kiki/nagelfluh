//! The language server protocol over a connection: whole texts sent on open and change, answers
//! from `Document`, places turned by `lines`. The one module that knows the protocol's types.
//! Besides the diagnostics, an open or a change publishes what the document provides, in the
//! notification `nagelfluh/provided` of this server's own, for a client to show as lines; the
//! request `nagelfluh/preview` of its own answers the same for what is at a position.
//! A request it cannot read or does not know gets an error response; a notification it cannot
//! read is dropped; nothing a client sends ends the loop but `shutdown` or a closed connection.
//! Over 300 lines: each request is a short conversion between the protocol's types and ours.

use std::collections::HashMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

use lsp_server::{Connection, ErrorCode, Message, Notification, ProtocolError, Request, Response};
use lsp_types::notification::{
    DidChangeTextDocument, DidCloseTextDocument, DidOpenTextDocument,
    Notification as NotificationKind, PublishDiagnostics,
};
use lsp_types::request::{
    Completion, DocumentSymbolRequest, Formatting, GotoDefinition, HoverRequest,
    Request as RequestKind, SemanticTokensFullRequest,
};
use lsp_types::{
    CompletionItem, CompletionItemKind, CompletionOptions, CompletionResponse, Diagnostic,
    DiagnosticRelatedInformation, DiagnosticSeverity, DocumentSymbol, DocumentSymbolResponse,
    GotoDefinitionResponse, Hover, HoverContents, HoverProviderCapability, Location, MarkupContent,
    MarkupKind, OneOf, PublishDiagnosticsParams, Range, SemanticToken, SemanticTokenType,
    SemanticTokens, SemanticTokensFullOptions, SemanticTokensLegend, SemanticTokensOptions,
    SemanticTokensResult, ServerCapabilities, TextDocumentPositionParams,
    TextDocumentSyncCapability, TextDocumentSyncKind, TextEdit, Uri,
};
use serde_json::Value;

use super::lines::{Lines, Place};
use super::{CompletionKind, Document, Highlight, PreviewLines, SymbolKind, TokenKind};
use crate::parse::{Severity, Span, format_file};

/// What the diagnostics are said to come from.
const SOURCE: &str = "nagelfluh";

/// The notification of what a document provides.
const PROVIDED: &str = "nagelfluh/provided";

/// The request of what is at a position.
const PREVIEW: &str = "nagelfluh/preview";

/// What is at a position: `line` the line below which to show `rows`, each in pieces with the
/// semantic token type it is highlighted as, if any.
#[derive(serde::Serialize)]
struct PreviewAnswer {
    line: u32,
    rows: Vec<Vec<(String, Option<String>)>>,
}

/// What a document provides: `line` the line its `provide` statement ends on, and the lines to
/// show below it, each in pieces with the semantic token type it is highlighted as, if any. No
/// line and no rows when there is nothing to show.
#[derive(serde::Serialize)]
struct ProvidedParams {
    uri: Uri,
    line: Option<u32>,
    rows: Vec<Vec<(String, Option<String>)>>,
}

/// The token kinds in the order of the legend.
const TOKEN_KINDS: [TokenKind; 8] = [
    TokenKind::Keyword,
    TokenKind::Comment,
    TokenKind::Number,
    TokenKind::Operator,
    TokenKind::Given,
    TokenKind::Definition,
    TokenKind::Parameter,
    TokenKind::BaseType,
];

/// Why the server stopped before `exit`.
#[derive(Debug, thiserror::Error)]
pub enum ServeError {
    #[error("Protocol: {0}")]
    Protocol(#[from] ProtocolError),
    #[error("Client gone")]
    Disconnected,
}

/// What the server can answer.
pub fn capabilities() -> ServerCapabilities {
    let legend = SemanticTokensLegend {
        token_types: TOKEN_KINDS.iter().map(|kind| token_type(*kind)).collect(),
        token_modifiers: vec![],
    };
    ServerCapabilities {
        text_document_sync: Some(TextDocumentSyncCapability::Kind(TextDocumentSyncKind::FULL)),
        hover_provider: Some(HoverProviderCapability::Simple(true)),
        definition_provider: Some(OneOf::Left(true)),
        document_formatting_provider: Some(OneOf::Left(true)),
        document_symbol_provider: Some(OneOf::Left(true)),
        completion_provider: Some(CompletionOptions {
            trigger_characters: Some(vec![".".to_owned()]),
            ..CompletionOptions::default()
        }),
        semantic_tokens_provider: Some(
            SemanticTokensOptions {
                legend,
                full: Some(SemanticTokensFullOptions::Bool(true)),
                ..SemanticTokensOptions::default()
            }
            .into(),
        ),
        ..ServerCapabilities::default()
    }
}

/// Initializes, then answers until `shutdown` and `exit`, or until the client goes away.
pub fn serve(connection: &Connection) -> Result<(), ServeError> {
    let capabilities = serde_json::to_value(capabilities()).unwrap_or(Value::Null);
    connection.initialize(capabilities)?;
    let mut documents: HashMap<String, Document> = HashMap::new();
    for message in &connection.receiver {
        match message {
            Message::Request(request) => {
                if connection.handle_shutdown(&request)? {
                    return Ok(());
                }
                let response = respond(&documents, request);
                send(connection, response.into())?;
            }
            Message::Notification(notification) => {
                for published in notified(&mut documents, notification) {
                    send(connection, published.into())?;
                }
            }
            Message::Response(_) => {}
        }
    }
    Ok(())
}

fn send(connection: &Connection, message: Message) -> Result<(), ServeError> {
    connection
        .sender
        .send(message)
        .map_err(|_| ServeError::Disconnected)
}

/// The answer to a request; an error response if it cannot be read, is not known, or its
/// answer failed.
fn respond(documents: &HashMap<String, Document>, request: Request) -> Response {
    let id = request.id.clone();
    let answered = catch_unwind(AssertUnwindSafe(|| answer(documents, request)));
    match answered {
        Ok(Ok(result)) => Response::new_ok(id, result),
        Ok(Err((code, message))) => Response::new_err(id, code as i32, message),
        Err(_) => Response::new_err(id, ErrorCode::InternalError as i32, "Failed".to_string()),
    }
}

type Answer = Result<Value, (ErrorCode, String)>;

fn answer(documents: &HashMap<String, Document>, request: Request) -> Answer {
    let method = request.method.clone();
    let params = request.params;
    match method.as_str() {
        HoverRequest::METHOD => {
            let at: TextDocumentPositionParams = read(&method, params)?;
            to_value(at_place(documents, &at).and_then(|(d, o)| hover(d, o)))
        }
        GotoDefinition::METHOD => {
            let at: TextDocumentPositionParams = read(&method, params)?;
            let uri = at.text_document.uri.clone();
            let found = at_place(documents, &at).and_then(|(d, o)| definition(d, o, uri));
            to_value(found)
        }
        Completion::METHOD => {
            let at: TextDocumentPositionParams = read(&method, params)?;
            to_value(at_place(documents, &at).map(|(d, o)| completions(d, o)))
        }
        DocumentSymbolRequest::METHOD => {
            let asked: lsp_types::DocumentSymbolParams = read(&method, params)?;
            let document = documents.get(asked.text_document.uri.as_str());
            to_value(document.map(symbols))
        }
        Formatting::METHOD => {
            let asked: lsp_types::DocumentFormattingParams = read(&method, params)?;
            let document = documents.get(asked.text_document.uri.as_str());
            to_value(document.map(formatted))
        }
        SemanticTokensFullRequest::METHOD => {
            let asked: lsp_types::SemanticTokensParams = read(&method, params)?;
            let document = documents.get(asked.text_document.uri.as_str());
            to_value(document.map(semantic_tokens))
        }
        PREVIEW => {
            let at: TextDocumentPositionParams = read(&method, params)?;
            to_value(at_place(documents, &at).and_then(|(d, o)| preview(d, o)))
        }
        _ => Err((
            ErrorCode::MethodNotFound,
            format!("Unknown method {method}"),
        )),
    }
}

fn read<T: serde::de::DeserializeOwned>(
    method: &str,
    params: Value,
) -> Result<T, (ErrorCode, String)> {
    serde_json::from_value(params).map_err(|_| {
        (
            ErrorCode::InvalidParams,
            format!("Unreadable params of {method}"),
        )
    })
}

fn to_value(result: impl serde::Serialize) -> Answer {
    serde_json::to_value(result).map_err(|_| (ErrorCode::InternalError, "Failed".to_string()))
}

/// The document a position names, and the position as a byte offset.
fn at_place<'d>(
    documents: &'d HashMap<String, Document>,
    at: &TextDocumentPositionParams,
) -> Option<(&'d Document, usize)> {
    let document = documents.get(at.text_document.uri.as_str())?;
    let place = Place {
        line: at.position.line,
        column: at.position.character,
    };
    Some((document, Lines::new(document.text()).offset(place)))
}

/// Keeps the open texts; after an open, a change or a close, what to publish: the diagnostics
/// and what the document provides.
fn notified(
    documents: &mut HashMap<String, Document>,
    notification: Notification,
) -> Vec<Notification> {
    updated(documents, notification).unwrap_or_default()
}

fn updated(
    documents: &mut HashMap<String, Document>,
    notification: Notification,
) -> Option<Vec<Notification>> {
    let method = notification.method.clone();
    let params = notification.params;
    let (uri, text) = match method.as_str() {
        DidOpenTextDocument::METHOD => {
            let opened: lsp_types::DidOpenTextDocumentParams =
                serde_json::from_value(params).ok()?;
            (opened.text_document.uri, opened.text_document.text)
        }
        DidChangeTextDocument::METHOD => {
            let changed: lsp_types::DidChangeTextDocumentParams =
                serde_json::from_value(params).ok()?;
            let whole = changed.content_changes.into_iter().last()?;
            (changed.text_document.uri, whole.text)
        }
        DidCloseTextDocument::METHOD => {
            let closed: lsp_types::DidCloseTextDocumentParams =
                serde_json::from_value(params).ok()?;
            documents.remove(closed.text_document.uri.as_str());
            let uri = closed.text_document.uri;
            return Some(vec![published(uri.clone(), vec![]), provided(uri, None)]);
        }
        _ => return None,
    };
    let uri_str = uri.as_str().to_string();
    let document = catch_unwind(|| Document::for_uri(&uri_str, &text)).ok()?;
    let notifications = vec![
        published(uri.clone(), diagnostics(&uri, &document)),
        provided(uri, Some(&document)),
    ];
    documents.insert(uri_str, document);
    Some(notifications)
}

fn published(uri: Uri, diagnostics: Vec<Diagnostic>) -> Notification {
    let params = PublishDiagnosticsParams {
        uri,
        diagnostics,
        version: None,
    };
    Notification::new(PublishDiagnostics::METHOD.to_string(), params)
}

/// The diagnostics of `document`, open at `uri`, with the other places each points at.
fn diagnostics(uri: &Uri, document: &Document) -> Vec<Diagnostic> {
    let lines = Lines::new(document.text());
    let related = |diagnostic: &super::Diagnostic| {
        let places = diagnostic
            .related
            .iter()
            .map(|(at, said)| DiagnosticRelatedInformation {
                location: Location {
                    uri: uri.clone(),
                    range: range(&lines, at.clone()),
                },
                message: said.clone(),
            });
        let places: Vec<_> = places.collect();
        (!places.is_empty()).then_some(places)
    };
    document
        .diagnostics()
        .iter()
        .map(|diagnostic| Diagnostic {
            range: range(&lines, diagnostic.span.clone()),
            related_information: related(diagnostic),
            severity: Some(match diagnostic.severity {
                Severity::Error => DiagnosticSeverity::ERROR,
                Severity::Warning => DiagnosticSeverity::WARNING,
            }),
            source: Some(SOURCE.to_string()),
            message: diagnostic.message.clone(),
            ..Diagnostic::default()
        })
        .collect()
}

fn hover(document: &Document, offset: usize) -> Option<Hover> {
    let found = document.hover(offset)?;
    Some(Hover {
        contents: HoverContents::Markup(MarkupContent {
            kind: MarkupKind::PlainText,
            value: found.text,
        }),
        range: Some(range(&Lines::new(document.text()), found.span)),
    })
}

/// The edit that formats `document`: none when it is formatted already or does not parse.
fn formatted(document: &Document) -> Vec<TextEdit> {
    let text = document.text();
    match format_file(text) {
        Ok(formatted) if formatted != text => {
            let whole = range(&Lines::new(text), 0..text.len());
            vec![TextEdit::new(whole, formatted)]
        }
        _ => Vec::new(),
    }
}

/// What `document` provides, for the document at `uri`; nothing to show without a document or
/// without a row.
fn provided(uri: Uri, document: Option<&Document>) -> Notification {
    let row = document.and_then(|d| Some((d, d.provided()?)));
    let params = match row {
        Some((document, row)) => ProvidedParams {
            uri,
            line: Some(Lines::new(document.text()).place(row.after).line),
            rows: rows(&row),
        },
        None => ProvidedParams {
            uri,
            line: None,
            rows: Vec::new(),
        },
    };
    Notification::new(PROVIDED.to_owned(), params)
}

fn preview(document: &Document, offset: usize) -> Option<PreviewAnswer> {
    let lines = document.preview_at(offset)?;
    Some(PreviewAnswer {
        line: Lines::new(document.text()).place(lines.after).line,
        rows: rows(&lines),
    })
}

/// The lines of `row`, each in pieces: a token with its semantic token type, the text between
/// without one.
fn rows(row: &PreviewLines) -> Vec<Vec<(String, Option<String>)>> {
    let mut rows = vec![Vec::new()];
    let mut piece = |text: &str, kind: Option<String>| {
        for (n, part) in text.split('\n').enumerate() {
            if n > 0 {
                rows.push(Vec::new());
            }
            if !part.is_empty() {
                let row = rows.last_mut().expect("rows start with one");
                row.push((part.to_owned(), kind.clone()));
            }
        }
    };
    let mut at = 0;
    for highlight in &row.highlights {
        piece(&row.text[at..highlight.span.start], None);
        let kind = token_type(highlight.kind).as_str().to_owned();
        piece(&row.text[highlight.span.clone()], Some(kind));
        at = highlight.span.end;
    }
    piece(&row.text[at..], None);
    rows
}

/// Every definition of the name at `offset`: a name is all of them.
fn definition(document: &Document, offset: usize, uri: Uri) -> Option<GotoDefinitionResponse> {
    let lines = Lines::new(document.text());
    let mut locations: Vec<Location> = document
        .definitions(offset)
        .into_iter()
        .map(|span| Location {
            uri: uri.clone(),
            range: range(&lines, span),
        })
        .collect();
    match locations.len() {
        0 => None,
        1 => locations.pop().map(GotoDefinitionResponse::Scalar),
        _ => Some(GotoDefinitionResponse::Array(locations)),
    }
}

fn completions(document: &Document, offset: usize) -> CompletionResponse {
    let items = document.completions(offset).into_iter().map(|completion| {
        let kind = match completion.kind {
            CompletionKind::Given => CompletionItemKind::VARIABLE,
            CompletionKind::Definition => CompletionItemKind::CONSTANT,
            CompletionKind::Parameter => CompletionItemKind::VARIABLE,
            CompletionKind::BaseType => CompletionItemKind::CLASS,
            CompletionKind::Keyword => CompletionItemKind::KEYWORD,
            CompletionKind::Module => CompletionItemKind::MODULE,
            CompletionKind::Function => CompletionItemKind::FUNCTION,
        };
        CompletionItem {
            label: completion.label,
            kind: Some(kind),
            detail: Some(completion.detail),
            ..CompletionItem::default()
        }
    });
    CompletionResponse::Array(items.collect())
}

#[allow(deprecated)] // `DocumentSymbol::deprecated` has to be written, being a public field.
fn symbols(document: &Document) -> DocumentSymbolResponse {
    let lines = Lines::new(document.text());
    let symbols = document.symbols().into_iter().map(|symbol| DocumentSymbol {
        name: symbol.name,
        detail: Some(symbol.detail),
        kind: match symbol.kind {
            SymbolKind::Given => lsp_types::SymbolKind::VARIABLE,
            SymbolKind::Definition => lsp_types::SymbolKind::CONSTANT,
            SymbolKind::Provides => lsp_types::SymbolKind::MODULE,
        },
        tags: None,
        deprecated: None,
        range: range(&lines, symbol.span),
        selection_range: range(&lines, symbol.name_span),
        children: None,
    });
    DocumentSymbolResponse::Nested(symbols.collect())
}

/// The tokens, each cut at line ends, as the protocol's deltas from the token before.
fn semantic_tokens(document: &Document) -> SemanticTokensResult {
    let lines = Lines::new(document.text());
    let mut data = vec![];
    let mut before = Place { line: 0, column: 0 };
    for Highlight { span, kind } in document.tokens() {
        let token_type = TOKEN_KINDS.iter().position(|k| *k == kind).unwrap_or(0) as u32;
        for stretch in lines.stretches(span) {
            let delta_line = stretch.start.line - before.line;
            let delta_start = match delta_line {
                0 => stretch.start.column - before.column,
                _ => stretch.start.column,
            };
            data.push(SemanticToken {
                delta_line,
                delta_start,
                length: stretch.length,
                token_type,
                token_modifiers_bitset: 0,
            });
            before = stretch.start;
        }
    }
    SemanticTokensResult::Tokens(SemanticTokens {
        result_id: None,
        data,
    })
}

fn token_type(kind: TokenKind) -> SemanticTokenType {
    match kind {
        TokenKind::Keyword => SemanticTokenType::KEYWORD,
        TokenKind::Comment => SemanticTokenType::COMMENT,
        TokenKind::Number => SemanticTokenType::NUMBER,
        TokenKind::Operator => SemanticTokenType::OPERATOR,
        TokenKind::Given => SemanticTokenType::VARIABLE,
        TokenKind::Definition => SemanticTokenType::FUNCTION,
        TokenKind::Parameter => SemanticTokenType::PARAMETER,
        TokenKind::BaseType => SemanticTokenType::TYPE,
    }
}

fn range(lines: &Lines<'_>, span: Span) -> Range {
    Range {
        start: position(lines, span.start),
        end: position(lines, span.end),
    }
}

fn position(lines: &Lines<'_>, offset: usize) -> lsp_types::Position {
    let Place { line, column } = lines.place(offset);
    lsp_types::Position {
        line,
        character: column,
    }
}
