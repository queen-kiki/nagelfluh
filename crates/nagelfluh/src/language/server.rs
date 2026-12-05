//! The language server protocol over a connection: whole texts sent on open and change, answers
//! from `Document`, places turned by `lines`. The one module that knows the protocol's types.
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
    Completion, DocumentSymbolRequest, GotoDefinition, HoverRequest, Request as RequestKind,
    SemanticTokensFullRequest,
};
use lsp_types::{
    CompletionItem, CompletionItemKind, CompletionOptions, CompletionResponse, Diagnostic,
    DiagnosticSeverity, DocumentSymbol, DocumentSymbolResponse, GotoDefinitionResponse, Hover,
    HoverContents, HoverProviderCapability, Location, MarkupContent, MarkupKind, OneOf,
    PublishDiagnosticsParams, Range, SemanticToken, SemanticTokenType, SemanticTokens,
    SemanticTokensFullOptions, SemanticTokensLegend, SemanticTokensOptions, SemanticTokensResult,
    ServerCapabilities, TextDocumentPositionParams, TextDocumentSyncCapability,
    TextDocumentSyncKind, Uri,
};
use serde_json::Value;

use super::lines::{Lines, Place};
use super::{CompletionKind, Document, Highlight, SymbolKind, TokenKind};
use crate::parse::Span;

/// What the diagnostics are said to come from.
const SOURCE: &str = "nagelfluh";

/// The token kinds in the order of the legend.
const TOKEN_KINDS: [TokenKind; 9] = [
    TokenKind::Keyword,
    TokenKind::Comment,
    TokenKind::Text,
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
                if let Some(published) = notified(&mut documents, notification) {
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
        SemanticTokensFullRequest::METHOD => {
            let asked: lsp_types::SemanticTokensParams = read(&method, params)?;
            let document = documents.get(asked.text_document.uri.as_str());
            to_value(document.map(semantic_tokens))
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

/// Keeps the open texts; after an open or a change, the diagnostics to publish.
fn notified(
    documents: &mut HashMap<String, Document>,
    notification: Notification,
) -> Option<Notification> {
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
            return Some(published(closed.text_document.uri, vec![]));
        }
        _ => return None,
    };
    let uri_str = uri.as_str().to_string();
    let document = catch_unwind(|| Document::for_uri(&uri_str, &text)).ok()?;
    let diagnostics = diagnostics(&document);
    documents.insert(uri_str, document);
    Some(published(uri, diagnostics))
}

fn published(uri: Uri, diagnostics: Vec<Diagnostic>) -> Notification {
    let params = PublishDiagnosticsParams {
        uri,
        diagnostics,
        version: None,
    };
    Notification::new(PublishDiagnostics::METHOD.to_string(), params)
}

fn diagnostics(document: &Document) -> Vec<Diagnostic> {
    let lines = Lines::new(document.text());
    document
        .diagnostics()
        .iter()
        .map(|diagnostic| Diagnostic {
            range: range(&lines, diagnostic.span.clone()),
            severity: Some(DiagnosticSeverity::ERROR),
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

fn definition(document: &Document, offset: usize, uri: Uri) -> Option<GotoDefinitionResponse> {
    let span = document.definition(offset)?;
    let range = range(&Lines::new(document.text()), span);
    Some(GotoDefinitionResponse::Scalar(Location { uri, range }))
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
        TokenKind::Text => SemanticTokenType::STRING,
        TokenKind::Number => SemanticTokenType::NUMBER,
        TokenKind::Operator => SemanticTokenType::OPERATOR,
        TokenKind::Given => SemanticTokenType::VARIABLE,
        TokenKind::Definition => SemanticTokenType::FUNCTION,
        TokenKind::Parameter => SemanticTokenType::PARAMETER,
        TokenKind::BaseType => SemanticTokenType::TYPE,
    }
}

fn range(lines: &Lines<'_>, span: Span) -> Range {
    let place = |offset| {
        let Place { line, column } = lines.place(offset);
        lsp_types::Position {
            line,
            character: column,
        }
    };
    Range {
        start: place(span.start),
        end: place(span.end),
    }
}
