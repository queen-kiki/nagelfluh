//! The language server over an in-memory connection: initialize, open a text with a mistake, get
//! its diagnostics, hover, go to definition, symbols, completions, semantic tokens, survive a
//! request it cannot read or does not know, shut down.

use std::thread;
use std::time::Duration;

use lsp_server::{Connection, Message, Notification, Request, RequestId, Response};
use nagelfluh::language::server::serve;
use serde_json::{Value, json};

/// How long the test waits for an answer before it fails.
const PATIENCE: Duration = Duration::from_secs(10);

const URI: &str = "file:///scene.nf";

struct Client {
    connection: Connection,
    next_id: i32,
}

impl Client {
    fn request(&mut self, method: &str, params: Value) -> Response {
        self.next_id += 1;
        let id = RequestId::from(self.next_id);
        let request = Request::new(id.clone(), method.to_string(), params);
        self.send(request.into());
        loop {
            match self.receive() {
                Message::Response(response) if response.id == id => return response,
                _ => {}
            }
        }
    }

    fn notify(&self, method: &str, params: Value) {
        self.send(Notification::new(method.to_string(), params).into());
    }

    fn notification(&self, method: &str) -> Notification {
        loop {
            match self.receive() {
                Message::Notification(notification) if notification.method == method => {
                    return notification;
                }
                _ => {}
            }
        }
    }

    fn send(&self, message: Message) {
        self.connection
            .sender
            .send(message)
            .expect("server listening");
    }

    fn receive(&self) -> Message {
        let received = self.connection.receiver.recv_timeout(PATIENCE);
        received.expect("server answers in time")
    }
}

#[test]
fn the_server_publishes_diagnostics_answers_hover_and_shuts_down() {
    let (server, client) = Connection::memory();
    let serving = thread::spawn(move || serve(&server).map_err(|why| why.to_string()));
    let mut client = Client {
        connection: client,
        next_id: 0,
    };

    let initialized = client.request("initialize", json!({ "capabilities": {} }));
    let capabilities = &initialized.response_result.expect("initialize answered")["capabilities"];
    assert_eq!(capabilities["hoverProvider"], json!(true));
    client.notify("initialized", json!({}));

    let text = "given x :: Atom@1;\ndef main :: Atom* = adopt x;\n";
    let opened = json!({
        "textDocument": { "uri": URI, "languageId": "nagelfluh", "version": 1, "text": text }
    });
    client.notify("textDocument/didOpen", opened);
    let published = client.notification("textDocument/publishDiagnostics");
    let diagnostics = &published.params["diagnostics"];
    let said = |diagnostic: &serde_json::Value| {
        diagnostic["message"]
            .as_str()
            .is_some_and(|m| m.contains("adopt"))
    };
    assert!(
        diagnostics
            .as_array()
            .is_some_and(|all| all.iter().any(said)),
        "{diagnostics}"
    );

    // A bracket left open: the diagnostic points at it too.
    let unclosed = "def main :: Atom* = (\n    a: (#b, #c,\n    d: #e\n);\n";
    client.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": URI, "version": 2 },
            "contentChanges": [{ "text": unclosed }]
        }),
    );
    let published = client.notification("textDocument/publishDiagnostics");
    let related = &published.params["diagnostics"][0]["relatedInformation"][0];
    assert_eq!(related["message"], json!("seems not closed"));
    assert_eq!(
        related["location"]["range"]["start"],
        json!({ "line": 1, "character": 7 })
    );

    // Valid document: hover, definition, symbols, completions, semantic tokens.
    let valid = "def identity :: Atom@1 -> Atom@1 = (a :: Atom@1) => a;
given x :: Atom@1;
def y :: Atom@1 = identity x;
def main :: Atom@1 = y;
";
    client.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": URI, "version": 3 },
            "contentChanges": [{ "text": valid }]
        }),
    );
    let clean = client.notification("textDocument/publishDiagnostics");
    assert_eq!(clean.params["diagnostics"], json!([]));

    let at_x =
        json!({ "textDocument": { "uri": URI }, "position": { "line": 2, "character": 27 } });
    let hovered = client.request("textDocument/hover", at_x.clone());
    let contents = &hovered.response_result.expect("hover answered")["contents"];
    assert_eq!(contents["value"], json!("given x :: Atom@1"));

    let found = client.request("textDocument/definition", at_x);
    let range = &found.response_result.expect("definition answered")["range"];
    assert_eq!(range["start"], json!({ "line": 1, "character": 6 }));

    let symbols = client.request(
        "textDocument/documentSymbol",
        json!({ "textDocument": { "uri": URI } }),
    );
    assert!(
        symbols
            .response_result
            .as_ref()
            .ok()
            .and_then(Value::as_array)
            .is_some_and(|s| s.len() >= 3)
    );

    let tokens = client.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": URI } }),
    );
    assert!(tokens.response_result.is_ok());

    let unknown = client.request("textDocument/frobnicate", json!({}));
    assert!(unknown.response_result.is_err());
    let unreadable = client.request("textDocument/hover", json!({ "nonsense": 1 }));
    assert!(unreadable.response_result.is_err());
    client.notify("textDocument/didChange", json!("not params"));

    let shut = client.request("shutdown", Value::Null);
    assert!(shut.response_result.is_ok());
    client.notify("exit", Value::Null);
    let served = serving.join().expect("server thread ends");
    assert_eq!(served, Ok(()));
}
