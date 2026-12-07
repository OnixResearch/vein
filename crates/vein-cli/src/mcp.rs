//! `vein mcp`: a read-only Model Context Protocol server over stdio.
//!
//! Transport: line-delimited JSON-RPC 2.0 on stdin/stdout (one request per line, one
//! response per line); diagnostics go to stderr only. Request lines are capped at
//! [`MAX_LINE_BYTES`]; batches are rejected. The server never writes files: tools only
//! walk and read repositories.
//!
//! Tools:
//! * `vein_find_similar`: search-before-write. Checks a snippet (items, a method, or a
//!   function body) against the functions already in `repos`.
//! * `vein_scan_summary`: top ROI seam clusters and structural type clusters.
//! * `vein_recommend_crate`: where code shared by two crates of one workspace should live.

use std::collections::BTreeMap;
use std::io::{BufRead, ErrorKind, Write};
use std::path::{Path, PathBuf};

use serde_json::{Map, Value, json};
use vein_core::index::AnalysisConfig;
use vein_core::octet_api::{
    OctetSeamCheckConfig, check_candidate_against_corpus, snippet_has_top_level_receiver_fn,
};
use vein_core::workspace::WorkspaceGraph;
use vein_core::{Analyzer, CrossRepoPolicy, TestPolicy};

use crate::walk::{WalkOptions, resolve_repo_name, walk_cargo_manifests, walk_rs_files};

/// MCP protocol revision this server implements.
const PROTOCOL_VERSION: &str = "2024-11-05";
/// Largest accepted request line, excluding the newline.
const MAX_LINE_BYTES: usize = 4 * 1024 * 1024;
/// Most repositories one tool call may walk.
const MAX_REPOS: usize = 64;
const DEFAULT_MAX_RESULTS: usize = 20;
const MAX_RESULTS_CAP: usize = 200;
const DEFAULT_MAX_CLUSTERS: usize = 20;
const MAX_CLUSTERS_CAP: usize = 200;
const DEFAULT_SNIPPET_MIN_TOKENS: usize = 20;
const MAX_SNIPPET_MIN_TOKENS: usize = 100_000;
/// Repository and path of the virtual candidate file built from a snippet.
const SNIPPET_REPO: &str = "<snippet>";
const SNIPPET_PATH: &str = "snippet.rs";
const SNIPPET_FN: &str = "__vein_snippet";
const SNIPPET_IMPL: &str = "__VeinSnippet";

const PARSE_ERROR: i64 = -32700;
const INVALID_REQUEST: i64 = -32600;
const METHOD_NOT_FOUND: i64 = -32601;
const INVALID_PARAMS: i64 = -32602;

/// A JSON-RPC error returned to the client.
struct RpcError {
    code: i64,
    message: String,
}

impl RpcError {
    fn new(code: i64, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

/// Handle one request line; `None` for blank lines and notifications.
pub fn handle_rpc_line(line: &str) -> Option<String> {
    let trimmed = line.trim();
    if trimmed.is_empty() {
        return None;
    }
    if trimmed.len() > MAX_LINE_BYTES {
        return Some(oversized_response());
    }
    let response = match serde_json::from_str::<Value>(trimmed) {
        Ok(request) => handle_request(&request)?,
        Err(e) => error_response(
            Value::Null,
            &RpcError::new(PARSE_ERROR, format!("parse error: {e}")),
        ),
    };
    Some(encode(&response))
}

/// Serve requests from stdin until EOF.
pub fn run_mcp_stdio() -> Result<(), String> {
    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    serve(&mut stdin.lock(), &mut stdout.lock())
}

fn serve(reader: &mut impl BufRead, out: &mut impl Write) -> Result<(), String> {
    let mut buf = Vec::new();
    loop {
        buf.clear();
        let response = match read_bounded_line(reader, &mut buf)? {
            LineRead::Eof => return Ok(()),
            LineRead::Oversized => {
                eprintln!("vein mcp: rejected request line over {MAX_LINE_BYTES} bytes");
                Some(oversized_response())
            }
            LineRead::Line => match std::str::from_utf8(&buf) {
                Ok(line) => handle_rpc_line(line),
                Err(e) => {
                    eprintln!("vein mcp: request line is not UTF-8: {e}");
                    Some(encode(&error_response(
                        Value::Null,
                        &RpcError::new(PARSE_ERROR, "parse error: request line is not valid UTF-8"),
                    )))
                }
            },
        };
        if let Some(response) = response {
            out.write_all(response.as_bytes())
                .and_then(|()| out.write_all(b"\n"))
                .and_then(|()| out.flush())
                .map_err(|e| format!("failed to write MCP response: {e}"))?;
        }
    }
}

enum LineRead {
    Eof,
    Line,
    Oversized,
}

/// Read one `\n`-terminated line into `buf`, buffering at most [`MAX_LINE_BYTES`];
/// the rest of an oversized line is consumed and discarded.
fn read_bounded_line(reader: &mut impl BufRead, buf: &mut Vec<u8>) -> Result<LineRead, String> {
    let mut oversized = false;
    let mut saw_input = false;
    loop {
        let available = match reader.fill_buf() {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("failed to read MCP request: {e}")),
        };
        if available.is_empty() {
            return Ok(match (saw_input, oversized) {
                (false, _) => LineRead::Eof,
                (true, true) => LineRead::Oversized,
                (true, false) => LineRead::Line,
            });
        }
        saw_input = true;
        let newline = available.iter().position(|&b| b == b'\n');
        let chunk = &available[..newline.unwrap_or(available.len())];
        if !oversized {
            if buf.len() + chunk.len() > MAX_LINE_BYTES {
                oversized = true;
                buf.clear();
            } else {
                buf.extend_from_slice(chunk);
            }
        }
        let consumed = newline.map_or(available.len(), |pos| pos + 1);
        reader.consume(consumed);
        if newline.is_some() {
            return Ok(if oversized {
                LineRead::Oversized
            } else {
                LineRead::Line
            });
        }
    }
}

fn oversized_response() -> String {
    encode(&error_response(
        Value::Null,
        &RpcError::new(
            INVALID_REQUEST,
            format!("request line exceeds {MAX_LINE_BYTES} bytes"),
        ),
    ))
}

fn encode(value: &Value) -> String {
    serde_json::to_string(value).unwrap_or_else(|e| {
        format!(
            r#"{{"jsonrpc":"2.0","id":null,"error":{{"code":-32603,"message":"failed to encode response: {}"}}}}"#,
            e.to_string().replace(['"', '\\'], "'")
        )
    })
}

fn error_response(id: Value, error: &RpcError) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": { "code": error.code, "message": error.message },
    })
}

fn is_valid_rpc_id(id: &Value) -> bool {
    matches!(id, Value::Null | Value::String(_) | Value::Number(_))
}

/// Dispatch one parsed message; `None` for notifications (messages without `id`).
fn handle_request(request: &Value) -> Option<Value> {
    let Some(obj) = request.as_object() else {
        return Some(error_response(
            Value::Null,
            &RpcError::new(
                INVALID_REQUEST,
                "request must be a JSON object (batches are not supported)",
            ),
        ));
    };
    let id = obj.get("id").cloned();
    // JSON-RPC 2.0 §5: response `id` must be string, number, or null; sanitize any
    // invalid request `id` to `null` before emitting an error response.
    let error_id = id
        .as_ref()
        .filter(|v| is_valid_rpc_id(v))
        .cloned()
        .unwrap_or(Value::Null);
    let invalid =
        |message: &str| error_response(error_id.clone(), &RpcError::new(INVALID_REQUEST, message));
    if obj.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
        return Some(invalid("`jsonrpc` must be \"2.0\""));
    }
    let Some(method) = obj.get("method").and_then(Value::as_str) else {
        return Some(invalid("`method` must be a string"));
    };
    if let Some(ref raw_id) = id
        && !is_valid_rpc_id(raw_id)
    {
        return Some(invalid("`id` must be a string, number, or null"));
    }
    // Notifications get no response, and every method here is side-effect free.
    let id = id?;
    let params = obj.get("params").unwrap_or(&Value::Null);
    Some(match dispatch(method, params) {
        Ok(result) => json!({ "jsonrpc": "2.0", "id": id, "result": result }),
        Err(error) => error_response(id, &error),
    })
}

fn dispatch(method: &str, params: &Value) -> Result<Value, RpcError> {
    match method {
        "initialize" => Ok(json!({
            "protocolVersion": PROTOCOL_VERSION,
            "capabilities": { "tools": {} },
            "serverInfo": { "name": "vein", "version": env!("CARGO_PKG_VERSION") },
        })),
        "notifications/initialized" | "ping" => Ok(json!({})),
        "tools/list" => Ok(json!({ "tools": tool_definitions() })),
        "tools/call" => call_tool(params),
        other => Err(RpcError::new(
            METHOD_NOT_FOUND,
            format!("method not found: {other}"),
        )),
    }
}

fn tool_definitions() -> Value {
    let read_only = json!({ "readOnlyHint": true, "openWorldHint": false });
    let repos = json!({
        "type": "array",
        "items": { "type": "string" },
        "minItems": 1,
        "maxItems": MAX_REPOS,
        "description": "Repository directories to walk (absolute, or relative to the server's working directory)."
    });
    json!([
        {
            "name": "vein_find_similar",
            "description": "Search before writing: report functions and methods already in `repos` that are exact, literal-only, or near clones of a Rust snippet (whole items, a single fn or method, or a bare function body), ranked by similarity.",
            "annotations": read_only,
            "inputSchema": {
                "type": "object",
                "properties": {
                    "snippet": { "type": "string", "description": "Rust code to check." },
                    "repos": repos,
                    "min_tokens": {
                        "type": "integer", "minimum": 1, "maximum": MAX_SNIPPET_MIN_TOKENS,
                        "description": format!("Minimum normalized tokens per function (default {DEFAULT_SNIPPET_MIN_TOKENS}).")
                    },
                    "max_results": {
                        "type": "integer", "minimum": 1, "maximum": MAX_RESULTS_CAP,
                        "description": format!("Maximum results (default {DEFAULT_MAX_RESULTS}, capped at {MAX_RESULTS_CAP}).")
                    }
                },
                "required": ["snippet", "repos"],
                "additionalProperties": false
            }
        },
        {
            "name": "vein_scan_summary",
            "description": "Scan repositories for duplicated code and return the top earned-abstraction seam clusters by ROI plus structurally identical type clusters.",
            "annotations": read_only,
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repos": repos,
                    "include_same_repo": { "type": "boolean", "description": "Also report clones within one repository (default false)." },
                    "include_tests": { "type": "boolean", "description": "Include test code and test directories (default false)." },
                    "max_clusters": {
                        "type": "integer", "minimum": 1, "maximum": MAX_CLUSTERS_CAP,
                        "description": format!("Maximum clusters of each kind (default {DEFAULT_MAX_CLUSTERS}, capped at {MAX_CLUSTERS_CAP}).")
                    }
                },
                "required": ["repos"],
                "additionalProperties": false
            }
        },
        {
            "name": "vein_recommend_crate",
            "description": "Given two files in different crates of one Cargo workspace, recommend which crate should host their shared code without creating a dependency cycle.",
            "annotations": read_only,
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repo_root": { "type": "string", "description": "Workspace root directory." },
                    "left_path": { "type": "string", "description": "File path relative to `repo_root`." },
                    "right_path": { "type": "string", "description": "File path relative to `repo_root`." }
                },
                "required": ["repo_root", "left_path", "right_path"],
                "additionalProperties": false
            }
        }
    ])
}

fn call_tool(params: &Value) -> Result<Value, RpcError> {
    let Some(name) = params.get("name").and_then(Value::as_str) else {
        return Err(RpcError::new(
            INVALID_PARAMS,
            "`params.name` must be a string",
        ));
    };
    let empty = Map::new();
    let args = match params.get("arguments") {
        None | Some(Value::Null) => &empty,
        Some(Value::Object(args)) => args,
        Some(_) => {
            return Err(RpcError::new(
                INVALID_PARAMS,
                "`params.arguments` must be an object",
            ));
        }
    };
    let outcome = match name {
        "vein_find_similar" => find_similar(args),
        "vein_scan_summary" => scan_summary(args),
        "vein_recommend_crate" => recommend_crate(args),
        other => {
            return Err(RpcError::new(
                INVALID_PARAMS,
                format!("unknown tool: {other}"),
            ));
        }
    };
    let (text, is_error) = match outcome.and_then(|value| {
        serde_json::to_string_pretty(&value).map_err(|e| format!("failed to encode result: {e}"))
    }) {
        Ok(text) => (text, false),
        Err(message) => {
            eprintln!("vein mcp: {name}: {message}");
            (message, true)
        }
    };
    Ok(json!({ "content": [{ "type": "text", "text": text }], "isError": is_error }))
}

type Args = Map<String, Value>;

fn check_keys(args: &Args, allowed: &[&str]) -> Result<(), String> {
    match args.keys().find(|k| !allowed.contains(&k.as_str())) {
        Some(key) => Err(format!(
            "unknown argument `{key}` (expected one of: {})",
            allowed.join(", ")
        )),
        None => Ok(()),
    }
}

fn str_arg<'a>(args: &'a Args, key: &str) -> Result<&'a str, String> {
    args.get(key)
        .and_then(Value::as_str)
        .ok_or_else(|| format!("`{key}` must be a string"))
}

fn bool_arg(args: &Args, key: &str) -> Result<bool, String> {
    match args.get(key) {
        None | Some(Value::Null) => Ok(false),
        Some(value) => value
            .as_bool()
            .ok_or_else(|| format!("`{key}` must be a boolean")),
    }
}

/// Optional positive integer, clamped to `1..=max`.
fn usize_arg(args: &Args, key: &str, default: usize, max: usize) -> Result<usize, String> {
    match args.get(key) {
        None | Some(Value::Null) => Ok(default),
        Some(value) => value
            .as_u64()
            .map(|n| usize::try_from(n).unwrap_or(usize::MAX).clamp(1, max))
            .ok_or_else(|| format!("`{key}` must be a non-negative integer")),
    }
}

fn repos_arg(args: &Args) -> Result<Vec<PathBuf>, String> {
    let list = args
        .get("repos")
        .and_then(Value::as_array)
        .ok_or("`repos` must be an array of directory paths")?;
    if list.is_empty() || list.len() > MAX_REPOS {
        return Err(format!("`repos` must list 1 to {MAX_REPOS} directories"));
    }
    list.iter()
        .map(|v| {
            v.as_str()
                .filter(|s| !s.is_empty())
                .map(PathBuf::from)
                .ok_or_else(|| "`repos` entries must be non-empty strings".to_owned())
        })
        .collect()
}

/// Walk every repository, yielding `(repo_name, rel_path, source)` in input order.
fn for_each_source(
    repos: &[PathBuf],
    include_tests: bool,
    mut visit: impl FnMut(&str, String, String),
) -> Result<(), String> {
    let opts = WalkOptions {
        include_tests,
        excludes: Vec::new(),
    };
    for (name, dir) in crate::resolve_repo_names(repos)? {
        for file in walk_rs_files(dir, &opts)? {
            visit(&name, file.rel_path, file.source);
        }
    }
    Ok(())
}

/// How a snippet became a parsable candidate file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SnippetWrap {
    /// Parsed as-is (items, e.g. one or more `fn`s).
    File,
    /// A `self`-receiver method wrapped in `impl __VeinSnippet { .. }`.
    ImplMethod,
    /// Statements/expressions wrapped in `fn __vein_snippet() { .. }`.
    FunctionBody,
}

impl SnippetWrap {
    fn as_str(self) -> &'static str {
        match self {
            SnippetWrap::File => "file",
            SnippetWrap::ImplMethod => "impl-method",
            SnippetWrap::FunctionBody => "function-body",
        }
    }
}

/// Turn a snippet into a candidate file `extractor` can parse.
///
/// Inspects the real `syn` AST via [`snippet_has_top_level_receiver_fn`]:
/// * If `snippet` parses as a file containing a top-level `fn` with a `self` receiver,
///   wrap it as [`SnippetWrap::ImplMethod`] first (falling back to [`SnippetWrap::File`]
///   if other top-level items disallow `impl` wrapping).
/// * Otherwise try [`SnippetWrap::File`] first, then [`SnippetWrap::ImplMethod`] (for
///   impl-only items), then [`SnippetWrap::FunctionBody`].
fn virtual_candidate(snippet: &str, extractor: &Analyzer) -> Result<(String, SnippetWrap), String> {
    let impl_wrapped = (
        format!("impl {SNIPPET_IMPL} {{\n{snippet}\n}}\n"),
        SnippetWrap::ImplMethod,
    );
    let as_file = (snippet.to_owned(), SnippetWrap::File);
    let as_body = (
        format!("fn {SNIPPET_FN}() {{\n{snippet}\n}}\n"),
        SnippetWrap::FunctionBody,
    );
    let attempts = if snippet_has_top_level_receiver_fn(snippet) {
        [impl_wrapped, as_file, as_body]
    } else {
        [as_file, impl_wrapped, as_body]
    };
    attempts
        .into_iter()
        .find(|(source, _)| extractor.extract_source(source).is_some())
        .ok_or_else(|| {
            "`snippet` does not parse as Rust items, a method, or a function body".to_owned()
        })
}

fn find_similar(args: &Args) -> Result<Value, String> {
    check_keys(args, &["snippet", "repos", "min_tokens", "max_results"])?;
    let snippet = str_arg(args, "snippet")?;
    let repos = repos_arg(args)?;
    let min_tokens = usize_arg(
        args,
        "min_tokens",
        DEFAULT_SNIPPET_MIN_TOKENS,
        MAX_SNIPPET_MIN_TOKENS,
    )?;
    let max_results = usize_arg(args, "max_results", DEFAULT_MAX_RESULTS, MAX_RESULTS_CAP)?;

    let defaults = AnalysisConfig::default();
    // A unit needs `min_shared_shingles` shingles to be indexed at all, so small
    // `min_tokens` lowers it to what such a unit can have.
    let reachable_shingles = min_tokens.saturating_sub(defaults.shingle_width - 1).max(1);
    let config = OctetSeamCheckConfig {
        analysis: AnalysisConfig {
            min_fn_tokens: min_tokens,
            min_file_tokens: usize::MAX,
            min_shared_shingles: defaults.min_shared_shingles.min(reachable_shingles),
            max_matches: max_results,
            cross_repo: CrossRepoPolicy::CrossRepoOnly,
            ..defaults
        },
        include_type_shapes: true,
        ..OctetSeamCheckConfig::default()
    };
    let (candidate, wrap) = virtual_candidate(snippet, &Analyzer::new(config.analysis.clone()))?;

    let mut corpus: Vec<(String, String, String)> = Vec::new();
    for_each_source(&repos, false, |repo, path, source| {
        corpus.push((repo.to_owned(), path, source));
    })?;
    let mut diagnostics =
        check_candidate_against_corpus(SNIPPET_REPO, SNIPPET_PATH, &candidate, &corpus, &config);
    diagnostics.truncate(max_results);
    Ok(json!({
        "snippet_wrapped_as": wrap.as_str(),
        "files_scanned": corpus.len(),
        "result_count": diagnostics.len(),
        "results": diagnostics,
    }))
}

fn scan_summary(args: &Args) -> Result<Value, String> {
    check_keys(
        args,
        &[
            "repos",
            "include_same_repo",
            "include_tests",
            "max_clusters",
        ],
    )?;
    let repos = repos_arg(args)?;
    let include_same_repo = bool_arg(args, "include_same_repo")?;
    let include_tests = bool_arg(args, "include_tests")?;
    let max_clusters = usize_arg(args, "max_clusters", DEFAULT_MAX_CLUSTERS, MAX_CLUSTERS_CAP)?;

    let mut analyzer = Analyzer::new(AnalysisConfig {
        cross_repo: if include_same_repo {
            CrossRepoPolicy::IncludeSameRepo
        } else {
            CrossRepoPolicy::CrossRepoOnly
        },
        test_policy: if include_tests {
            TestPolicy::IncludeTests
        } else {
            TestPolicy::ExcludeTests
        },
        ..AnalysisConfig::default()
    });
    for_each_source(&repos, include_tests, |repo, path, source| {
        analyzer.ingest_source(repo, &path, &source);
    })?;
    let report = analyzer.finish();
    let seams: Vec<_> = report.clusters.iter().take(max_clusters).collect();
    let types: Vec<_> = report
        .structural_type_clusters
        .iter()
        .take(max_clusters)
        .collect();
    Ok(json!({
        "files_indexed": report.files_indexed,
        "files_skipped_parse_error": report.files_skipped_parse_error,
        "units_indexed": report.units_indexed,
        "match_count": report.matches.len(),
        "seam_cluster_count": report.clusters.len(),
        "structural_type_cluster_count": report.structural_type_clusters.len(),
        "seam_clusters": seams,
        "structural_type_clusters": types,
    }))
}

/// Repo-relative `/`-separated form of a user-supplied path.
fn normalize_rel_path(path: &str) -> String {
    let unified = path.replace('\\', "/");
    let mut rest = unified.as_str();
    while let Some(stripped) = rest.strip_prefix("./") {
        rest = stripped;
    }
    rest.to_owned()
}

fn recommend_crate(args: &Args) -> Result<Value, String> {
    check_keys(args, &["repo_root", "left_path", "right_path"])?;
    let root = Path::new(str_arg(args, "repo_root")?);
    let left = normalize_rel_path(str_arg(args, "left_path")?);
    let right = normalize_rel_path(str_arg(args, "right_path")?);
    let repo = resolve_repo_name(root);
    let manifests: BTreeMap<(String, String), String> =
        walk_cargo_manifests(root, &WalkOptions::default())?
            .into_iter()
            .map(|(rel_path, text)| ((repo.clone(), rel_path), text))
            .collect();
    let graph = WorkspaceGraph::from_manifests(&manifests);
    let crate_of = |path: &str| graph.crate_for_file(&repo, path).map(|c| c.name.clone());
    let (left_crate, right_crate) = (crate_of(&left), crate_of(&right));
    let recommendation = graph.recommend_shared_crate(&repo, &left, &right);
    let note = match (&left_crate, &right_crate, &recommendation) {
        (_, _, Some(_)) => None,
        (None, _, None) => Some(format!("no crate in this workspace owns `{left}`")),
        (_, None, None) => Some(format!("no crate in this workspace owns `{right}`")),
        (Some(_), Some(_), None) => {
            Some("both files belong to the same crate; extract within that crate".to_owned())
        }
    };
    Ok(json!({
        "repo": repo,
        "manifests_scanned": manifests.len(),
        "left_crate": left_crate,
        "right_crate": right_crate,
        "recommendation": recommendation,
        "note": note,
    }))
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::io::Cursor;
    use std::time::{SystemTime, UNIX_EPOCH};

    use super::*;

    const FN_ALPHA: &str = "pub fn verify_digest(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {\n    let mut acc = 0usize;\n    for b in input_bytes {\n        acc = acc.wrapping_add((*b as usize).wrapping_mul(31));\n    }\n    if expected_hex.is_empty() {\n        return Err(\"empty\".to_owned());\n    }\n    Ok(acc.wrapping_add(expected_hex.len()))\n}\n";
    const SNIPPET: &str = "pub fn check_hash(raw: &[u8], want: &str) -> Result<usize, String> {\n    let mut total = 0usize;\n    for byte in raw {\n        total = total.wrapping_add((*byte as usize).wrapping_mul(31));\n    }\n    if want.is_empty() {\n        return Err(\"empty\".to_owned());\n    }\n    Ok(total.wrapping_add(want.len()))\n}\n";

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Self {
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or_default();
            let path = std::env::temp_dir()
                .join(format!("vein-mcp-{label}-{}-{nanos}", std::process::id()));
            fs::create_dir_all(&path).unwrap();
            Self(path)
        }

        fn write(&self, rel: &str, content: &str) {
            let path = self.0.join(rel);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, content).unwrap();
        }

        fn path_str(&self, rel: &str) -> String {
            self.0.join(rel).to_string_lossy().into_owned()
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn rpc(request: &Value) -> Value {
        let line = handle_rpc_line(&request.to_string()).expect("request expects a response");
        serde_json::from_str(&line).unwrap()
    }

    /// Call a tool and return `(isError, parsed-or-raw text payload)`.
    fn call(name: &str, arguments: Value) -> (bool, Value) {
        let response = rpc(&json!({
            "jsonrpc": "2.0", "id": 7, "method": "tools/call",
            "params": { "name": name, "arguments": arguments }
        }));
        assert_eq!(response["id"], 7, "{response}");
        let result = &response["result"];
        let text = result["content"][0]["text"].as_str().unwrap();
        assert_eq!(result["content"][0]["type"], "text");
        let payload = serde_json::from_str(text).unwrap_or_else(|_| Value::String(text.to_owned()));
        (result["isError"].as_bool().unwrap(), payload)
    }

    #[test]
    fn initialize_ping_and_notifications() {
        let init = rpc(&json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}));
        assert_eq!(init["jsonrpc"], "2.0");
        assert_eq!(init["id"], 1);
        assert_eq!(init["result"]["protocolVersion"], "2024-11-05");
        assert_eq!(init["result"]["serverInfo"]["name"], "vein");
        assert_eq!(
            init["result"]["serverInfo"]["version"],
            env!("CARGO_PKG_VERSION")
        );
        assert_eq!(init["result"]["capabilities"], json!({"tools": {}}));

        let ping = rpc(&json!({"jsonrpc": "2.0", "id": "p", "method": "ping"}));
        assert_eq!(ping["id"], "p");
        assert_eq!(ping["result"], json!({}));

        assert!(
            handle_rpc_line(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#).is_none()
        );
        assert!(handle_rpc_line("   ").is_none());
    }

    #[test]
    fn tools_list_exposes_three_schemas() {
        let list = rpc(&json!({"jsonrpc": "2.0", "id": 2, "method": "tools/list"}));
        let tools = list["result"]["tools"].as_array().unwrap();
        let names: Vec<&str> = tools.iter().map(|t| t["name"].as_str().unwrap()).collect();
        assert_eq!(
            names,
            [
                "vein_find_similar",
                "vein_scan_summary",
                "vein_recommend_crate"
            ]
        );
        for tool in tools {
            assert_eq!(tool["inputSchema"]["type"], "object");
            assert_eq!(tool["annotations"]["readOnlyHint"], true);
        }
        assert_eq!(
            tools[0]["inputSchema"]["required"],
            json!(["snippet", "repos"])
        );
    }

    #[test]
    fn protocol_errors_never_panic() {
        let parse = rpc_raw("{not json");
        assert_eq!(parse["error"]["code"], PARSE_ERROR);
        assert_eq!(parse["id"], Value::Null);

        let unknown = rpc(&json!({"jsonrpc": "2.0", "id": 3, "method": "resources/list"}));
        assert_eq!(unknown["error"]["code"], METHOD_NOT_FOUND);
        assert_eq!(unknown["id"], 3);

        assert_eq!(rpc_raw("[]")["error"]["code"], INVALID_REQUEST);
        assert_eq!(
            rpc_raw(r#"{"id":1,"method":"ping"}"#)["error"]["code"],
            INVALID_REQUEST
        );
        assert_eq!(
            rpc_raw(r#"{"jsonrpc":"2.0","id":1}"#)["error"]["code"],
            INVALID_REQUEST
        );

        let bad_tool = rpc(
            &json!({"jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": {"name": "rm_rf"}}),
        );
        assert_eq!(bad_tool["error"]["code"], INVALID_PARAMS);
        let (is_error, message) = call("vein_scan_summary", json!({"repos": [], "bogus": 1}));
        assert!(is_error);
        assert!(
            message
                .as_str()
                .unwrap()
                .contains("unknown argument `bogus`"),
            "{message}"
        );
        let (is_error, message) = call(
            "vein_find_similar",
            json!({"snippet": "fn (", "repos": ["/nonexistent"]}),
        );
        assert!(is_error, "{message}");
    }

    fn rpc_raw(line: &str) -> Value {
        serde_json::from_str(&handle_rpc_line(line).unwrap()).unwrap()
    }

    #[test]
    fn stdio_loop_bounds_lines_and_survives_bad_input() {
        let mut input = Vec::new();
        input.extend_from_slice(b"{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\"}\n");
        input.extend(std::iter::repeat_n(b'x', MAX_LINE_BYTES + 10));
        input.push(b'\n');
        input.extend_from_slice(b"\xff\xfe\n");
        input
            .extend_from_slice(b"{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}\n");
        input.extend_from_slice(b"{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"ping\"}");
        let mut out = Vec::new();
        serve(&mut Cursor::new(input), &mut out).unwrap();
        let lines: Vec<Value> = String::from_utf8(out)
            .unwrap()
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        assert_eq!(lines.len(), 4, "{lines:?}");
        assert_eq!(lines[0]["id"], 1);
        assert_eq!(lines[1]["error"]["code"], INVALID_REQUEST);
        assert_eq!(lines[2]["error"]["code"], PARSE_ERROR);
        assert_eq!(lines[3]["id"], 2);
    }

    #[test]
    fn find_similar_ranks_existing_clones_of_snippet() {
        let repo = TempDir::new("find");
        repo.write("src/lib.rs", FN_ALPHA);
        repo.write("src/other.rs", "pub fn hello() -> u8 { 1 }\n");
        let (is_error, payload) = call(
            "vein_find_similar",
            json!({"snippet": SNIPPET, "repos": [repo.path_str("")], "max_results": 5}),
        );
        assert!(!is_error, "{payload}");
        assert_eq!(payload["snippet_wrapped_as"], "file");
        assert_eq!(payload["files_scanned"], 2);
        assert_eq!(payload["result_count"], 1, "{payload}");
        let hit = &payload["results"][0];
        assert_eq!(hit["rule_id"], "vein/exact-clone");
        assert_eq!(hit["counterpart_symbol"], "verify_digest");
        assert_eq!(hit["counterpart_path"], "src/lib.rs");
        assert_eq!(hit["jaccard"], 1.0);
    }

    #[test]
    fn find_similar_wraps_methods_and_bodies() {
        let repo = TempDir::new("wrap");
        let method = "impl Hasher {\n    pub fn digest(&self, raw: &[u8]) -> usize {\n        let mut total = self.seed;\n        for byte in raw {\n            total = total.wrapping_add((*byte as usize).wrapping_mul(31));\n        }\n        total.wrapping_add(raw.len())\n    }\n}\n";
        repo.write(
            "src/lib.rs",
            &format!("pub struct Hasher {{ seed: usize }}\n{method}"),
        );
        let snippet_method = "pub fn checksum(&self, data: &[u8]) -> usize {\n    let mut acc = self.seed;\n    for b in data {\n        acc = acc.wrapping_add((*b as usize).wrapping_mul(31));\n    }\n    acc.wrapping_add(data.len())\n}";
        let (is_error, payload) = call(
            "vein_find_similar",
            json!({"snippet": snippet_method, "repos": [repo.path_str("")]}),
        );
        assert!(!is_error, "{payload}");
        assert_eq!(payload["snippet_wrapped_as"], "impl-method");
        assert_eq!(
            payload["results"][0]["counterpart_symbol"], "Hasher::digest",
            "{payload}"
        );

        let (is_error, payload) = call(
            "vein_find_similar",
            json!({"snippet": "let x = 1;\nx + 1", "repos": [repo.path_str("")], "min_tokens": 1}),
        );
        assert!(!is_error, "{payload}");
        assert_eq!(payload["snippet_wrapped_as"], "function-body");
    }

    #[test]
    fn scan_summary_reports_seam_and_type_clusters() {
        let root = TempDir::new("scan");
        root.write(
            "alpha/src/lib.rs",
            &format!("{FN_ALPHA}\npub struct JobA {{ pub id: String, pub retries: u32 }}\n"),
        );
        root.write(
            "beta/src/lib.rs",
            &format!("{SNIPPET}\npub struct JobB {{ pub id: String, pub retries: u32 }}\n"),
        );
        root.write("beta/tests/t.rs", FN_ALPHA);
        let repos = json!([root.path_str("alpha"), root.path_str("beta")]);
        let (is_error, payload) = call(
            "vein_scan_summary",
            json!({"repos": repos, "max_clusters": 1}),
        );
        assert!(!is_error, "{payload}");
        assert_eq!(payload["files_indexed"], 2);
        assert_eq!(payload["seam_cluster_count"], 1);
        assert_eq!(payload["seam_clusters"][0]["member_count"], 2);
        assert_eq!(payload["seam_clusters"][0]["repo_count"], 2);
        assert_eq!(payload["structural_type_cluster_count"], 1);

        let (_, with_tests) = call(
            "vein_scan_summary",
            json!({"repos": repos, "include_tests": true, "include_same_repo": true}),
        );
        assert_eq!(with_tests["files_indexed"], 3);
        assert_eq!(
            with_tests["seam_clusters"][0]["member_count"], 3,
            "{with_tests}"
        );

        let (is_error, _) = call(
            "vein_scan_summary",
            json!({"repos": [root.path_str("missing")]}),
        );
        assert!(is_error);
    }

    #[test]
    fn recommend_crate_uses_workspace_graph() {
        let root = TempDir::new("ws");
        root.write("Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
        root.write(
            "crates/app-core/Cargo.toml",
            "[package]\nname = \"app-core\"\nversion = \"0.1.0\"\n",
        );
        root.write("crates/app-core/src/lib.rs", "");
        for name in ["app-api", "app-cli"] {
            root.write(
                &format!("crates/{name}/Cargo.toml"),
                &format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n\n[dependencies]\napp-core = {{ path = \"../app-core\" }}\n"),
            );
        }
        let (is_error, payload) = call(
            "vein_recommend_crate",
            json!({
                "repo_root": root.path_str(""),
                "left_path": "./crates/app-api/src/lib.rs",
                "right_path": "crates/app-cli/src/main.rs"
            }),
        );
        assert!(!is_error, "{payload}");
        assert_eq!(payload["left_crate"], "app-api");
        assert_eq!(payload["right_crate"], "app-cli");
        assert_eq!(
            payload["recommendation"]["recommendation"],
            "existing-common-dependency"
        );
        assert_eq!(payload["recommendation"]["target_crate"], "app-core");

        let (_, same) = call(
            "vein_recommend_crate",
            json!({"repo_root": root.path_str(""), "left_path": "crates/app-api/src/a.rs", "right_path": "crates/app-api/src/b.rs"}),
        );
        assert_eq!(same["recommendation"], Value::Null);
        assert!(same["note"].as_str().unwrap().contains("same crate"));
    }

    #[test]
    fn invalid_request_sanitizes_non_scalar_id_to_null() {
        for raw in [
            r#"{"jsonrpc":"2.0","id":{"bad":1},"method":"ping"}"#,
            r#"{"jsonrpc":"2.0","id":[1,2],"method":"ping"}"#,
            r#"{"jsonrpc":"2.0","id":true,"method":"ping"}"#,
            r#"{"id":{"bad":1},"method":"ping"}"#,
            r#"{"jsonrpc":"2.0","id":{"bad":1}}"#,
        ] {
            let resp = rpc_raw(raw);
            assert_eq!(resp["error"]["code"], INVALID_REQUEST, "{raw} -> {resp}");
            assert_eq!(resp["id"], Value::Null, "{raw} -> {resp}");
        }
    }

    #[test]
    fn find_similar_handles_doc_comment_free_fn_and_generic_fn_bound_method() {
        let repo = TempDir::new("ast-wrap");
        repo.write(
            "src/lib.rs",
            concat!(
                "pub fn free_digest(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {\n",
                "    let mut acc = 0usize;\n",
                "    for b in input_bytes {\n",
                "        acc = acc.wrapping_add((*b as usize).wrapping_mul(31));\n",
                "    }\n",
                "    if expected_hex.is_empty() {\n",
                "        return Err(\"empty\".to_owned());\n",
                "    }\n",
                "    Ok(acc.wrapping_add(expected_hex.len()))\n",
                "}\n",
                "pub struct Hasher { seed: usize }\n",
                "impl Hasher {\n",
                "    pub fn digest<F: Fn(u8) -> usize>(&self, raw: &[u8], map: F) -> usize {\n",
                "        let mut total = self.seed;\n",
                "        for byte in raw {\n",
                "            total = total.wrapping_add(map(*byte).wrapping_mul(31));\n",
                "        }\n",
                "        total.wrapping_add(raw.len())\n",
                "    }\n",
                "}\n",
            ),
        );

        let doc_comment_free_fn = concat!(
            "/// Wraps fn helper(&self)\n",
            "pub fn check_free(raw: &[u8], want: &str) -> Result<usize, String> {\n",
            "    let mut total = 0usize;\n",
            "    for byte in raw {\n",
            "        total = total.wrapping_add((*byte as usize).wrapping_mul(31));\n",
            "    }\n",
            "    if want.is_empty() {\n",
            "        return Err(\"empty\".to_owned());\n",
            "    }\n",
            "    Ok(total.wrapping_add(want.len()))\n",
            "}\n",
        );
        let (is_error, payload) = call(
            "vein_find_similar",
            json!({"snippet": doc_comment_free_fn, "repos": [repo.path_str("")]}),
        );
        assert!(!is_error, "{payload}");
        assert_eq!(payload["snippet_wrapped_as"], "file", "{payload}");
        assert_eq!(payload["result_count"], 1, "{payload}");
        assert_eq!(
            payload["results"][0]["counterpart_symbol"], "free_digest",
            "{payload}"
        );

        let generic_method = concat!(
            "pub fn checksum<G: Fn(u8) -> usize>(&self, data: &[u8], project: G) -> usize {\n",
            "    let mut acc = self.seed;\n",
            "    for b in data {\n",
            "        acc = acc.wrapping_add(project(*b).wrapping_mul(31));\n",
            "    }\n",
            "    acc.wrapping_add(data.len())\n",
            "}\n",
        );
        let (is_error, payload) = call(
            "vein_find_similar",
            json!({"snippet": generic_method, "repos": [repo.path_str("")]}),
        );
        assert!(!is_error, "{payload}");
        assert_eq!(payload["snippet_wrapped_as"], "impl-method", "{payload}");
        assert_eq!(payload["result_count"], 1, "{payload}");
        assert_eq!(
            payload["results"][0]["counterpart_symbol"], "Hasher::digest",
            "{payload}"
        );
    }

    #[test]
    fn receiver_detection() {
        assert!(snippet_has_top_level_receiver_fn("pub fn a(&self) {}"));
        assert!(snippet_has_top_level_receiver_fn(
            "fn a(&'a mut self, x: u8) {}"
        ));
        assert!(snippet_has_top_level_receiver_fn("fn a(mut self) {}"));
        assert!(snippet_has_top_level_receiver_fn(
            "pub fn checksum<G: Fn(u8) -> usize>(&self, x: u8, g: G) -> usize { g(x) }"
        ));
        assert!(!snippet_has_top_level_receiver_fn("fn a(selfish: u8) {}"));
        assert!(!snippet_has_top_level_receiver_fn(
            "/// Wraps fn helper(&self)\npub fn free_digest(x: u8) -> u8 { x }"
        ));
        assert!(!snippet_has_top_level_receiver_fn("let x = 1;"));
    }
}
