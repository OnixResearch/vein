//! `vein mcp`: a read-only Model Context Protocol server over stdio.
//!
//! Transport: line-delimited JSON-RPC 2.0 on stdin/stdout (one request per line, one
//! response per line); diagnostics go to stderr only. Request lines are capped at
//! [`MAX_LINE_BYTES`]; batches are rejected. The server never writes files: tools only
//! walk and read repositories.
//!
//! One [`McpServer`] serves the whole stdio session and keeps an in-memory index per
//! repository: each walked file's `(mtime, len)` stamp, BLAKE3, contents, and the
//! extraction-derived data the tools need. A repeat call re-reads only files whose stamp
//! changed (or was too recent to trust), re-extracts only files whose content changed,
//! and prunes deleted files. Least-recently-used repositories are evicted to keep the
//! index within [`MAX_INDEXED_REPOS`], [`MAX_INDEXED_FILES`], and
//! [`MAX_INDEXED_SOURCE_BYTES`].
//!
//! Tools:
//! * `vein_find_similar`: search-before-write. Checks a snippet (items, a method, or a
//!   function body) against the functions already in `repos`.
//! * `vein_scan_summary`: top ROI seam clusters and structural type clusters.
//! * `vein_recommend_crate`: where code shared by two crates of one workspace should live.
//! * `vein_index_stats`: index size and cumulative hit/miss counts; `clear` drops it.
//! * `vein_find_algo_equiv`: bounded e-graph algorithmic equivalence across Rust repos.
//! * `vein_check_semantic_drift`: semantic-drift candidate discovery with optional Lean 4 verification.
//! * `vein_check_rust_nickel_drift`: cross-language Rust <-> Nickel contract drift discovery with optional Lean 4 verification.
//! * `vein_preflight`: T-0 pre-implementation guardrail lookup (fleet primitives, Kamacite domain newtypes, Mneme playbook pitfalls).

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::io::{BufRead, ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use clap::Parser;
use rayon::prelude::*;
use serde_json::{Map, Value, json};
use vein_core::algo_equiv::find_algorithmic_equivalences_from_groups;
use vein_core::effect_index::effect_names;
use vein_core::extract::check_lean_proof_soundness_tokens;
use vein_core::fleet_index::{DEFAULT_MIN_LEAF_FN_TOKENS, FleetExtractionMatch, FleetLeafIndex};
use vein_core::valence_cache::{ProvenanceBadges, ValenceProofCache};
use vein_core::index::AnalysisConfig;
use vein_core::intern::compute_shingles_tokens;
use vein_core::lang::lean_elab::{
    ELAB_LEAN_SCHEMA_VERSION, ElaboratedDeclKind, ElaboratedLeanExport,
    extract_elaborated_lean_json,
};
use vein_core::nickel_rust_equiv::{
    RustNickelDriftCandidate, RustNickelDriftFinding, build_rust_nickel_finding,
    find_rust_nickel_candidates_from_groups, plan_rust_nickel_tightening,
};
use vein_core::normalize::FileExtraction;
use vein_core::octet_api::{
    OctetSeamCheckConfig, OctetSeamDiagnostic, RULE_FLEET_LEAF_DUPLICATE, RULE_TYPE_SHAPE_CLONE,
    check_candidate_against_corpus, check_candidate_against_fleet_index, diagnostics_from_report,
    snippet_has_top_level_receiver_fn,
};
use vein_core::semantic_drift::{
    DriftCandidate, DriftRelation, SemanticDriftConfig, SemanticDriftFinding,
    classify_drift_probes, find_semantic_drift_candidates_from_groups, is_high_confidence_drift,
    parse_bv_decide_counterexample, synthesize_full_input_witness,
};
use vein_core::workspace::WorkspaceGraph;
use vein_core::{
    Analyzer, CrossRepoPolicy, DepMatchScope, ExactMatchKind, SourceLanguage, SourceRole,
    TestPolicy, UnitKind, Visibility,
};

use crate::cache::CacheKey;
use crate::deps::{
    DepDepth, DepEcosystem, DepResolveOptions, DepsMode, ResolvedDep, parse_deps_mode,
    resolve_dependencies,
};
use crate::walk::{
    WalkOptions, bound_utf8_snippet, canonical_or_self, language_of, resolve_repo_name,
    walk_filtered_paths, walk_source_files,
};

/// MCP protocol revision this server implements.
const PROTOCOL_VERSION: &str = "2024-11-05";
/// Largest accepted request line, excluding the newline.
const MAX_LINE_BYTES: usize = 4 * 1024 * 1024;
/// Most repositories one tool call may walk.
const MAX_REPOS: usize = 64;
/// Most elaborated Lean JSON files one tool call may ingest.
const MAX_LEAN_ELAB_JSON_PATHS: usize = 64;
/// Maximum byte length of a paired `proof_template` attached to a search result.
const MAX_PROOF_TEMPLATE_BYTES: usize = 4096;
const DEFAULT_MAX_RESULTS: usize = 20;
const MAX_RESULTS_CAP: usize = 200;
const DEFAULT_MAX_CLUSTERS: usize = 20;
const MAX_CLUSTERS_CAP: usize = 200;
const DEFAULT_ALGO_MIN_NODES: usize = 3;
const MAX_ALGO_MIN_NODES: usize = 10_000;
const DEFAULT_ALGO_MAX_MATCHES: usize = 50;
const MAX_ALGO_MATCHES_CAP: usize = 500;
const DEFAULT_DRIFT_MIN_SIMILARITY: f64 = 0.55;
const DEFAULT_DRIFT_MAX_FINDINGS: usize = 30;
const MAX_DRIFT_FINDINGS_CAP: usize = 200;
const MAX_EXCLUDE_GLOBS: usize = 128;
const DEFAULT_SNIPPET_MIN_TOKENS: usize = 20;
/// Lower default token floor when filtering for proof/goal units (`#statement`/`#proof`/`#spec`/`#body`)
/// or querying elaborated `Lean.Expr` exports, where short theorems like `n + 0 = n` are ~10-15 tokens.
const DEFAULT_FILTERED_MIN_TOKENS: usize = 6;
const MAX_SNIPPET_MIN_TOKENS: usize = 100_000;
/// Repository and path of the virtual candidate file built from a snippet.
const SNIPPET_REPO: &str = "<snippet>";
const SNIPPET_PATH: &str = "snippet.rs";
const SNIPPET_FN: &str = "__vein_snippet";
const SNIPPET_IMPL: &str = "__VeinSnippet";

/// Most repositories the session index retains.
const MAX_INDEXED_REPOS: usize = 64;
/// Most files (sources plus manifests) the session index retains.
const MAX_INDEXED_FILES: usize = 50_000;
/// Most file-content bytes the session index retains.
const MAX_INDEXED_SOURCE_BYTES: u64 = 512 * 1024 * 1024;
/// Most dependency packages the separate dependency digest cache retains.
const MAX_DEP_PACKAGES: usize = 512;
/// Most dependency file digests/extractions retained across cached dependency packages.
const MAX_DEP_FILES: usize = 50_000;
/// A file modified this recently may change again within the same timestamp tick, so
/// its `(mtime, len)` stamp alone does not prove the contents unchanged.
const RACY_WINDOW: Duration = Duration::from_secs(2);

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

/// Command-line arguments for `vein mcp`.
#[derive(Debug, Clone, Default, Parser)]
#[command(
    name = "vein mcp",
    about = "Read-only Model Context Protocol stdio server"
)]
pub struct McpArgs {
    /// Path to a Valence proof-cache JSON (`valence.verification-cache.v1`;
    /// defaults to `$VEIN_VALENCE_CACHE` or `~/.cache/vein/valence-proof-cache.json` if present).
    #[arg(long, value_name = "PATH")]
    pub valence_cache: Option<PathBuf>,

    /// Path prefix or glob treated as a pure/core scope (repeatable; `*-core/src/` auto-detected).
    #[arg(long, value_name = "GLOB_OR_PREFIX")]
    pub pure_scope: Vec<String>,
}

/// Handle one request line with a fresh, empty index.
#[cfg(test)]
fn handle_rpc_line(line: &str) -> Option<String> {
    McpServer::new().handle_line(line)
}

#[cfg(test)]
fn serve(reader: &mut impl BufRead, out: &mut impl Write) -> Result<(), String> {
    serve_with_args(McpArgs::default(), reader, out)
}

/// Parse `vein mcp ...` arguments and serve requests from stdin until EOF.
pub fn run_mcp_from_args(args: Vec<OsString>) -> Result<(), String> {
    let parsed = McpArgs::parse_from(args);
    let _ = crate::configure_rayon_pool(None);
    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    serve_with_args(parsed, &mut stdin.lock(), &mut stdout.lock())
}

fn serve_with_args(
    args: McpArgs,
    reader: &mut impl BufRead,
    out: &mut impl Write,
) -> Result<(), String> {
    let mut server = McpServer::with_args(args);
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
                Ok(line) => server.handle_line(line),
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

/// One MCP session: every request shares the session's [`McpServerState`] index.
#[derive(Default)]
pub struct McpServer {
    index: McpServerState,
    valence_cache_path: Option<PathBuf>,
    pure_scopes: Vec<String>,
}

impl McpServer {
    #[cfg(test)]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_args(args: McpArgs) -> Self {
        Self {
            index: McpServerState::default(),
            valence_cache_path: args.valence_cache,
            pure_scopes: args.pure_scope,
        }
    }

    /// Handle one request line; `None` for blank lines and notifications.
    pub fn handle_line(&mut self, line: &str) -> Option<String> {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            return None;
        }
        if trimmed.len() > MAX_LINE_BYTES {
            return Some(oversized_response());
        }
        let response = match serde_json::from_str::<Value>(trimmed) {
            Ok(request) => self.handle_request(&request)?,
            Err(e) => error_response(
                Value::Null,
                &RpcError::new(PARSE_ERROR, format!("parse error: {e}")),
            ),
        };
        Some(encode(&response))
    }

    /// Dispatch one parsed message; `None` for notifications (messages without `id`).
    fn handle_request(&mut self, request: &Value) -> Option<Value> {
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
        let invalid = |message: &str| {
            error_response(error_id.clone(), &RpcError::new(INVALID_REQUEST, message))
        };
        if obj.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
            return Some(invalid("`jsonrpc` must be \"2.0\""));
        }
        let Some(method) = obj.get("method").and_then(Value::as_str) else {
            return Some(invalid("`method` must be a string"));
        };
        if let Some(raw_id) = &id
            && !is_valid_rpc_id(raw_id)
        {
            return Some(invalid("`id` must be a string, number, or null"));
        }
        // Notifications get no response, and no method here touches the filesystem
        // beyond reading.
        let id = id?;
        let params = obj.get("params").unwrap_or(&Value::Null);
        Some(match self.dispatch(method, params) {
            Ok(result) => json!({ "jsonrpc": "2.0", "id": id, "result": result }),
            Err(error) => error_response(id, &error),
        })
    }

    fn dispatch(&mut self, method: &str, params: &Value) -> Result<Value, RpcError> {
        match method {
            "initialize" => Ok(json!({
                "protocolVersion": PROTOCOL_VERSION,
                "capabilities": { "tools": {} },
                "serverInfo": { "name": "vein", "version": env!("CARGO_PKG_VERSION") },
            })),
            "notifications/initialized" | "ping" => Ok(json!({})),
            "tools/list" => Ok(json!({ "tools": tool_definitions() })),
            "tools/call" => self.call_tool(params),
            other => Err(RpcError::new(
                METHOD_NOT_FOUND,
                format!("method not found: {other}"),
            )),
        }
    }

    fn call_tool(&mut self, params: &Value) -> Result<Value, RpcError> {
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
            "vein_find_similar" => self.find_similar(args),
            "vein_scan_summary" => self.scan_summary(args),
            "vein_recommend_crate" => self.recommend_crate(args),
            "vein_index_stats" => self.index_stats(args),
            "vein_find_algo_equiv" => self.find_algo_equiv(args),
            "vein_check_semantic_drift" => self.check_semantic_drift(args),
            "vein_check_rust_nickel_drift" => self.check_rust_nickel_drift(args),
            "vein_preflight" => self.preflight(args),
            other => {
                return Err(RpcError::new(
                    INVALID_PARAMS,
                    format!("unknown tool: {other}"),
                ));
            }
        };
        self.index.enforce_bounds();
        let (text, is_error) = match outcome.and_then(|value| {
            serde_json::to_string_pretty(&value)
                .map_err(|e| format!("failed to encode result: {e}"))
        }) {
            Ok(text) => (text, false),
            Err(message) => {
                eprintln!("vein mcp: {name}: {message}");
                (message, true)
            }
        };
        Ok(json!({ "content": [{ "type": "text", "text": text }], "isError": is_error }))
    }

    fn find_similar(&mut self, args: &Args) -> Result<Value, String> {
        let ambient = std::env::var_os("VEIN_FLEET_INDEX")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from);
        self.find_similar_with_ambient_index(args, ambient)
    }

    fn find_similar_with_ambient_index(
        &mut self,
        args: &Args,
        ambient_fleet_index: Option<PathBuf>,
    ) -> Result<Value, String> {
        let started = Instant::now();
        check_keys(
            args,
            &[
                "snippet",
                "language",
                "repos",
                "fleet_index",
                "valence_cache",
                "lean_elab_json",
                "unit_filter",
                "min_tokens",
                "max_results",
                "include_deps",
                "include_private_deps",
                "offline",
            ],
        )?;
        let snippet = str_arg(args, "snippet")?;
        let unit_filter = optional_unit_filter_arg(args)?;
        let lean_elab_json_paths = optional_lean_elab_json_arg(args)?;
        let fleet_index_source = optional_fleet_index_arg(args, ambient_fleet_index)?;
        let explicit_valence = optional_str_path_arg(args, "valence_cache")?;
        let valence_cache = crate::guard::load_optional_valence_cache(
            explicit_valence
                .as_deref()
                .or(self.valence_cache_path.as_deref()),
        )?
        .map(|(_, cache)| cache);
        let repos = if args.contains_key("repos") {
            repos_arg(args)?
        } else if fleet_index_source.is_some() || !lean_elab_json_paths.is_empty() {
            Vec::new()
        } else {
            return Err(
                "`repos` must be an array of directory paths (or pass `fleet_index` / `lean_elab_json` / set `VEIN_FLEET_INDEX`)"
                    .to_owned(),
            );
        };
        let language = if args.contains_key("language") {
            optional_language_arg(args)?
        } else if repos.is_empty()
            && (!lean_elab_json_paths.is_empty()
                || (fleet_index_source.is_some() && is_elaborated_lean_sexp(snippet)))
        {
            SourceLanguage::Lean
        } else {
            SourceLanguage::Rust
        };
        let languages = BTreeSet::from([language]);
        let default_min_tokens =
            if unit_filter != UnitFilter::All || !lean_elab_json_paths.is_empty() {
                DEFAULT_FILTERED_MIN_TOKENS
            } else {
                DEFAULT_SNIPPET_MIN_TOKENS
            };
        let min_tokens = usize_arg(
            args,
            "min_tokens",
            default_min_tokens,
            MAX_SNIPPET_MIN_TOKENS,
        )?;
        let max_results = usize_arg(args, "max_results", DEFAULT_MAX_RESULTS, MAX_RESULTS_CAP)?;
        let deps_mode = deps_mode_arg(args)?;
        let include_private_deps = bool_arg(args, "include_private_deps")?;
        let offline = bool_arg_default(args, "offline", true)?;
        let dep_public_only = deps_mode != DepsMode::None && !include_private_deps;

        let defaults = AnalysisConfig::default();
        // A unit needs `min_shared_shingles` shingles to be indexed at all, so small
        // `min_tokens` lowers it to what such a unit can have.
        let reachable_shingles = min_tokens.saturating_sub(defaults.shingle_width - 1).max(1);
        let mut config = OctetSeamCheckConfig {
            analysis: AnalysisConfig {
                min_fn_tokens: min_tokens,
                min_file_tokens: usize::MAX,
                min_shared_shingles: defaults.min_shared_shingles.min(reachable_shingles),
                max_matches: if unit_filter != UnitFilter::All {
                    usize::MAX
                } else {
                    max_results
                },
                cross_repo: CrossRepoPolicy::CrossRepoOnly,
                dep_match_scope: DepMatchScope::FirstPartyVsDeps,
                dep_public_only,
                ..defaults
            },
            include_type_shapes: unit_filter == UnitFilter::All,
            ..OctetSeamCheckConfig::default()
        };
        let extractor = Analyzer::new(config.analysis.clone());
        let prepared = prepare_snippet_candidate(snippet, language, unit_filter, &extractor)?;
        let width = config.analysis.shingle_width;

        let mut fleet_results = Vec::new();
        match &fleet_index_source {
            Some(FleetIndexSource::Explicit(index_path)) => {
                let fleet_index = self
                    .index
                    .load_fleet_index(index_path)
                    .map_err(FleetIndexLoadError::into_message)?;
                fleet_results = query_fleet_index_for_candidate(
                    fleet_index,
                    &prepared,
                    &config,
                    unit_filter,
                    valence_cache.as_ref(),
                )?;
            }
            Some(FleetIndexSource::AmbientEnv(index_path)) => {
                match self.index.load_fleet_index(index_path) {
                    Ok(fleet_index) => {
                        fleet_results = query_fleet_index_for_candidate(
                            fleet_index,
                            &prepared,
                            &config,
                            unit_filter,
                            valence_cache.as_ref(),
                        )?;
                    }
                    Err(FleetIndexLoadError::NotFound(msg))
                        if !repos.is_empty() || !lean_elab_json_paths.is_empty() =>
                    {
                        eprintln!(
                            "vein mcp: warning: {msg}; continuing without ambient fleet index"
                        );
                    }
                    Err(err) => return Err(err.into_message()),
                }
            }
            None => {}
        }

        let mut files_scanned = 0;
        let mut corpus: Vec<(String, String, String)> = Vec::new();
        let mut hits = 0usize;
        let mut reparsed = 0usize;
        let mut deps_scanned = 0usize;
        let mut dep_public_only_repos: BTreeSet<String> = BTreeSet::new();
        let mut dep_public_units: BTreeMap<(String, String), BTreeSet<(String, usize)>> =
            BTreeMap::new();

        if !repos.is_empty() && prepared.elab_json.is_none() {
            let candidate_digest = SimilarityDigest::of(
                extractor
                    .extract_source_for_language(language, &prepared.source)
                    .as_ref(),
                width,
            );

            let views = self
                .index
                .refresh_sources_for_languages(&repos, false, &languages)?;
            let fingerprint = format!(
                "{}:w{width}:lang-{}",
                extraction_fingerprint(&config.analysis),
                language.name()
            );
            reparsed = self.index.ensure_derived(
                &views,
                |derived| &mut derived.similar,
                &fingerprint,
                |rel, source| {
                    let lang = SourceLanguage::from_path(rel).unwrap_or(language);
                    SimilarityDigest::of(
                        extractor.extract_source_for_language(lang, source).as_ref(),
                        width,
                    )
                },
            );
            // Only files sharing a shingle or type-shape hash with the snippet can produce a
            // diagnostic, so the rest are left out of the (re-parsing) candidate check.
            for view in &views {
                let repo = self.index.repo(&view.key)?;
                for rel in &view.paths {
                    files_scanned += 1;
                    let Some(file) = repo.files.get(rel) else {
                        continue;
                    };
                    let relevant = match &file.derived.similar {
                        Some((fp, digest)) if *fp == fingerprint => {
                            digest.overlaps(&candidate_digest)
                        }
                        _ => true,
                    };
                    if relevant {
                        corpus.push((view.name.clone(), rel.clone(), file.text.clone()));
                    }
                }
            }
            hits = files_scanned - reparsed.min(files_scanned);

            if deps_mode != DepsMode::None {
                let resolved_deps = resolve_mcp_deps(&views, deps_mode, offline, &languages)?;
                deps_scanned = resolved_deps.len();
                let now = SystemTime::now();
                let clock = self.index.tick();
                let refresh_ctx = DepRefreshCtx {
                    clock,
                    now,
                    include_tests: false,
                    fingerprint: &fingerprint,
                    languages: &languages,
                };
                for dep in &resolved_deps {
                    let role = source_role_for_dep(dep.depth);
                    let enforce_public = dep_public_only && role.is_dependency();
                    let (paths, dep_hits, dep_misses) = self.index.dep_cache.refresh_slot(
                        dep,
                        &refresh_ctx,
                        |derived| &mut derived.similar,
                        |rel, source| {
                            let lang = SourceLanguage::from_path(rel).unwrap_or(language);
                            DepSimilarityEntry::of(
                                extractor.extract_source_for_language(lang, source).as_ref(),
                                width,
                            )
                        },
                    );
                    hits += dep_hits;
                    reparsed += dep_misses;
                    let pkg_key = dep_package_key(dep);
                    let Some(pkg) = self.index.dep_cache.packages.get(&pkg_key) else {
                        continue;
                    };
                    for rel in &paths {
                        files_scanned += 1;
                        let Some(file) = pkg.files.get(rel) else {
                            continue;
                        };
                        let Some((fp, entry)) = &file.derived.similar else {
                            continue;
                        };
                        if fp != &fingerprint {
                            continue;
                        }
                        let relevant = if enforce_public {
                            entry.public_digest.overlaps(&candidate_digest)
                        } else {
                            entry.all_digest.overlaps(&candidate_digest)
                        };
                        if !relevant {
                            continue;
                        }
                        // Lazily read ONLY matching dependency files from disk; never retain
                        // raw dependency source strings in memory. Reject symlinks/escapes.
                        let Some(abs_path) = crate::safe_dep_read_path(&dep.root_dir, rel) else {
                            continue;
                        };
                        let text = match fs::read_to_string(&abs_path) {
                            Ok(text) => text,
                            Err(e) => {
                                eprintln!(
                                    "vein mcp: failed to read matching dep file {}: {e}",
                                    abs_path.display()
                                );
                                continue;
                            }
                        };
                        if enforce_public {
                            let lazy_hash = *blake3::hash(text.as_bytes()).as_bytes();
                            let public_units = if lazy_hash == file.blake3 {
                                entry.public_units.clone()
                            } else {
                                let lang = SourceLanguage::from_path(rel).unwrap_or(language);
                                DepSimilarityEntry::of(
                                    extractor.extract_source_for_language(lang, &text).as_ref(),
                                    width,
                                )
                                .public_units
                            };
                            dep_public_only_repos.insert(dep.repo_id.clone());
                            dep_public_units
                                .insert((dep.repo_id.clone(), rel.clone()), public_units);
                        }
                        corpus.push((dep.repo_id.clone(), rel.clone(), text));
                    }
                }
            }

            self.index.record(hits, reparsed);
        }

        if !dep_public_only_repos.is_empty() {
            // Avoid truncating before filtering out private/restricted dep matches.
            config.analysis.max_matches = usize::MAX;
        }
        let mut diagnostics = if corpus.is_empty() {
            Vec::new()
        } else {
            check_candidate_against_corpus(
                SNIPPET_REPO,
                &prepared.snippet_path,
                &prepared.source,
                &corpus,
                &config,
            )
        };
        if !dep_public_only_repos.is_empty() {
            diagnostics.retain(|diag| {
                if !dep_public_only_repos.contains(&diag.counterpart_repo)
                    || diag.rule_id == RULE_TYPE_SHAPE_CLONE
                {
                    return true;
                }
                dep_public_units
                    .get(&(diag.counterpart_repo.clone(), diag.counterpart_path.clone()))
                    .is_some_and(|allowed| {
                        allowed.contains(&(
                            diag.counterpart_symbol.clone(),
                            diag.counterpart_start_line,
                        ))
                    })
            });
        }
        diagnostics.retain(|diag| unit_filter.matches_diagnostic(diag));

        let corpus_sources: BTreeMap<(&str, &str), &str> = corpus
            .iter()
            .map(|(repo, path, src)| ((repo.as_str(), path.as_str()), src.as_str()))
            .collect();
        let corpus_results: Vec<McpSimilarResult> = diagnostics
            .into_iter()
            .map(|diagnostic| {
                let proof_template = corpus_sources
                    .get(&(
                        diagnostic.counterpart_repo.as_str(),
                        diagnostic.counterpart_path.as_str(),
                    ))
                    .and_then(|src| {
                        extract_source_proof_template(
                            src,
                            &diagnostic.counterpart_path,
                            &diagnostic.counterpart_symbol,
                            diagnostic.counterpart_start_line,
                        )
                    });
                McpSimilarResult::new(diagnostic, proof_template)
            })
            .collect();

        // Fill in `proof_template` for any surface Lean/Verus fleet match whose source file
        // happened to be loaded in `corpus`.
        for item in &mut fleet_results {
            if item.proof_template.is_none()
                && let Some(src) = corpus_sources.get(&(
                    item.diagnostic.counterpart_repo.as_str(),
                    item.diagnostic.counterpart_path.as_str(),
                ))
            {
                let template = extract_source_proof_template(
                    src,
                    &item.diagnostic.counterpart_path,
                    &item.diagnostic.counterpart_symbol,
                    item.diagnostic.counterpart_start_line,
                );
                item.attach_proof_template(template);
            }
        }

        let (lean_elab_files_scanned, elab_results) = if lean_elab_json_paths.is_empty() {
            (0, Vec::new())
        } else {
            query_lean_elab_json_files(
                &lean_elab_json_paths,
                language,
                &prepared,
                &config,
                unit_filter,
            )?
        };
        files_scanned += lean_elab_files_scanned;

        let fleet_count_before_trunc = fleet_results.len();
        let mut results = fleet_results;
        results.extend(corpus_results);
        results.extend(elab_results);
        results.truncate(max_results);
        let fleet_index_matches = fleet_count_before_trunc.min(results.len());
        let encoded_results: Vec<Value> = results
            .iter()
            .map(McpSimilarResult::to_json)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(json!({
            "snippet_wrapped_as": prepared.wrap_label,
            "unit_filter": unit_filter.as_str(),
            "files_scanned": files_scanned,
            "lean_elab_files_scanned": lean_elab_files_scanned,
            "deps_scanned": deps_scanned,
            "fleet_index_matches": fleet_index_matches,
            "result_count": encoded_results.len(),
            "results": encoded_results,
            "corpus_files_checked": corpus.len(),
            "index_cache_hits": hits,
            "index_reparsed_files": reparsed,
            "elapsed_ms": elapsed_ms(started),
        }))
    }

    fn scan_summary(&mut self, args: &Args) -> Result<Value, String> {
        let started = Instant::now();
        check_keys(
            args,
            &[
                "repos",
                "languages",
                "include_same_repo",
                "include_tests",
                "max_clusters",
                "include_deps",
                "include_private_deps",
                "offline",
            ],
        )?;
        let repos = repos_arg(args)?;
        let languages = optional_languages_arg(args)?;
        let include_same_repo = bool_arg(args, "include_same_repo")?;
        let include_tests = bool_arg(args, "include_tests")?;
        let max_clusters = usize_arg(args, "max_clusters", DEFAULT_MAX_CLUSTERS, MAX_CLUSTERS_CAP)?;
        let deps_mode = deps_mode_arg(args)?;
        let include_private_deps = bool_arg(args, "include_private_deps")?;
        let offline = bool_arg_default(args, "offline", true)?;
        let dep_public_only = deps_mode != DepsMode::None && !include_private_deps;

        let config = AnalysisConfig {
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
            dep_match_scope: DepMatchScope::FirstPartyVsDeps,
            dep_public_only,
            ..AnalysisConfig::default()
        };
        let fingerprint = extraction_fingerprint(&config);
        let mut analyzer = Analyzer::new(config);
        let views = self
            .index
            .refresh_sources_for_languages(&repos, include_tests, &languages)?;
        let mut reparsed = self.index.ensure_derived(
            &views,
            |derived| &mut derived.scan,
            &fingerprint,
            |rel, source| extract_source_for_rel(&analyzer, rel, source),
        );
        let mut files = 0;
        for view in &views {
            let repo = self.index.repo(&view.key)?;
            for rel in &view.paths {
                let Some(file) = repo.files.get(rel) else {
                    continue;
                };
                files += 1;
                ingest_cached_scan_slot(
                    &mut analyzer,
                    &view.name,
                    rel,
                    &file.derived.scan,
                    &fingerprint,
                    Some(&file.text),
                );
            }
        }
        let mut hits = files - reparsed.min(files);

        let mut deps_scanned = 0usize;
        if deps_mode != DepsMode::None {
            let resolved_deps = resolve_mcp_deps(&views, deps_mode, offline, &languages)?;
            deps_scanned = resolved_deps.len();
            let now = SystemTime::now();
            let clock = self.index.tick();
            let refresh_ctx = DepRefreshCtx {
                clock,
                now,
                include_tests,
                fingerprint: &fingerprint,
                languages: &languages,
            };
            for dep in &resolved_deps {
                let role = source_role_for_dep(dep.depth);
                analyzer.set_repo_role(&dep.repo_id, role, Some(dep.package_name.clone()));
                let (paths, dep_hits, dep_misses) = self.index.dep_cache.refresh_slot(
                    dep,
                    &refresh_ctx,
                    |derived| &mut derived.scan,
                    |rel, source| extract_source_for_rel(&analyzer, rel, source),
                );
                hits += dep_hits;
                reparsed += dep_misses;
                let pkg_key = dep_package_key(dep);
                let Some(pkg) = self.index.dep_cache.packages.get(&pkg_key) else {
                    continue;
                };
                for rel in &paths {
                    let Some(file) = pkg.files.get(rel) else {
                        continue;
                    };
                    ingest_cached_scan_slot(
                        &mut analyzer,
                        &dep.repo_id,
                        rel,
                        &file.derived.scan,
                        &fingerprint,
                        None,
                    );
                }
            }
        }

        self.index.record(hits, reparsed);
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
            "deps_scanned": deps_scanned,
            "match_count": report.matches.len(),
            "seam_cluster_count": report.clusters.len(),
            "structural_type_cluster_count": report.structural_type_clusters.len(),
            "seam_clusters": seams,
            "structural_type_clusters": types,
            "index_cache_hits": hits,
            "index_reparsed_files": reparsed,
            "elapsed_ms": elapsed_ms(started),
        }))
    }

    fn recommend_crate(&mut self, args: &Args) -> Result<Value, String> {
        check_keys(args, &["repo_root", "left_path", "right_path"])?;
        let root = Path::new(str_arg(args, "repo_root")?);
        let left = normalize_rel_path(str_arg(args, "left_path")?);
        let right = normalize_rel_path(str_arg(args, "right_path")?);
        let repo = resolve_repo_name(root);
        let manifests: BTreeMap<(String, String), String> = self
            .index
            .refresh_manifests(root)?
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

    fn index_stats(&mut self, args: &Args) -> Result<Value, String> {
        check_keys(args, &["clear"])?;
        let clear = bool_arg(args, "clear")?;
        if clear {
            self.index = McpServerState::default();
        }
        let index = &self.index;
        Ok(json!({
            "cached_repos": index.repos.len(),
            "cached_files": index.repos.values().map(|r| r.files.len()).sum::<usize>(),
            "cached_manifests": index.repos.values().map(|r| r.manifests.len()).sum::<usize>(),
            "cached_source_bytes": index.repos.values().map(IndexedRepo::text_bytes).sum::<u64>(),
            "cached_dep_packages": index.dep_cache.package_count(),
            "cached_dep_files": index.dep_cache.file_count(),
            "total_hits": index.total_hits,
            "total_misses": index.total_misses,
            "cleared": clear,
        }))
    }

    fn find_algo_equiv(&mut self, args: &Args) -> Result<Value, String> {
        let started = Instant::now();
        check_keys(
            args,
            &[
                "repos",
                "min_nodes",
                "include_tests",
                "exclude",
                "max_matches",
            ],
        )?;
        let repos = repos_arg(args)?;
        let min_nodes = usize_arg(
            args,
            "min_nodes",
            DEFAULT_ALGO_MIN_NODES,
            MAX_ALGO_MIN_NODES,
        )?;
        let include_tests = bool_arg(args, "include_tests")?;
        let excludes = optional_exclude_arg(args)?;
        let max_matches = usize_arg(
            args,
            "max_matches",
            DEFAULT_ALGO_MAX_MATCHES,
            MAX_ALGO_MATCHES_CAP,
        )?;

        let sources = walk_rust_sources_for_mcp(&repos, include_tests, excludes)?;
        let groups = crate::parallel_index_algo_groups(&sources, min_nodes);
        let matches = find_algorithmic_equivalences_from_groups(groups);
        let non_syntactic_count = matches.iter().filter(|m| !m.syntactic_match).count();
        let lean_proof_synthesized_count =
            matches.iter().filter(|m| m.lean_proof.is_some()).count();
        let encoded: Vec<Value> = matches
            .iter()
            .take(max_matches)
            .map(|m| {
                json!({
                    "left_repo": m.left_repo,
                    "left_path": m.left_path,
                    "left_line": m.left_line,
                    "left_symbol": m.left_symbol,
                    "right_repo": m.right_repo,
                    "right_path": m.right_path,
                    "right_line": m.right_line,
                    "right_symbol": m.right_symbol,
                    "syntactic_match": m.syntactic_match,
                    "has_lean_proof": m.lean_proof.is_some(),
                    "canonical_ir": m.canonical_ir,
                })
            })
            .collect();

        Ok(json!({
            "files_scanned": sources.len(),
            "match_count": matches.len(),
            "non_syntactic_count": non_syntactic_count,
            "lean_proof_synthesized_count": lean_proof_synthesized_count,
            "matches": encoded,
            "elapsed_ms": elapsed_ms(started),
        }))
    }

    fn check_semantic_drift(&mut self, args: &Args) -> Result<Value, String> {
        let started = Instant::now();
        check_keys(
            args,
            &[
                "repos",
                "min_nodes",
                "min_similarity",
                "verify_lean",
                "exclude",
                "max_findings",
            ],
        )?;
        let repos = repos_arg(args)?;
        let min_nodes = usize_arg(
            args,
            "min_nodes",
            DEFAULT_ALGO_MIN_NODES,
            MAX_ALGO_MIN_NODES,
        )?;
        let min_similarity = f64_unit_arg(args, "min_similarity", DEFAULT_DRIFT_MIN_SIMILARITY)?;
        let verify_lean = bool_arg_default(args, "verify_lean", true)?;
        let excludes = optional_exclude_arg(args)?;
        let max_findings = usize_arg(
            args,
            "max_findings",
            DEFAULT_DRIFT_MAX_FINDINGS,
            MAX_DRIFT_FINDINGS_CAP,
        )?;

        let sources = walk_rust_sources_for_mcp(&repos, false, excludes)?;
        let cfg = SemanticDriftConfig {
            min_nodes,
            min_similarity,
        };
        let groups = crate::parallel_index_algo_groups(&sources, cfg.min_nodes);
        let candidates = find_semantic_drift_candidates_from_groups(&groups, &cfg);

        if verify_lean && let Some(lean_bin) = find_lean_binary() {
            let findings = if candidates.is_empty() {
                Vec::new()
            } else {
                probe_drift_candidates_for_mcp(&lean_bin, &candidates)
            };
            let strictly_weaker_count = findings
                .iter()
                .filter(|f| f.relation == DriftRelation::StrictlyWeaker)
                .count();
            let high_confidence_weaker_count = findings
                .iter()
                .filter(|f| f.high_confidence && f.relation == DriftRelation::StrictlyWeaker)
                .count();
            let shown = &findings[..findings.len().min(max_findings)];
            return Ok(json!({
                "files_scanned": sources.len(),
                "candidate_count": candidates.len(),
                "lean_verified": true,
                "finding_count": findings.len(),
                "strictly_weaker_count": strictly_weaker_count,
                "high_confidence_weaker_count": high_confidence_weaker_count,
                "findings": shown,
                "elapsed_ms": elapsed_ms(started),
            }));
        }

        let candidate_summaries: Vec<Value> = candidates
            .iter()
            .take(max_findings)
            .map(|c| {
                json!({
                    "canonical_algo_hash": c.canonical_algo_hash,
                    "drift_algo_hash": c.drift_algo_hash,
                    "signature_key": c.signature_key,
                    "shared_names": c.shared_names,
                    "token_similarity": c.token_similarity,
                    "canonical_ir": c.canonical_ir,
                    "drift_ir": c.drift_ir,
                    "canonical_sites": c.canonical_sites,
                    "drift_sites": c.drift_sites,
                    "has_implication_probes": c.left_implies_right_lean.is_some()
                        && c.right_implies_left_lean.is_some(),
                    "has_pointwise_cex_probe": c.pointwise_cex_lean.is_some(),
                })
            })
            .collect();
        Ok(json!({
            "files_scanned": sources.len(),
            "candidate_count": candidates.len(),
            "lean_verified": false,
            "finding_count": candidates.len(),
            "strictly_weaker_count": 0,
            "high_confidence_weaker_count": 0,
            "findings": candidate_summaries,
            "elapsed_ms": elapsed_ms(started),
        }))
    }

    fn check_rust_nickel_drift(&mut self, args: &Args) -> Result<Value, String> {
        let started = Instant::now();
        check_keys(args, &["repos", "min_nodes", "max_findings", "verify_lean"])?;
        let repos = repos_arg(args)?;
        let min_nodes = usize_arg(
            args,
            "min_nodes",
            DEFAULT_ALGO_MIN_NODES,
            MAX_ALGO_MIN_NODES,
        )?;
        let max_findings = usize_arg(
            args,
            "max_findings",
            DEFAULT_DRIFT_MAX_FINDINGS,
            MAX_DRIFT_FINDINGS_CAP,
        )?;
        let verify_lean = bool_arg_default(args, "verify_lean", false)?;

        let languages = BTreeSet::from([SourceLanguage::Rust, SourceLanguage::Nickel]);
        let views = self
            .index
            .refresh_sources_for_languages(&repos, false, &languages)?;
        let mut rust_sources = Vec::new();
        let mut nickel_sources = Vec::new();
        for view in &views {
            let repo = self.index.repo(&view.key)?;
            for rel in &view.paths {
                let Some(file) = repo.files.get(rel) else {
                    continue;
                };
                match SourceLanguage::from_path(rel) {
                    Some(SourceLanguage::Rust) => {
                        rust_sources.push((view.name.clone(), rel.clone(), file.text.clone()));
                    }
                    Some(SourceLanguage::Nickel) => {
                        nickel_sources.push((view.name.clone(), rel.clone(), file.text.clone()));
                    }
                    _ => {}
                }
            }
        }

        let candidates = if nickel_sources.is_empty() {
            Vec::new()
        } else {
            let rust_groups = crate::parallel_index_algo_groups(&rust_sources, min_nodes);
            find_rust_nickel_candidates_from_groups(rust_groups, &nickel_sources)
        };

        if verify_lean && let Some(lean_bin) = find_lean_binary() {
            let findings = if candidates.is_empty() {
                Vec::new()
            } else {
                probe_rust_nickel_candidates_for_mcp(&lean_bin, &candidates)
            };
            let proven_equivalent_count = findings
                .iter()
                .filter(|f| f.relation == DriftRelation::ProvenEquivalent)
                .count();
            let drifted_count = findings.len().saturating_sub(proven_equivalent_count);
            let high_confidence_weaker_count = findings
                .iter()
                .filter(|f| f.high_confidence && f.relation == DriftRelation::StrictlyWeaker)
                .count();
            let planned_fixes = plan_rust_nickel_tightening(&findings, &nickel_sources);
            let shown = &findings[..findings.len().min(max_findings)];
            return Ok(json!({
                "mode": "rust-nickel-drift",
                "rust_files_scanned": rust_sources.len(),
                "nickel_files_scanned": nickel_sources.len(),
                "candidate_count": candidates.len(),
                "verified_lean": true,
                "finding_count": findings.len(),
                "proven_equivalent_count": proven_equivalent_count,
                "drifted_count": drifted_count,
                "high_confidence_weaker_count": high_confidence_weaker_count,
                "planned_fixes": planned_fixes,
                "findings": shown,
                "elapsed_ms": elapsed_ms(started),
            }));
        }

        let candidate_summaries: Vec<Value> = candidates
            .iter()
            .take(max_findings)
            .map(|c| {
                json!({
                    "rust_site": c.rust_site,
                    "nickel_site": c.nickel_site,
                    "signature_key": c.signature_key,
                    "shared_stems": c.shared_stems,
                    "rust_ir": c.rust_ir,
                    "nickel_ir": c.nickel_ir,
                    "has_pointwise_cex_probe": c.pointwise_cex_lean.is_some(),
                })
            })
            .collect();
        Ok(json!({
            "mode": "rust-nickel-drift",
            "rust_files_scanned": rust_sources.len(),
            "nickel_files_scanned": nickel_sources.len(),
            "candidate_count": candidates.len(),
            "verified_lean": false,
            "finding_count": 0,
            "proven_equivalent_count": 0,
            "drifted_count": 0,
            "high_confidence_weaker_count": 0,
            "planned_fixes": [],
            "findings": [],
            "candidates": candidate_summaries,
            "elapsed_ms": elapsed_ms(started),
        }))
    }

    fn preflight(&self, args: &Args) -> Result<Value, String> {
        const ALLOWED: &[&str] = &[
            "query",
            "fleet_index_path",
            "valence_cache_path",
            "kamacite_receipt_path",
            "mneme_playbook_path",
            "limit",
        ];
        check_keys(args, ALLOWED)?;

        let started = Instant::now();
        let query = args
            .get("query")
            .and_then(Value::as_str)
            .ok_or_else(|| "`query` must be a string".to_owned())?;
        let limit = match args.get("limit") {
            None => 10usize,
            Some(v) => {
                let raw = v
                    .as_u64()
                    .ok_or_else(|| "`limit` must be an integer between 1 and 100".to_owned())?;
                if raw == 0 || raw > 100 {
                    return Err("`limit` must be between 1 and 100".to_owned());
                }
                usize::try_from(raw).unwrap_or(100)
            }
        };

        let fleet_path = resolve_optional_preflight_path(
            args.get("fleet_index_path"),
            "fleet_index_path",
            "VEIN_FLEET_INDEX",
        )?;
        let explicit_valence = optional_str_path_arg(args, "valence_cache_path")?;
        let loaded_valence = crate::guard::load_optional_valence_cache(
            explicit_valence
                .as_deref()
                .or(self.valence_cache_path.as_deref()),
        )?;
        let (valence_path, valence_cache) = match loaded_valence {
            Some((p, c)) => (Some(p), Some(c)),
            None => (None, None),
        };
        let kamacite_path = resolve_optional_preflight_path(
            args.get("kamacite_receipt_path"),
            "kamacite_receipt_path",
            "KAMACITE_DOMAIN_TYPES_RECEIPT",
        )?;
        let playbook_path = resolve_optional_preflight_path(
            args.get("mneme_playbook_path"),
            "mneme_playbook_path",
            "MNEME_PLAYBOOK_PATH",
        )?;

        let tokens = tokenize_preflight_query(query);

        let fleet_primitives = match &fleet_path {
            Some(path) => {
                query_preflight_fleet_primitives(path, &tokens, limit, valence_cache.as_ref())?
            }
            None => Vec::new(),
        };
        let kamacite_newtypes = match &kamacite_path {
            Some(path) => query_preflight_kamacite_newtypes(path, &tokens, limit)?,
            None => Vec::new(),
        };
        let mneme_pitfalls = match &playbook_path {
            Some(path) => query_preflight_mneme_pitfalls(path, &tokens, limit)?,
            None => Vec::new(),
        };

        Ok(json!({
            "mode": "preflight",
            "query": query,
            "limit": limit,
            "fleet_primitives": fleet_primitives,
            "kamacite_newtypes": kamacite_newtypes,
            "mneme_pitfalls": mneme_pitfalls,
            "sources": {
                "fleet_index_path": fleet_path.as_ref().map(|p| p.display().to_string()),
                "valence_cache_path": valence_path.as_ref().map(|p| p.display().to_string()),
                "pure_scopes": self.pure_scopes,
                "kamacite_receipt_path": kamacite_path.as_ref().map(|p| p.display().to_string()),
                "mneme_playbook_path": playbook_path.as_ref().map(|p| p.display().to_string()),
            },
            "elapsed_ms": elapsed_ms(started),
        }))
    }
}

fn resolve_optional_preflight_path(
    arg: Option<&Value>,
    arg_name: &str,
    env_var: &str,
) -> Result<Option<PathBuf>, String> {
    if let Some(val) = arg {
        if val.is_null() {
            return Ok(None);
        }
        let s = val
            .as_str()
            .ok_or_else(|| format!("`{arg_name}` must be a string path"))?;
        if s.trim().is_empty() {
            return Ok(None);
        }
        return Ok(Some(PathBuf::from(s)));
    }
    if let Some(env_val) = std::env::var_os(env_var)
        && !env_val.is_empty()
    {
        let p = PathBuf::from(env_val);
        if p.is_file() {
            return Ok(Some(p));
        }
    }
    Ok(None)
}

fn tokenize_preflight_query(query: &str) -> BTreeSet<String> {
    let mut raw_tokens = BTreeSet::new();
    let mut current = String::new();
    let mut prev_lower = false;

    for ch in query.chars() {
        if ch.is_ascii_alphanumeric() {
            if ch.is_ascii_uppercase() && prev_lower && !current.is_empty() {
                raw_tokens.insert(current.to_ascii_lowercase());
                current.clear();
            }
            current.push(ch);
            prev_lower = ch.is_ascii_lowercase();
        } else {
            if !current.is_empty() {
                raw_tokens.insert(current.to_ascii_lowercase());
                current.clear();
            }
            prev_lower = false;
        }
    }
    if !current.is_empty() {
        raw_tokens.insert(current.to_ascii_lowercase());
    }

    let long_tokens: BTreeSet<String> = raw_tokens
        .iter()
        .filter(|t| t.len() >= 2)
        .cloned()
        .collect();
    if long_tokens.is_empty() {
        raw_tokens
    } else {
        long_tokens
    }
}

fn score_preflight_fields(tokens: &BTreeSet<String>, fields: &[&str]) -> usize {
    if tokens.is_empty() {
        return 1;
    }
    let lowered: Vec<String> = fields.iter().map(|f| f.to_ascii_lowercase()).collect();
    let mut score = 0usize;
    for tok in tokens {
        let mut matched = false;
        for field in &lowered {
            if field.contains(tok.as_str()) {
                score += 1;
                if field.split(|c: char| !c.is_ascii_alphanumeric()).any(|w| w == tok) {
                    score += 1;
                }
                matched = true;
                break;
            }
        }
        if matched {
            score += 1;
        }
    }
    score
}

fn optional_str_path_arg(args: &Args, key: &str) -> Result<Option<PathBuf>, String> {
    let Some(val) = args.get(key) else {
        return Ok(None);
    };
    if val.is_null() {
        return Ok(None);
    }
    let s = val
        .as_str()
        .ok_or_else(|| format!("`{key}` must be a string path"))?;
    if s.trim().is_empty() {
        return Ok(None);
    }
    Ok(Some(PathBuf::from(s)))
}

fn query_preflight_fleet_primitives(
    path: &Path,
    tokens: &BTreeSet<String>,
    limit: usize,
    valence_cache: Option<&ValenceProofCache>,
) -> Result<Vec<Value>, String> {
    let bytes =
        fs::read(path).map_err(|e| format!("failed to read fleet index {}: {e}", path.display()))?;
    let index = FleetLeafIndex::from_json_bytes(&bytes)
        .map_err(|e| format!("invalid fleet index {}: {e}", path.display()))?;

    let mut scored: Vec<(usize, String, Value)> = Vec::new();
    for entry in &index.entries {
        let ir = entry.canonical_ir.as_deref().unwrap_or("");
        let sig_key = entry.signature_key.as_deref().unwrap_or("");
        let score = score_preflight_fields(
            tokens,
            &[
                &entry.qualified_path,
                &entry.fn_name,
                &entry.crate_name,
                &entry.package_name,
                &entry.signature,
                &entry.source_path,
                ir,
                sig_key,
            ],
        );
        if score == 0 {
            continue;
        }
        let canonical_import = match entry.unit_kind {
            vein_core::UnitKind::Method => entry
                .qualified_path
                .rsplit_once("::")
                .map(|(owner, _)| format!("use {owner}"))
                .unwrap_or_else(|| format!("use {}", entry.qualified_path)),
            _ => format!("use {}", entry.qualified_path),
        };
        let mut obj = Map::new();
        obj.insert("canonical_import".to_owned(), json!(canonical_import));
        obj.insert("crate_name".to_owned(), json!(entry.crate_name));
        obj.insert("package_name".to_owned(), json!(entry.package_name));
        obj.insert("qualified_path".to_owned(), json!(entry.qualified_path));
        obj.insert("fn_name".to_owned(), json!(entry.fn_name));
        obj.insert("signature".to_owned(), json!(entry.signature));
        obj.insert("ast_hash".to_owned(), json!(entry.ast_hash));
        if let Some(h) = &entry.algo_hash {
            obj.insert("algo_hash".to_owned(), json!(h));
        }
        if let Some(sk) = &entry.signature_key {
            obj.insert("signature_key".to_owned(), json!(sk));
        }
        obj.insert("effect_mask".to_owned(), json!(entry.effect_mask));
        obj.insert(
            "effect_names".to_owned(),
            json!(effect_names(entry.effect_mask)),
        );
        if let Some(w) = &entry.effect_witness {
            obj.insert("effect_witness".to_owned(), json!(w));
        }
        if let Some(badges) = valence_cache.and_then(|c| c.lookup_for_fleet_entry(entry)) {
            obj.insert("valence_provenance".to_owned(), json!(badges));
        }
        obj.insert("source_path".to_owned(), json!(entry.source_path));
        obj.insert("start_line".to_owned(), json!(entry.start_line));
        obj.insert("score".to_owned(), json!(score));
        scored.push((score, entry.qualified_path.clone(), Value::Object(obj)));
    }

    scored.sort_by(|a, b| (std::cmp::Reverse(a.0), a.1.as_str()).cmp(&(std::cmp::Reverse(b.0), b.1.as_str())));
    Ok(scored.into_iter().take(limit).map(|(_, _, v)| v).collect())
}

fn first_str_field<'a>(obj: &'a Map<String, Value>, keys: &[&str]) -> Option<&'a str> {
    keys.iter()
        .find_map(|k| obj.get(*k).and_then(Value::as_str))
        .filter(|s| !s.is_empty())
}

fn query_preflight_kamacite_newtypes(
    path: &Path,
    tokens: &BTreeSet<String>,
    limit: usize,
) -> Result<Vec<Value>, String> {
    let text = fs::read_to_string(path)
        .map_err(|e| format!("failed to read Kamacite receipt {}: {e}", path.display()))?;
    let val: Value = serde_json::from_str(&text)
        .map_err(|e| format!("invalid Kamacite receipt JSON {}: {e}", path.display()))?;

    let root_obj = val.as_object();
    if let Some(passed) = root_obj.and_then(|o| o.get("passed")).and_then(Value::as_bool)
        && !passed
    {
        return Err(format!(
            "Kamacite receipt {} reports passed=false",
            path.display()
        ));
    }
    let receipt_val = root_obj
        .and_then(|o| o.get("receipt"))
        .filter(|r| r.is_object())
        .unwrap_or(&val);

    if let Some(schema) = receipt_val
        .as_object()
        .and_then(|o| first_str_field(o, &["schema_version", "schema"]))
        && schema != "kamacite.domain-types-codegen.v1"
    {
        return Err(format!(
            "unsupported Kamacite receipt schema `{schema}` (expected `kamacite.domain-types-codegen.v1`)"
        ));
    }

    let items: &[Value] = if let Some(arr) = receipt_val.as_array() {
        arr.as_slice()
    } else if let Some(obj) = receipt_val.as_object() {
        ["contracts", "newtypes", "types", "domain_types", "generated_types"]
            .iter()
            .find_map(|k| obj.get(*k).and_then(Value::as_array))
            .map(Vec::as_slice)
            .unwrap_or(&[])
    } else {
        &[]
    };

    let root_crate = receipt_val
        .as_object()
        .and_then(|o| first_str_field(o, &["crate_name", "crate", "target_crate"]));
    let root_path = receipt_val
        .as_object()
        .and_then(|o| first_str_field(o, &["output_path", "generated_path", "file"]));

    let mut scored: Vec<(usize, String, Value)> = Vec::new();
    for item in items {
        let Some(obj) = item.as_object() else {
            continue;
        };
        let name = first_str_field(obj, &["name", "type_name", "rust_type"]).unwrap_or("");
        if name.is_empty() {
            continue;
        }
        let crate_name = first_str_field(obj, &["crate_name", "crate", "module"]).or(root_crate);
        let qualified_path = first_str_field(obj, &["qualified_path", "rust_path"])
            .map(str::to_owned)
            .unwrap_or_else(|| match crate_name {
                Some(c) => format!("{c}::{name}"),
                None => name.to_owned(),
            });
        let inner_type = first_str_field(obj, &["inner_type", "underlying_type", "repr"]);
        let validator = first_str_field(
            obj,
            &["validator", "pattern", "contract", "predicate", "invariant"],
        );
        let source_path =
            first_str_field(obj, &["source_path", "generated_path", "file"]).or(root_path);

        let score = score_preflight_fields(
            tokens,
            &[
                name,
                &qualified_path,
                crate_name.unwrap_or(""),
                inner_type.unwrap_or(""),
                validator.unwrap_or(""),
                source_path.unwrap_or(""),
            ],
        );
        if score == 0 {
            continue;
        }

        let mut out = Map::new();
        out.insert("name".to_owned(), json!(name));
        out.insert("qualified_path".to_owned(), json!(qualified_path));
        out.insert(
            "canonical_import".to_owned(),
            json!(format!("use {qualified_path}")),
        );
        if let Some(c) = crate_name {
            out.insert("crate_name".to_owned(), json!(c));
        }
        if let Some(inner) = inner_type {
            out.insert("inner_type".to_owned(), json!(inner));
        }
        if let Some(v) = validator {
            out.insert("validator".to_owned(), json!(v));
        }
        if let Some(sp) = source_path {
            out.insert("source_path".to_owned(), json!(sp));
        }
        out.insert("score".to_owned(), json!(score));
        scored.push((score, qualified_path, Value::Object(out)));
    }

    scored.sort_by(|a, b| (std::cmp::Reverse(a.0), a.1.as_str()).cmp(&(std::cmp::Reverse(b.0), b.1.as_str())));
    Ok(scored.into_iter().take(limit).map(|(_, _, v)| v).collect())
}

fn query_preflight_mneme_pitfalls(
    path: &Path,
    tokens: &BTreeSet<String>,
    limit: usize,
) -> Result<Vec<Value>, String> {
    let text = fs::read_to_string(path)
        .map_err(|e| format!("failed to read Mneme playbook {}: {e}", path.display()))?;
    let val: Value = serde_json::from_str(&text)
        .map_err(|e| format!("invalid Mneme playbook JSON {}: {e}", path.display()))?;

    let entries: Vec<&Value> = if let Some(arr) = val.as_array() {
        arr.iter().collect()
    } else if let Some(obj) = val.as_object() {
        if let Some(arr) = ["entries", "playbooks", "items", "pitfalls"]
            .iter()
            .find_map(|k| obj.get(*k).and_then(Value::as_array))
        {
            arr.iter().collect()
        } else {
            vec![&val]
        }
    } else {
        Vec::new()
    };

    let mut scored: Vec<(usize, String, Value)> = Vec::new();
    for entry in entries {
        let Some(obj) = entry.as_object() else {
            continue;
        };
        if let Some(schema) = first_str_field(obj, &["schema_version", "schema"])
            && schema != "kiln.mneme-playbook-entry.v1"
        {
            return Err(format!(
                "unsupported Mneme playbook schema `{schema}` (expected `kiln.mneme-playbook-entry.v1`)"
            ));
        }
        let id = first_str_field(obj, &["id", "entry_id", "slug"]).unwrap_or("");
        let title = first_str_field(obj, &["title", "name", "summary"]).unwrap_or("");
        let pitfall = first_str_field(
            obj,
            &["pitfall", "anti_pattern", "failure_mode", "description", "body"],
        )
        .unwrap_or("");
        let guidance = first_str_field(
            obj,
            &["guidance", "remediation", "fix", "recommendation", "rule"],
        )
        .unwrap_or("");
        let scope = first_str_field(obj, &["scope", "domain"]);
        let tags: Vec<&str> = obj
            .get("tags")
            .and_then(Value::as_array)
            .map(|arr| arr.iter().filter_map(Value::as_str).collect())
            .unwrap_or_default();
        let tags_joined = tags.join(" ");

        if id.is_empty() && title.is_empty() && pitfall.is_empty() {
            continue;
        }

        let score = score_preflight_fields(
            tokens,
            &[
                id,
                title,
                pitfall,
                guidance,
                scope.unwrap_or(""),
                &tags_joined,
            ],
        );
        if score == 0 {
            continue;
        }

        let sort_key = if !id.is_empty() {
            id.to_owned()
        } else {
            title.to_owned()
        };
        let mut out = Map::new();
        if !id.is_empty() {
            out.insert("id".to_owned(), json!(id));
        }
        if !title.is_empty() {
            out.insert("title".to_owned(), json!(title));
        }
        if !pitfall.is_empty() {
            out.insert("pitfall".to_owned(), json!(pitfall));
        }
        if !guidance.is_empty() {
            out.insert("guidance".to_owned(), json!(guidance));
        }
        if let Some(sc) = scope {
            out.insert("scope".to_owned(), json!(sc));
        }
        if !tags.is_empty() {
            out.insert("tags".to_owned(), json!(tags));
        }
        out.insert("score".to_owned(), json!(score));
        scored.push((score, sort_key, Value::Object(out)));
    }

    scored.sort_by(|a, b| (std::cmp::Reverse(a.0), a.1.as_str()).cmp(&(std::cmp::Reverse(b.0), b.1.as_str())));
    Ok(scored.into_iter().take(limit).map(|(_, _, v)| v).collect())
}

fn walk_rust_sources_for_mcp(
    repos: &[PathBuf],
    include_tests: bool,
    excludes: Vec<String>,
) -> Result<Vec<(String, String, String)>, String> {
    let rust_only = BTreeSet::from([SourceLanguage::Rust]);
    let walk_opts = WalkOptions {
        include_tests,
        excludes,
    };
    let mut seen_keys = BTreeSet::new();
    let mut sources = Vec::new();
    for (repo_name, repo_dir) in crate::resolve_repo_names(repos)? {
        let key = canonical_or_self(repo_dir);
        if !seen_keys.insert(key) {
            continue;
        }
        for (file, _) in walk_source_files(repo_dir, &walk_opts, &rust_only)? {
            sources.push((repo_name.clone(), file.rel_path, file.source));
        }
    }
    Ok(sources)
}

fn find_lean_binary() -> Option<PathBuf> {
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join("lean");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        let elan_lean = PathBuf::from(home).join(".elan/bin/lean");
        if elan_lean.is_file() {
            return Some(elan_lean);
        }
    }
    None
}

fn run_lean_probe_stdin(lean_bin: &Path, lean_src: &str) -> (bool, String) {
    if let Err(err) = check_lean_proof_soundness_tokens(lean_src) {
        return (false, err);
    }
    let mut child = match Command::new(lean_bin)
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(child) => child,
        Err(e) => return (false, format!("failed to spawn lean: {e}")),
    };
    if let Some(mut stdin) = child.stdin.take()
        && let Err(e) = stdin.write_all(lean_src.as_bytes())
    {
        let _ = child.kill();
        let _ = child.wait();
        return (false, format!("failed to write lean stdin: {e}"));
    }
    match child.wait_with_output() {
        Ok(out) => {
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            (out.status.success(), format!("{stdout}\n{stderr}"))
        }
        Err(e) => (false, format!("failed to wait on lean: {e}")),
    }
}

fn probe_drift_candidates_for_mcp(
    lean_bin: &Path,
    candidates: &[DriftCandidate],
) -> Vec<SemanticDriftFinding> {
    let mut findings: Vec<SemanticDriftFinding> = candidates
        .par_iter()
        .filter_map(|cand| {
            let (equiv_ok, _) = run_lean_probe_stdin(lean_bin, &cand.equiv_probe_lean);
            if equiv_ok {
                return None;
            }
            let left_imp_right = cand
                .left_implies_right_lean
                .as_deref()
                .is_some_and(|src| run_lean_probe_stdin(lean_bin, src).0);
            let right_imp_left = cand
                .right_implies_left_lean
                .as_deref()
                .is_some_and(|src| run_lean_probe_stdin(lean_bin, src).0);
            let relation = classify_drift_probes(false, left_imp_right, right_imp_left);

            let counterexample = cand.pointwise_cex_lean.as_deref().and_then(|src| {
                let (ok, out) = run_lean_probe_stdin(lean_bin, src);
                if ok {
                    None
                } else {
                    parse_bv_decide_counterexample(&out)
                }
            });
            let full_input_witness = synthesize_full_input_witness(
                &cand.canonical_ir,
                &cand.drift_ir,
                counterexample.as_deref(),
            );
            let high_confidence = is_high_confidence_drift(
                relation,
                &cand.canonical_ir,
                &cand.drift_ir,
                &cand.shared_names,
                cand.canonical_sites.len(),
                counterexample.as_deref(),
            );

            Some(SemanticDriftFinding {
                canonical_algo_hash: cand.canonical_algo_hash.clone(),
                drift_algo_hash: cand.drift_algo_hash.clone(),
                relation,
                signature_key: cand.signature_key.clone(),
                shared_names: cand.shared_names.clone(),
                token_similarity: cand.token_similarity,
                canonical_ir: cand.canonical_ir.clone(),
                drift_ir: cand.drift_ir.clone(),
                canonical_sites: cand.canonical_sites.clone(),
                drift_sites: cand.drift_sites.clone(),
                counterexample,
                full_input_witness,
                high_confidence,
            })
        })
        .collect();

    findings.sort_by(|a, b| {
        let rank = |r: DriftRelation| match r {
            DriftRelation::StrictlyWeaker => 0u8,
            DriftRelation::Incomparable => 1u8,
            DriftRelation::StrictlyStronger => 2u8,
            DriftRelation::ProvenEquivalent => 3u8,
        };
        (
            !a.high_confidence,
            rank(a.relation),
            a.shared_names.is_empty(),
            std::cmp::Reverse(a.canonical_sites.len()),
            std::cmp::Reverse(a.drift_sites.len()),
            a.canonical_sites.first(),
            a.drift_sites.first(),
        )
            .cmp(&(
                !b.high_confidence,
                rank(b.relation),
                b.shared_names.is_empty(),
                std::cmp::Reverse(b.canonical_sites.len()),
                std::cmp::Reverse(b.drift_sites.len()),
                b.canonical_sites.first(),
                b.drift_sites.first(),
            ))
    });
    findings
}

fn probe_rust_nickel_candidates_for_mcp(
    lean_bin: &Path,
    candidates: &[RustNickelDriftCandidate],
) -> Vec<RustNickelDriftFinding> {
    let mut findings: Vec<RustNickelDriftFinding> = candidates
        .par_iter()
        .map(|cand| {
            let (equiv_ok, _) = run_lean_probe_stdin(lean_bin, &cand.equiv_probe_lean);
            if equiv_ok {
                return build_rust_nickel_finding(cand, true, true, true, None);
            }
            let rust_imp = run_lean_probe_stdin(lean_bin, &cand.rust_implies_nickel_lean).0;
            let nickel_imp = run_lean_probe_stdin(lean_bin, &cand.nickel_implies_rust_lean).0;
            let cex_out = cand.pointwise_cex_lean.as_deref().and_then(|src| {
                let (ok, out) = run_lean_probe_stdin(lean_bin, src);
                if ok { None } else { Some(out) }
            });
            build_rust_nickel_finding(cand, false, rust_imp, nickel_imp, cex_out.as_deref())
        })
        .collect();

    findings.sort_by(|a, b| {
        let rank = |r: DriftRelation| match r {
            DriftRelation::StrictlyWeaker => 0u8,
            DriftRelation::Incomparable => 1u8,
            DriftRelation::StrictlyStronger => 2u8,
            DriftRelation::ProvenEquivalent => 3u8,
        };
        (rank(a.relation), &a.rust_site, &a.nickel_site).cmp(&(
            rank(b.relation),
            &b.rust_site,
            &b.nickel_site,
        ))
    });
    findings
}

fn extract_source_for_rel(analyzer: &Analyzer, rel: &str, source: &str) -> Option<FileExtraction> {
    let lang = SourceLanguage::from_path(rel).unwrap_or(SourceLanguage::Rust);
    analyzer.extract_source_for_language(lang, source)
}

fn ingest_cached_scan_slot(
    analyzer: &mut Analyzer,
    repo_name: &str,
    rel: &str,
    slot: &Option<(String, Option<FileExtraction>)>,
    fingerprint: &str,
    fallback_text: Option<&str>,
) {
    let lang = SourceLanguage::from_path(rel).unwrap_or(SourceLanguage::Rust);
    match slot {
        Some((fp, Some(extraction))) if fp == fingerprint => {
            if lang != SourceLanguage::Rust && lang.is_test_path(rel) {
                let mut marked = extraction.clone();
                vein_core::lang::mark_all_test(&mut marked);
                analyzer.ingest_extraction(repo_name, rel, &marked);
            } else {
                analyzer.ingest_extraction(repo_name, rel, extraction);
            }
        }
        Some((fp, None)) if fp == fingerprint => analyzer.record_parse_error(),
        _ => {
            if let Some(text) = fallback_text {
                analyzer.ingest_source_for_language(lang, repo_name, rel, text);
            }
        }
    }
}

fn source_role_for_dep(depth: DepDepth) -> SourceRole {
    match depth {
        DepDepth::OwnedFirstParty => SourceRole::FirstParty,
        DepDepth::Direct => SourceRole::DirectDependency,
        DepDepth::Transitive => SourceRole::TransitiveDependency,
    }
}

fn dep_package_key(dep: &ResolvedDep) -> DepPackageKey {
    (dep.root_dir.clone(), dep.cache_key.clone())
}

/// Strictly read-only dependency resolution for MCP: always passes `require_locked: true`
/// so `Cargo.lock` is never created or modified, and logs non-fatal warnings to stderr.
fn resolve_mcp_deps(
    views: &[RepoView],
    mode: DepsMode,
    offline: bool,
    languages: &BTreeSet<SourceLanguage>,
) -> Result<Vec<ResolvedDep>, String> {
    let repo_pairs: Vec<(String, PathBuf)> = views
        .iter()
        .map(|v| (v.name.clone(), v.key.clone()))
        .collect();
    let opts = DepResolveOptions {
        mode,
        offline,
        require_locked: true,
        owned_orgs: Vec::new(),
        languages: languages.clone(),
    };
    let dep_set = resolve_dependencies(&repo_pairs, &opts)?;
    for warning in &dep_set.warnings {
        eprintln!("vein mcp: dep warning: {warning}");
    }
    Ok(dep_set.deps)
}

fn elapsed_ms(started: Instant) -> f64 {
    (started.elapsed().as_secs_f64() * 1_000_000.0).round() / 1000.0
}

/// Fingerprint of the settings a [`FileExtraction`] depends on besides the source.
fn extraction_fingerprint(config: &AnalysisConfig) -> String {
    let min_block_tokens = crate::block_token_threshold(config.block_detection);
    CacheKey::with_blocks(
        config.min_fn_tokens,
        config.min_file_tokens,
        min_block_tokens,
    )
    .fingerprint()
}

/// Session-wide incremental index of repository files, keyed by canonical repo path.
#[derive(Default)]
struct McpServerState {
    repos: BTreeMap<PathBuf, IndexedRepo>,
    /// Separate bounded LRU cache for dependency packages storing only lightweight
    /// digests/extractions (never raw source strings) so dependencies never evict or
    /// thrash first-party repositories in `repos`.
    dep_cache: DepIndexCache,
    /// Warm in-memory cache for the pre-built [`FleetLeafIndex`] JSON file.
    fleet_index: Option<CachedFleetIndex>,
    /// Incremented per refresh; orders repositories for least-recently-used eviction.
    clock: u64,
    /// Files reused without extraction, summed over `vein_find_similar` and
    /// `vein_scan_summary` calls.
    total_hits: u64,
    /// Files (re-)extracted, summed over the same calls.
    total_misses: u64,
}

struct CachedFleetIndex {
    path: PathBuf,
    stamp: FileStamp,
    racy: bool,
    index: FleetLeafIndex,
}

enum FleetIndexLoadError {
    NotFound(String),
    Other(String),
}

impl FleetIndexLoadError {
    fn from_io(action: &str, path: &Path, err: std::io::Error) -> Self {
        let msg = format!("failed to {action} fleet index {}: {err}", path.display());
        if err.kind() == ErrorKind::NotFound {
            Self::NotFound(msg)
        } else {
            Self::Other(msg)
        }
    }

    fn into_message(self) -> String {
        match self {
            Self::NotFound(msg) | Self::Other(msg) => msg,
        }
    }
}

impl McpServerState {
    fn load_fleet_index(&mut self, path: &Path) -> Result<&FleetLeafIndex, FleetIndexLoadError> {
        self.load_fleet_index_at(path, SystemTime::now())
    }

    fn load_fleet_index_at(
        &mut self,
        path: &Path,
        now: SystemTime,
    ) -> Result<&FleetLeafIndex, FleetIndexLoadError> {
        let canonical =
            fs::canonicalize(path).map_err(|e| FleetIndexLoadError::from_io("locate", path, e))?;
        let meta = fs::metadata(&canonical)
            .map_err(|e| FleetIndexLoadError::from_io("stat", &canonical, e))?;
        if !meta.is_file() {
            return Err(FleetIndexLoadError::Other(format!(
                "fleet index path {} is not a regular file",
                canonical.display()
            )));
        }
        let (stamp, racy) = stamp_of(&meta, now);
        let needs_reload = match &self.fleet_index {
            Some(cached) => {
                cached.path != canonical || cached.stamp != stamp || cached.racy || racy
            }
            None => true,
        };
        if needs_reload {
            let bytes = fs::read(&canonical)
                .map_err(|e| FleetIndexLoadError::from_io("read", &canonical, e))?;
            let index = FleetLeafIndex::from_json_bytes(&bytes).map_err(|e| {
                FleetIndexLoadError::Other(format!(
                    "invalid fleet index {}: {e}",
                    canonical.display()
                ))
            })?;
            self.fleet_index = Some(CachedFleetIndex {
                path: canonical,
                stamp,
                racy,
                index,
            });
        }
        self.fleet_index
            .as_ref()
            .map(|cached| &cached.index)
            .ok_or_else(|| {
                FleetIndexLoadError::Other("fleet index cache unexpectedly empty".to_owned())
            })
    }
}

type DepPackageKey = (PathBuf, String);

#[derive(Default)]
struct DepIndexCache {
    packages: BTreeMap<DepPackageKey, CachedDepPackage>,
}

#[derive(Default)]
struct CachedDepPackage {
    last_used: u64,
    files: BTreeMap<String, CachedDepFile>,
}

/// One cached dependency file: stamp, content hash, and derived data only (NO raw text).
struct CachedDepFile {
    stamp: FileStamp,
    racy: bool,
    blake3: [u8; 32],
    derived: DepFileDerived,
}

#[derive(Default)]
struct DepFileDerived {
    scan: Option<(String, Option<FileExtraction>)>,
    similar: Option<(String, DepSimilarityEntry)>,
}

#[derive(Default)]
struct DepSimilarityEntry {
    all_digest: SimilarityDigest,
    public_digest: SimilarityDigest,
    public_units: BTreeSet<(String, usize)>,
}

impl DepSimilarityEntry {
    fn of(extraction: Option<&FileExtraction>, shingle_width: usize) -> Self {
        let Some(extraction) = extraction else {
            return Self::default();
        };
        let all_digest = SimilarityDigest::of(Some(extraction), shingle_width);
        let public_digest = SimilarityDigest::of_filtered(Some(extraction), shingle_width, true);
        let public_units = extraction
            .units
            .iter()
            .filter(|unit| unit.visibility == Visibility::Public)
            .map(|unit| (unit.symbol_name.clone(), unit.start_line))
            .collect();
        Self {
            all_digest,
            public_digest,
            public_units,
        }
    }
}

struct DepRefreshCtx<'a> {
    clock: u64,
    now: SystemTime,
    include_tests: bool,
    fingerprint: &'a str,
    languages: &'a BTreeSet<SourceLanguage>,
}

enum DepRefreshOutcome<T> {
    StampOnly {
        rel: String,
        stamp: FileStamp,
        racy: bool,
    },
    Extracted {
        rel: String,
        stamp: FileStamp,
        racy: bool,
        blake3: [u8; 32],
        value: T,
    },
}

impl DepIndexCache {
    fn package_count(&self) -> usize {
        self.packages.len()
    }

    fn file_count(&self) -> usize {
        self.packages.values().map(|pkg| pkg.files.len()).sum()
    }

    /// Refresh one dependency package's derived slot without storing raw source text.
    ///
    /// Returns `(present_rel_paths, cache_hits, reparsed_misses)`.
    fn refresh_slot<T: Send>(
        &mut self,
        dep: &ResolvedDep,
        ctx: &DepRefreshCtx<'_>,
        slot: fn(&mut DepFileDerived) -> &mut Option<(String, T)>,
        derive: impl Fn(&str, &str) -> T + Sync,
    ) -> (Vec<String>, usize, usize) {
        let skip_nested = dep.ecosystem == DepEcosystem::Cargo;
        let langs = ctx.languages;
        let walked =
            match walk_paths_with_predicate(&dep.root_dir, ctx.include_tests, skip_nested, |path| {
                matches_languages(path, langs)
            }) {
                Ok(paths) => paths,
                Err(e) => {
                    eprintln!(
                        "vein mcp: skipped dependency `{}` ({}): {e}",
                        dep.repo_id,
                        dep.root_dir.display()
                    );
                    return (Vec::new(), 0, 0);
                }
            };

        let pkg_key = dep_package_key(dep);
        let pkg = self.packages.entry(pkg_key).or_default();
        pkg.last_used = ctx.clock;

        let mut present = Vec::with_capacity(walked.len());
        let mut to_process = Vec::new();
        let mut hits = 0usize;
        for (rel, path) in walked {
            let Ok(meta) = fs::symlink_metadata(&path) else {
                continue;
            };
            if !meta.file_type().is_file() {
                continue;
            }
            let (stamp, racy) = stamp_of(&meta, ctx.now);
            let existing = pkg.files.get_mut(&rel);
            let (existing_blake3, slot_current) = match existing {
                Some(entry) => {
                    let current = slot(&mut entry.derived)
                        .as_ref()
                        .is_some_and(|(fp, _)| fp == ctx.fingerprint);
                    if entry.stamp == stamp && !entry.racy && current {
                        hits += 1;
                        present.push(rel);
                        continue;
                    }
                    (Some(entry.blake3), current)
                }
                None => (None, false),
            };
            to_process.push((
                rel.clone(),
                path,
                stamp,
                racy,
                existing_blake3,
                slot_current,
            ));
            present.push(rel);
        }

        let processed: Vec<Option<DepRefreshOutcome<T>>> = to_process
            .into_par_iter()
            .map(|(rel, path, stamp, racy, existing_blake3, slot_current)| {
                let text = match fs::read_to_string(&path) {
                    Ok(text) => text,
                    Err(e) => {
                        eprintln!(
                            "vein mcp: skipped unreadable dep file {}: {e}",
                            path.display()
                        );
                        return None;
                    }
                };
                let blake3 = *blake3::hash(text.as_bytes()).as_bytes();
                if existing_blake3 == Some(blake3) && slot_current {
                    return Some(DepRefreshOutcome::StampOnly { rel, stamp, racy });
                }
                let value = derive(&rel, &text);
                // `text` is dropped right here: never retained in memory.
                Some(DepRefreshOutcome::Extracted {
                    rel,
                    stamp,
                    racy,
                    blake3,
                    value,
                })
            })
            .collect();

        let mut misses = 0usize;
        for item in processed.into_iter().flatten() {
            match item {
                DepRefreshOutcome::StampOnly { rel, stamp, racy } => {
                    hits += 1;
                    if let Some(entry) = pkg.files.get_mut(&rel) {
                        entry.stamp = stamp;
                        entry.racy = racy;
                    }
                }
                DepRefreshOutcome::Extracted {
                    rel,
                    stamp,
                    racy,
                    blake3,
                    value,
                } => {
                    misses += 1;
                    match pkg.files.get_mut(&rel) {
                        Some(entry) if entry.blake3 == blake3 => {
                            entry.stamp = stamp;
                            entry.racy = racy;
                            *slot(&mut entry.derived) = Some((ctx.fingerprint.to_owned(), value));
                        }
                        _ => {
                            let mut derived = DepFileDerived::default();
                            *slot(&mut derived) = Some((ctx.fingerprint.to_owned(), value));
                            pkg.files.insert(
                                rel,
                                CachedDepFile {
                                    stamp,
                                    racy,
                                    blake3,
                                    derived,
                                },
                            );
                        }
                    }
                }
            }
        }

        pkg.files.retain(|rel, _| {
            present.binary_search(rel).is_ok()
                || fs::symlink_metadata(dep.root_dir.join(rel))
                    .is_ok_and(|m| m.file_type().is_file())
        });
        (present, hits, misses)
    }

    fn enforce_bounds(&mut self) {
        loop {
            if self.packages.len() <= MAX_DEP_PACKAGES && self.file_count() <= MAX_DEP_FILES {
                return;
            }
            let victim = self
                .packages
                .iter()
                .min_by_key(|(key, pkg)| (pkg.last_used, *key))
                .map(|(key, _)| key.clone());
            match victim {
                Some(victim) => {
                    self.packages.remove(&victim);
                }
                None => return,
            }
        }
    }
}

#[derive(Default)]
struct IndexedRepo {
    last_used: u64,
    files: BTreeMap<String, CachedRepoFile>,
    manifests: BTreeMap<String, CachedManifest>,
}

impl IndexedRepo {
    fn text_bytes(&self) -> u64 {
        let files = self.files.values().map(|f| f.text.len() as u64);
        let manifests = self.manifests.values().map(|m| m.text.len() as u64);
        files.chain(manifests).sum()
    }
}

/// File identity checked before trusting cached contents.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct FileStamp {
    mtime_secs: i64,
    mtime_nanos: u32,
    byte_len: u64,
}

/// One cached file: its stamp, content hash, contents, and data derived from them.
struct CachedText<D> {
    stamp: FileStamp,
    /// The stamp was within [`RACY_WINDOW`] of the read, so the next lookup re-hashes.
    racy: bool,
    blake3: [u8; 32],
    text: String,
    derived: D,
}

type CachedRepoFile = CachedText<FileDerived>;
type CachedManifest = CachedText<()>;

/// Per-tool derived data, each tagged with the fingerprint of the settings it used.
#[derive(Default)]
struct FileDerived {
    /// Extraction for `vein_scan_summary`; `None` inside when the file does not parse.
    scan: Option<(String, Option<FileExtraction>)>,
    /// Shingle and type-shape digest for `vein_find_similar`.
    similar: Option<(String, SimilarityDigest)>,
}

/// Everything a file can match in `check_candidate_against_corpus`: the shingles of
/// every unit and every type-shape hash, sorted and deduplicated. A corpus unit is only
/// compared with a candidate unit sharing a shingle, and a type only with one sharing
/// its shape hash, so a file overlapping the snippet in neither cannot yield a
/// diagnostic.
#[derive(Default)]
struct SimilarityDigest {
    shingles: Vec<u64>,
    shape_hashes: Vec<String>,
}

impl SimilarityDigest {
    fn of(extraction: Option<&FileExtraction>, shingle_width: usize) -> Self {
        Self::of_filtered(extraction, shingle_width, false)
    }

    fn of_filtered(
        extraction: Option<&FileExtraction>,
        shingle_width: usize,
        public_only: bool,
    ) -> Self {
        let Some(extraction) = extraction else {
            return Self::default();
        };
        let mut shingles: Vec<u64> = extraction
            .units
            .iter()
            .filter(|unit| !public_only || unit.visibility == Visibility::Public)
            .flat_map(|unit| compute_shingles_tokens(&unit.normalized_tokens, shingle_width))
            .collect();
        shingles.sort_unstable();
        shingles.dedup();
        let mut shape_hashes: Vec<String> = extraction
            .type_shapes
            .iter()
            .map(|shape| shape.shape_blake3.clone())
            .collect();
        shape_hashes.sort_unstable();
        shape_hashes.dedup();
        Self {
            shingles,
            shape_hashes,
        }
    }

    fn overlaps(&self, other: &Self) -> bool {
        sorted_intersect(&self.shingles, &other.shingles)
            || sorted_intersect(&self.shape_hashes, &other.shape_hashes)
    }
}

fn sorted_intersect<T: Ord>(a: &[T], b: &[T]) -> bool {
    let (mut i, mut j) = (0, 0);
    while let (Some(x), Some(y)) = (a.get(i), b.get(j)) {
        match x.cmp(y) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => return true,
        }
    }
    false
}

/// One repository as walked by the current call.
struct RepoView {
    name: String,
    key: PathBuf,
    /// Sorted repo-relative paths of the walked files present in the index.
    paths: Vec<String>,
}

impl McpServerState {
    fn tick(&mut self) -> u64 {
        self.clock += 1;
        self.clock
    }

    fn repo(&self, key: &Path) -> Result<&IndexedRepo, String> {
        self.repos
            .get(key)
            .ok_or_else(|| format!("index lost repository {}", key.display()))
    }

    fn record(&mut self, hits: usize, misses: usize) {
        self.total_hits += hits as u64;
        self.total_misses += misses as u64;
    }

    /// Walk `repos` (in order) and bring their matching-language entries up to date,
    /// deduplicating paths that resolve to the same canonical path key.
    fn refresh_sources_for_languages(
        &mut self,
        repos: &[PathBuf],
        include_tests: bool,
        languages: &BTreeSet<SourceLanguage>,
    ) -> Result<Vec<RepoView>, String> {
        let now = SystemTime::now();
        let clock = self.tick();
        let mut seen_keys = BTreeSet::new();
        let mut views = Vec::new();
        for (name, dir) in crate::resolve_repo_names(repos)? {
            let key = canonical_or_self(dir);
            if !seen_keys.insert(key.clone()) {
                continue;
            }
            let walked = walk_paths_with_predicate(dir, include_tests, false, |path| {
                matches_languages(path, languages)
            })?;
            let repo = self.repos.entry(key.clone()).or_default();
            repo.last_used = clock;
            let paths = sync_texts(&mut repo.files, dir, walked, now)?;
            views.push(RepoView { name, key, paths });
        }
        Ok(views)
    }

    /// Walk `root` and bring its `Cargo.toml` entries up to date, returning sorted
    /// `(rel_path, contents)` pairs.
    fn refresh_manifests(&mut self, root: &Path) -> Result<Vec<(String, String)>, String> {
        let now = SystemTime::now();
        let clock = self.tick();
        let walked = walk_paths(root, false, is_cargo_manifest)?;
        let repo = self.repos.entry(canonical_or_self(root)).or_default();
        repo.last_used = clock;
        let paths = sync_texts(&mut repo.manifests, root, walked, now)?;
        Ok(paths
            .into_iter()
            .filter_map(|rel| {
                let text = repo.manifests.get(&rel)?.text.clone();
                Some((rel, text))
            })
            .collect())
    }

    /// Compute `derive(source)` in parallel for every walked file whose `slot` lacks a
    /// value for `fingerprint`; returns how many files were (re-)extracted.
    fn ensure_derived<T: Send>(
        &mut self,
        views: &[RepoView],
        slot: fn(&mut FileDerived) -> &mut Option<(String, T)>,
        fingerprint: &str,
        derive: impl Fn(&str, &str) -> T + Sync,
    ) -> usize {
        let mut pending: Vec<(&str, &mut CachedRepoFile)> = Vec::new();
        for (key, repo) in &mut self.repos {
            let walked: Vec<&RepoView> = views.iter().filter(|v| v.key == *key).collect();
            if walked.is_empty() {
                continue;
            }
            for (rel, file) in &mut repo.files {
                let current = slot(&mut file.derived)
                    .as_ref()
                    .is_some_and(|(fp, _)| fp == fingerprint);
                if !current && walked.iter().any(|v| v.paths.binary_search(rel).is_ok()) {
                    pending.push((rel.as_str(), file));
                }
            }
        }
        let computed = pending.len();
        pending.into_par_iter().for_each(|(rel, file)| {
            let value = derive(rel, &file.text);
            *slot(&mut file.derived) = Some((fingerprint.to_owned(), value));
        });
        computed
    }

    /// Evict least-recently-used repositories (and separately dependency packages) until
    /// every index bound holds.
    fn enforce_bounds(&mut self) {
        loop {
            let files: usize = self
                .repos
                .values()
                .map(|r| r.files.len() + r.manifests.len())
                .sum();
            let bytes: u64 = self.repos.values().map(IndexedRepo::text_bytes).sum();
            if self.repos.len() <= MAX_INDEXED_REPOS
                && files <= MAX_INDEXED_FILES
                && bytes <= MAX_INDEXED_SOURCE_BYTES
            {
                break;
            }
            let victim = self
                .repos
                .iter()
                .min_by_key(|(key, repo)| (repo.last_used, *key))
                .map(|(key, _)| key.clone());
            match victim {
                Some(victim) => {
                    self.repos.remove(&victim);
                }
                None => break,
            }
        }
        self.dep_cache.enforce_bounds();
    }
}

fn stamp_of(meta: &fs::Metadata, now: SystemTime) -> (FileStamp, bool) {
    let modified = meta.modified().ok();
    let (mtime_secs, mtime_nanos) = match modified.map(|t| t.duration_since(UNIX_EPOCH)) {
        Some(Ok(since)) => (
            i64::try_from(since.as_secs()).unwrap_or(i64::MAX),
            since.subsec_nanos(),
        ),
        Some(Err(before)) => {
            let before = before.duration();
            (
                i64::try_from(before.as_secs()).map_or(i64::MIN, |s| -s),
                before.subsec_nanos(),
            )
        }
        None => (0, 0),
    };
    let racy = modified.is_none_or(|t| !now.duration_since(t).is_ok_and(|age| age >= RACY_WINDOW));
    let stamp = FileStamp {
        mtime_secs,
        mtime_nanos,
        byte_len: meta.len(),
    };
    (stamp, racy)
}

/// Bring `entries` in line with the walked `(rel_path, path)` pairs (sorted) and return
/// the walked paths still present on disk.
///
/// An entry whose stamp is unchanged (and was not racy) is reused without reading the
/// file. Changed or new files are read and hashed in parallel; when the hash matches the
/// cached one only the stamp is refreshed, so derived data survives a touch. Entries not
/// walked this time are pruned once their file is gone (they may belong to a walk with
/// different options, such as included tests).
fn sync_texts<D: Default + Send>(
    entries: &mut BTreeMap<String, CachedText<D>>,
    root: &Path,
    walked: Vec<(String, PathBuf)>,
    now: SystemTime,
) -> Result<Vec<String>, String> {
    let mut present = Vec::with_capacity(walked.len());
    let mut to_read = Vec::new();
    for (rel, path) in walked {
        // Gone or replaced since the walk: skipped like a file never walked.
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        if !meta.file_type().is_file() {
            continue;
        }
        let (stamp, racy) = stamp_of(&meta, now);
        if !entries
            .get(&rel)
            .is_some_and(|entry| entry.stamp == stamp && !entry.racy)
        {
            to_read.push((rel.clone(), path, stamp, racy));
        }
        present.push(rel);
    }

    let reads: Vec<Result<_, String>> = to_read
        .into_par_iter()
        .map(|(rel, path, stamp, racy)| {
            let text = fs::read_to_string(&path)
                .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
            let blake3 = *blake3::hash(text.as_bytes()).as_bytes();
            Ok((rel, stamp, racy, blake3, text))
        })
        .collect();
    let mut errors = Vec::new();
    for read in reads {
        let (rel, stamp, racy, blake3, text) = match read {
            Ok(read) => read,
            Err(e) => {
                errors.push(e);
                continue;
            }
        };
        match entries.get_mut(&rel) {
            Some(entry) if entry.blake3 == blake3 => {
                entry.stamp = stamp;
                entry.racy = racy;
            }
            _ => {
                let entry = CachedText {
                    stamp,
                    racy,
                    blake3,
                    text,
                    derived: D::default(),
                };
                entries.insert(rel, entry);
            }
        }
    }
    entries.retain(|rel, _| {
        present.binary_search(rel).is_ok()
            || fs::symlink_metadata(root.join(rel)).is_ok_and(|m| m.file_type().is_file())
    });
    if errors.is_empty() {
        return Ok(present);
    }
    errors.sort();
    Err(format!(
        "failed to scan repository {}:\n  {}",
        root.display(),
        errors.join("\n  ")
    ))
}

fn matches_languages(path: &Path, languages: &BTreeSet<SourceLanguage>) -> bool {
    language_of(path, languages).is_some()
}

#[cfg(test)]
fn is_rs_file(path: &Path) -> bool {
    path.extension().and_then(|e| e.to_str()) == Some("rs")
}

fn is_cargo_manifest(path: &Path) -> bool {
    path.file_name().and_then(|n| n.to_str()) == Some("Cargo.toml")
}

/// Sorted `(rel_path, path)` pairs of the regular files under `root` accepted by `keep`,
/// with the same `.gitignore`, hidden-entry, symlink, and directory-skipping rules as
/// `walk.rs`, but without reading any file.
fn walk_paths(
    root: &Path,
    include_tests: bool,
    keep: fn(&Path) -> bool,
) -> Result<Vec<(String, PathBuf)>, String> {
    walk_paths_with_predicate(root, include_tests, false, keep)
}

/// Like [`walk_paths`], with optional nested Cargo crate skipping for dependency roots
/// (delegating directly to [`walk_filtered_paths`] in `walk.rs`).
fn walk_paths_with_predicate(
    root: &Path,
    include_tests: bool,
    skip_nested_cargo_crates: bool,
    keep: impl Fn(&Path) -> bool,
) -> Result<Vec<(String, PathBuf)>, String> {
    let opts = WalkOptions {
        include_tests,
        excludes: Vec::new(),
    };
    let entries = walk_filtered_paths(root, &opts, skip_nested_cargo_crates, |path| {
        keep(path).then_some(())
    })?;
    Ok(entries
        .into_iter()
        .map(|(rel, path, ())| (rel, path))
        .collect())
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
    let include_deps = json!({
        "type": "string",
        "enum": ["none", "direct", "transitive", "owned"],
        "description": "Also scan resolved dependencies: none (default), direct, transitive, or owned."
    });
    let include_private_deps = json!({
        "type": "boolean",
        "description": "Include non-public items from dependencies (default false; only public dependency API items are matched)."
    });
    let offline = json!({
        "type": "boolean",
        "description": "Resolve dependencies offline without network access (default true; Cargo.lock is never created or modified regardless)."
    });
    json!([
        {
            "name": "vein_find_similar",
            "description": "Search before writing: report functions, methods, Lean theorems/goal statements, and Verus specs already in `repos`, `fleet_index`, or `lean_elab_json` that match a snippet (Rust items/method/body, Lean declaration/goal statement, or elaborated `Lean.Expr` S-expression), ranked by similarity. Matched Lean `#statement` / elaborated Lean theorems and Verus `#spec` results include a bounded `proof_template` and structured `proof_guidance` (`tactics`, `shared_delegate`, `sound`).",
            "annotations": read_only,
            "inputSchema": {
                "type": "object",
                "properties": {
                    "snippet": { "type": "string", "description": "Source code to check (Rust by default, or `language`; accepts Lean theorem statements or elaborated `Lean.Expr` S-expressions when `language` is `lean`)." },
                    "language": {
                        "type": "string",
                        "description": "Source language of the snippet and scanned files: rust (default), lean, nix, nickel, python, or typescript."
                    },
                    "repos": repos,
                    "fleet_index": {
                        "type": "string",
                        "description": "Optional path to a pre-built fleet leaf-crate index JSON (`vein --build-fleet-index`) for sub-50ms duplicate checks without walking leaf repos (defaults to $VEIN_FLEET_INDEX if set)."
                    },
                    "valence_cache": {
                        "type": "string",
                        "description": "Optional path to a Valence proof-cache JSON (`valence.verification-cache.v1`, defaults to CLI `--valence-cache`, $VEIN_VALENCE_CACHE, or ~/.cache/vein/valence-proof-cache.json if present)."
                    },
                    "lean_elab_json": {
                        "type": "array",
                        "items": { "type": "string" },
                        "minItems": 1,
                        "maxItems": MAX_LEAN_ELAB_JSON_PATHS,
                        "description": format!("Optional paths to elaborated Lean 4 `Lean.Expr` JSON exports (`vein --emit-lean-dumper` + `lake env lean --run`, max {MAX_LEAN_ELAB_JSON_PATHS} files) for kernel-level proof retrieval without requiring `repos`.")
                    },
                    "unit_filter": {
                        "type": "string",
                        "enum": ["all", "statement", "proof"],
                        "description": "Filter matched units by proof/goal role: `all` (default), `statement` (Lean `#statement` / elaborated `#statement` and Verus `#spec` only), or `proof` (Lean `#proof` and Verus `#body` only)."
                    },
                    "min_tokens": {
                        "type": "integer", "minimum": 1, "maximum": MAX_SNIPPET_MIN_TOKENS,
                        "description": format!("Minimum normalized tokens per function (default {DEFAULT_SNIPPET_MIN_TOKENS}, or {DEFAULT_FILTERED_MIN_TOKENS} when `unit_filter` or `lean_elab_json` is used).")
                    },
                    "max_results": {
                        "type": "integer", "minimum": 1, "maximum": MAX_RESULTS_CAP,
                        "description": format!("Maximum results (default {DEFAULT_MAX_RESULTS}, capped at {MAX_RESULTS_CAP}).")
                    },
                    "include_deps": include_deps,
                    "include_private_deps": include_private_deps,
                    "offline": offline
                },
                "required": ["snippet"],
                "additionalProperties": false
            }
        },
        {
            "name": "vein_scan_summary",
            "description": "Scan repositories (and optionally their dependencies) for duplicated code and return the top earned-abstraction seam clusters by ROI plus structurally identical type clusters.",
            "annotations": read_only,
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repos": repos,
                    "languages": {
                        "type": "array",
                        "items": { "type": "string" },
                        "description": "Source languages to scan (default [\"rust\"]); accepts rust, nix, nickel, python, ts, lean, or all."
                    },
                    "include_same_repo": { "type": "boolean", "description": "Also report clones within one repository (default false)." },
                    "include_tests": { "type": "boolean", "description": "Include test code and test directories (default false)." },
                    "max_clusters": {
                        "type": "integer", "minimum": 1, "maximum": MAX_CLUSTERS_CAP,
                        "description": format!("Maximum clusters of each kind (default {DEFAULT_MAX_CLUSTERS}, capped at {MAX_CLUSTERS_CAP}).")
                    },
                    "include_deps": include_deps,
                    "include_private_deps": include_private_deps,
                    "offline": offline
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
        },
        {
            "name": "vein_index_stats",
            "description": "Report this session's in-memory repository index and separate dependency digest cache: cached repositories, files, manifests, content bytes, cached dependency packages/files, plus cumulative cache hits and re-parsed files over vein_find_similar and vein_scan_summary calls. Pass `clear: true` to drop both caches and counters first.",
            "annotations": read_only,
            "inputSchema": {
                "type": "object",
                "properties": {
                    "clear": { "type": "boolean", "description": "Drop the in-memory index, dependency cache, and counters (default false)." }
                },
                "additionalProperties": false
            }
        },
        {
            "name": "vein_find_algo_equiv",
            "description": "Find pure Rust functions across `repos` that are algorithmically equivalent under bounded e-graph saturation (including non-syntactic rewrites such as `for` loops vs `.bytes().all(...)`), noting whether a Lean 4 equivalence proof was synthesized.",
            "annotations": read_only,
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repos": repos,
                    "min_nodes": {
                        "type": "integer", "minimum": 1, "maximum": MAX_ALGO_MIN_NODES,
                        "description": format!("Minimum e-graph IR nodes per function (default {DEFAULT_ALGO_MIN_NODES}, capped at {MAX_ALGO_MIN_NODES}).")
                    },
                    "include_tests": {
                        "type": "boolean",
                        "description": "Include test directories when walking repositories (default false)."
                    },
                    "exclude": {
                        "type": "array",
                        "items": { "type": "string" },
                        "maxItems": MAX_EXCLUDE_GLOBS,
                        "description": format!("Optional glob patterns to exclude from repository walking (max {MAX_EXCLUDE_GLOBS}).")
                    },
                    "max_matches": {
                        "type": "integer", "minimum": 1, "maximum": MAX_ALGO_MATCHES_CAP,
                        "description": format!("Maximum matches returned (default {DEFAULT_ALGO_MAX_MATCHES}, capped at {MAX_ALGO_MATCHES_CAP}).")
                    }
                },
                "required": ["repos"],
                "additionalProperties": false
            }
        },
        {
            "name": "vein_check_semantic_drift",
            "description": "Discover same-signature, non-equivalent pure Rust function pairs across `repos` and optionally verify implication direction (`strictly-weaker`, `strictly-stronger`, `incomparable`) plus concrete `bv_decide` counterexamples using Lean 4.",
            "annotations": read_only,
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repos": repos,
                    "min_nodes": {
                        "type": "integer", "minimum": 1, "maximum": MAX_ALGO_MIN_NODES,
                        "description": format!("Minimum e-graph IR nodes per function (default {DEFAULT_ALGO_MIN_NODES}, capped at {MAX_ALGO_MIN_NODES}).")
                    },
                    "min_similarity": {
                        "type": "number", "minimum": 0.0, "maximum": 1.0,
                        "description": format!("Minimum normalized canonical-IR token Jaccard similarity for pairs without a shared name (default {DEFAULT_DRIFT_MIN_SIMILARITY}).")
                    },
                    "verify_lean": {
                        "type": "boolean",
                        "description": "Run synthesized Lean 4 implication and counterexample probes when a `lean` binary is available (default true; falls back cleanly with `lean_verified: false` if disabled or unavailable)."
                    },
                    "exclude": {
                        "type": "array",
                        "items": { "type": "string" },
                        "maxItems": MAX_EXCLUDE_GLOBS,
                        "description": format!("Optional glob patterns to exclude from repository walking (max {MAX_EXCLUDE_GLOBS}).")
                    },
                    "max_findings": {
                        "type": "integer", "minimum": 1, "maximum": MAX_DRIFT_FINDINGS_CAP,
                        "description": format!("Maximum findings or candidates returned (default {DEFAULT_DRIFT_MAX_FINDINGS}, capped at {MAX_DRIFT_FINDINGS_CAP}).")
                    }
                },
                "required": ["repos"],
                "additionalProperties": false
            }
        },
        {
            "name": "vein_check_rust_nickel_drift",
            "description": "Discover domain-aligned cross-language Rust validator and Nickel contract predicate pairs across `repos` and optionally verify equivalence, directional drift, pointwise `bv_decide` counterexamples, and read-only Nickel tightening plans using Lean 4.",
            "annotations": read_only,
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repos": repos,
                    "min_nodes": {
                        "type": "integer", "minimum": 1, "maximum": MAX_ALGO_MIN_NODES,
                        "description": format!("Minimum e-graph IR nodes per Rust validator (default {DEFAULT_ALGO_MIN_NODES}, capped at {MAX_ALGO_MIN_NODES}).")
                    },
                    "max_findings": {
                        "type": "integer", "minimum": 1, "maximum": MAX_DRIFT_FINDINGS_CAP,
                        "description": format!("Maximum findings or candidates returned (default {DEFAULT_DRIFT_MAX_FINDINGS}, capped at {MAX_DRIFT_FINDINGS_CAP}).")
                    },
                    "verify_lean": {
                        "type": "boolean",
                        "description": "Run synthesized Lean 4 equivalence, implication, and counterexample probes when a `lean` binary is available (default false; falls back cleanly with `verified_lean: false` if disabled or unavailable)."
                    }
                },
                "required": ["repos"],
                "additionalProperties": false
            }
        },
        {
            "name": "vein_preflight",
            "description": "T-0 pre-implementation guardrail lookup: deterministically returns matching fleet leaf primitives (`use <crate>::<fn>`, signature, `ast_hash`), active Kamacite domain newtypes (`kamacite.domain-types-codegen.v1`), and matching Mneme playbook pitfalls (`kiln.mneme-playbook-entry.v1`) for `query` before writing line 1.",
            "annotations": read_only,
            "inputSchema": {
                "type": "object",
                "properties": {
                    "query": {
                        "type": "string",
                        "description": "Free-text or identifier query describing the helper, domain type, or task (e.g. 'blake3 hex digest validator')."
                    },
                    "fleet_index_path": {
                        "type": "string",
                        "description": "Optional path to a pre-built FleetLeafIndex JSON (defaults to $VEIN_FLEET_INDEX if set)."
                    },
                    "valence_cache_path": {
                        "type": "string",
                        "description": "Optional path to a Valence proof-cache JSON (`valence.verification-cache.v1`, defaults to CLI `--valence-cache`, $VEIN_VALENCE_CACHE, or ~/.cache/vein/valence-proof-cache.json if present)."
                    },
                    "kamacite_receipt_path": {
                        "type": "string",
                        "description": "Optional path to a Kamacite domain-types codegen receipt JSON (`kamacite.domain-types-codegen.v1`, defaults to $KAMACITE_DOMAIN_TYPES_RECEIPT if set)."
                    },
                    "mneme_playbook_path": {
                        "type": "string",
                        "description": "Optional path to a Mneme playbook JSON file (`kiln.mneme-playbook-entry.v1`, single entry, array, or object with `entries`/`items`/`playbooks`, defaults to $MNEME_PLAYBOOK_PATH if set)."
                    },
                    "limit": {
                        "type": "integer",
                        "minimum": 1,
                        "maximum": 100,
                        "description": "Maximum matches returned per category (default 10, capped at 100)."
                    }
                },
                "required": ["query"],
                "additionalProperties": false
            }
        }
    ])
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

fn optional_language_arg(args: &Args) -> Result<SourceLanguage, String> {
    let Some(val) = args.get("language") else {
        return Ok(SourceLanguage::Rust);
    };
    let Some(raw) = val.as_str() else {
        return Err("`language` must be a string".to_owned());
    };
    SourceLanguage::parse_name(raw).ok_or_else(|| {
        format!("unknown language `{raw}` (expected rust, nix, nickel, python, ts, or lean)")
    })
}

fn optional_languages_arg(args: &Args) -> Result<BTreeSet<SourceLanguage>, String> {
    let Some(val) = args.get("languages") else {
        return Ok(BTreeSet::from([SourceLanguage::Rust]));
    };
    let Some(arr) = val.as_array() else {
        return Err("`languages` must be an array of language names".to_owned());
    };
    if arr.is_empty() {
        return Err("`languages` must contain at least one language".to_owned());
    }
    let mut out = BTreeSet::new();
    for item in arr {
        let Some(raw) = item.as_str() else {
            return Err("every element of `languages` must be a string".to_owned());
        };
        if raw.trim().eq_ignore_ascii_case("all") {
            out.extend(SourceLanguage::ALL);
        } else {
            let lang = SourceLanguage::parse_name(raw).ok_or_else(|| {
                format!(
                    "unknown language `{raw}` (expected rust, nix, nickel, python, ts, lean, or all)"
                )
            })?;
            out.insert(lang);
        }
    }
    Ok(out)
}

fn str_arg<'a>(args: &'a Args, key: &str) -> Result<&'a str, String> {
    args.get(key)
        .and_then(Value::as_str)
        .ok_or_else(|| format!("`{key}` must be a string"))
}

fn bool_arg(args: &Args, key: &str) -> Result<bool, String> {
    bool_arg_default(args, key, false)
}

fn bool_arg_default(args: &Args, key: &str, default: bool) -> Result<bool, String> {
    match args.get(key) {
        None | Some(Value::Null) => Ok(default),
        Some(value) => value
            .as_bool()
            .ok_or_else(|| format!("`{key}` must be a boolean")),
    }
}

fn deps_mode_arg(args: &Args) -> Result<DepsMode, String> {
    match args.get("include_deps") {
        None | Some(Value::Null) => Ok(DepsMode::None),
        Some(value) => {
            let raw = value
                .as_str()
                .ok_or_else(|| "`include_deps` must be a string".to_owned())?;
            parse_deps_mode(raw)
        }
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

/// Optional unit-interval floating-point number in `0.0..=1.0`.
fn f64_unit_arg(args: &Args, key: &str, default: f64) -> Result<f64, String> {
    match args.get(key) {
        None | Some(Value::Null) => Ok(default),
        Some(value) => {
            let Some(n) = value.as_f64() else {
                return Err(format!("`{key}` must be a number between 0.0 and 1.0"));
            };
            if !n.is_finite() || !(0.0..=1.0).contains(&n) {
                return Err(format!("`{key}` must be between 0.0 and 1.0"));
            }
            Ok(n)
        }
    }
}

fn optional_exclude_arg(args: &Args) -> Result<Vec<String>, String> {
    let Some(value) = args.get("exclude") else {
        return Ok(Vec::new());
    };
    if value.is_null() {
        return Ok(Vec::new());
    }
    let list = value
        .as_array()
        .ok_or_else(|| "`exclude` must be an array of glob strings".to_owned())?;
    if list.len() > MAX_EXCLUDE_GLOBS {
        return Err(format!(
            "`exclude` may list at most {MAX_EXCLUDE_GLOBS} globs"
        ));
    }
    list.iter()
        .map(|v| {
            v.as_str()
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
                .ok_or_else(|| "`exclude` entries must be non-empty strings".to_owned())
        })
        .collect()
}

enum FleetIndexSource {
    Explicit(PathBuf),
    AmbientEnv(PathBuf),
}

fn optional_fleet_index_arg(
    args: &Args,
    ambient_fleet_index: Option<PathBuf>,
) -> Result<Option<FleetIndexSource>, String> {
    if let Some(value) = args.get("fleet_index") {
        if value.is_null() {
            return Ok(None);
        }
        let s = value
            .as_str()
            .filter(|s| !s.is_empty())
            .ok_or_else(|| "`fleet_index` must be a non-empty file path string".to_owned())?;
        return Ok(Some(FleetIndexSource::Explicit(PathBuf::from(s))));
    }
    Ok(ambient_fleet_index.map(FleetIndexSource::AmbientEnv))
}

fn parse_bounded_path_array(
    value: &Value,
    arg_name: &str,
    item_kind: &str,
    plural_kind: &str,
    max_items: usize,
) -> Result<Vec<PathBuf>, String> {
    let list = value
        .as_array()
        .ok_or_else(|| format!("`{arg_name}` must be an array of {item_kind} paths"))?;
    if list.is_empty() || list.len() > max_items {
        return Err(format!(
            "`{arg_name}` must list 1 to {max_items} {plural_kind}"
        ));
    }
    list.iter()
        .map(|v| {
            v.as_str()
                .filter(|s| !s.is_empty())
                .map(PathBuf::from)
                .ok_or_else(|| format!("`{arg_name}` entries must be non-empty strings"))
        })
        .collect()
}

fn repos_arg(args: &Args) -> Result<Vec<PathBuf>, String> {
    let value = args
        .get("repos")
        .ok_or_else(|| "`repos` must be an array of directory paths".to_owned())?;
    parse_bounded_path_array(value, "repos", "directory", "directories", MAX_REPOS)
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

/// Repo-relative `/`-separated form of a user-supplied path.
fn normalize_rel_path(path: &str) -> String {
    let unified = path.replace('\\', "/");
    let mut rest = unified.as_str();
    while let Some(stripped) = rest.strip_prefix("./") {
        rest = stripped;
    }
    rest.to_owned()
}

/// Optional proof/goal unit filter for `vein_find_similar`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum UnitFilter {
    All,
    Statement,
    Proof,
}

impl UnitFilter {
    fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "all" => Ok(Self::All),
            "statement" => Ok(Self::Statement),
            "proof" => Ok(Self::Proof),
            other => Err(format!(
                "unknown `unit_filter` `{other}` (expected \"all\", \"statement\", or \"proof\")"
            )),
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::All => "all",
            Self::Statement => "statement",
            Self::Proof => "proof",
        }
    }

    fn matches_symbol(self, symbol: &str) -> bool {
        match self {
            Self::All => true,
            Self::Statement => symbol.ends_with("#statement") || symbol.ends_with("#spec"),
            Self::Proof => symbol.ends_with("#proof") || symbol.ends_with("#body"),
        }
    }

    fn matches_diagnostic(self, diag: &OctetSeamDiagnostic) -> bool {
        match self {
            Self::All => true,
            Self::Statement | Self::Proof => {
                diag.rule_id != RULE_TYPE_SHAPE_CLONE
                    && self.matches_symbol(&diag.symbol)
                    && self.matches_symbol(&diag.counterpart_symbol)
            }
        }
    }
}

fn optional_unit_filter_arg(args: &Args) -> Result<UnitFilter, String> {
    match args.get("unit_filter") {
        None | Some(Value::Null) => Ok(UnitFilter::All),
        Some(value) => {
            let raw = value
                .as_str()
                .ok_or_else(|| "`unit_filter` must be a string".to_owned())?;
            UnitFilter::parse(raw)
        }
    }
}

fn optional_lean_elab_json_arg(args: &Args) -> Result<Vec<PathBuf>, String> {
    let Some(value) = args.get("lean_elab_json") else {
        return Ok(Vec::new());
    };
    if value.is_null() {
        return Ok(Vec::new());
    }
    parse_bounded_path_array(
        value,
        "lean_elab_json",
        "file",
        "files",
        MAX_LEAN_ELAB_JSON_PATHS,
    )
}

/// Sorted Lean 4 tactic keywords surfaced in `proof_guidance.tactics`.
///
/// Kept strictly sorted in ASCII lexicographic order for `binary_search`.
/// Intentionally excludes unsound placeholders (`sorry`, `admit`).
const LEAN_TACTIC_KEYWORDS: &[&str] = &[
    "ac_rfl",
    "aesop",
    "all_goals",
    "any_goals",
    "apply",
    "assumption",
    "bv_decide",
    "by_cases",
    "by_contra",
    "calc",
    "cases",
    "change",
    "clear",
    "congr",
    "constructor",
    "contradiction",
    "contrapose",
    "decide",
    "done",
    "dsimp",
    "exact",
    "exfalso",
    "exists",
    "ext",
    "field_simp",
    "first",
    "focus",
    "funext",
    "generalize",
    "grind",
    "have",
    "induction",
    "injection",
    "intro",
    "intros",
    "linarith",
    "nlinarith",
    "nomatch",
    "norm_num",
    "obtain",
    "omega",
    "positivity",
    "push_neg",
    "rcases",
    "refine",
    "rename_i",
    "repeat",
    "revert",
    "rewrite",
    "rfl",
    "ring",
    "rintro",
    "rw",
    "show",
    "simp",
    "simp_all",
    "simpa",
    "specialize",
    "split",
    "subst",
    "suffices",
    "tauto",
    "trivial",
    "try",
    "unfold",
];

/// Structured proof-synthesis guidance attached to matched Lean `#statement` and Verus `#spec`
/// results (omitted on non-statement matches for backwards compatibility).
#[derive(Debug, Clone, PartialEq, Eq)]
struct ProofGuidance {
    /// Deterministically sorted Lean 4 tactic keywords and `vein_tactic_*` macros observed inside
    /// the matched `proof_template`.
    tactics: Vec<String>,
    /// Ready-to-use `VeinShared.<name>` delegation hint when the matched theorem lives inside
    /// `namespace VeinShared` or a `VeinShared.lean` module.
    shared_delegate: Option<String>,
    /// Whether `proof_template` is present and free of `sorry` / `admit` / `axiom` / `sorryAx`.
    sound: bool,
}

impl ProofGuidance {
    fn to_json(&self) -> Value {
        json!({
            "tactics": self.tactics,
            "shared_delegate": self.shared_delegate,
            "sound": self.sound,
        })
    }
}

/// One `vein_find_similar` result: an [`OctetSeamDiagnostic`] plus an optional bounded
/// verified `proof_template`, `proof_guidance`, effect summary metadata, and Valence provenance.
#[derive(Debug, Clone)]
struct McpSimilarResult {
    diagnostic: OctetSeamDiagnostic,
    proof_template: Option<String>,
    proof_guidance: Option<ProofGuidance>,
    effect_mask: Option<u32>,
    effect_names: Option<Vec<&'static str>>,
    effect_witness: Option<String>,
    valence_provenance: Option<ProvenanceBadges>,
}

impl McpSimilarResult {
    fn new(diagnostic: OctetSeamDiagnostic, proof_template: Option<String>) -> Self {
        let proof_guidance = build_proof_guidance(&diagnostic, proof_template.as_deref());
        Self {
            diagnostic,
            proof_template,
            proof_guidance,
            effect_mask: None,
            effect_names: None,
            effect_witness: None,
            valence_provenance: None,
        }
    }

    fn attach_fleet_metadata(
        mut self,
        entry: &vein_core::fleet_index::FleetLeafEntry,
        valence_cache: Option<&ValenceProofCache>,
    ) -> Self {
        self.effect_mask = Some(entry.effect_mask);
        self.effect_names = Some(effect_names(entry.effect_mask));
        self.effect_witness = entry.effect_witness.clone();
        self.valence_provenance = valence_cache.and_then(|c| c.lookup_for_fleet_entry(entry));
        self
    }

    fn attach_proof_template(&mut self, proof_template: Option<String>) {
        self.proof_template = proof_template;
        self.proof_guidance =
            build_proof_guidance(&self.diagnostic, self.proof_template.as_deref());
    }

    fn to_json(&self) -> Result<Value, String> {
        let mut val = serde_json::to_value(&self.diagnostic)
            .map_err(|e| format!("failed to encode diagnostic: {e}"))?;
        if let Some(obj) = val.as_object_mut() {
            if let Some(template) = &self.proof_template {
                obj.insert("proof_template".to_owned(), Value::String(template.clone()));
            }
            if let Some(guidance) = &self.proof_guidance {
                obj.insert("proof_guidance".to_owned(), guidance.to_json());
            }
            if let Some(mask) = self.effect_mask {
                obj.insert("effect_mask".to_owned(), json!(mask));
            }
            if let Some(names) = &self.effect_names {
                obj.insert("effect_names".to_owned(), json!(names));
            }
            if let Some(witness) = &self.effect_witness {
                obj.insert("effect_witness".to_owned(), json!(witness));
            }
            if let Some(badges) = &self.valence_provenance {
                obj.insert("valence_provenance".to_owned(), json!(badges));
            }
        }
        Ok(val)
    }
}

fn is_statement_diagnostic(diagnostic: &OctetSeamDiagnostic) -> bool {
    diagnostic.rule_id != RULE_TYPE_SHAPE_CLONE
        && (diagnostic.counterpart_symbol.ends_with("#statement")
            || diagnostic.counterpart_symbol.ends_with("#spec"))
}

fn build_proof_guidance(
    diagnostic: &OctetSeamDiagnostic,
    proof_template: Option<&str>,
) -> Option<ProofGuidance> {
    if !is_statement_diagnostic(diagnostic) {
        return None;
    }
    let is_lean = diagnostic.counterpart_symbol.ends_with("#statement");
    let tactics = match (is_lean, proof_template) {
        (true, Some(tpl)) => extract_lean_tactics(tpl),
        _ => Vec::new(),
    };
    let shared_delegate = if is_lean {
        extract_shared_delegate(&diagnostic.counterpart_symbol, &diagnostic.counterpart_path)
    } else {
        None
    };
    let sound = proof_template
        .is_some_and(|tpl| vein_core::extract::check_lean_proof_soundness(None, tpl).is_ok());
    Some(ProofGuidance {
        tactics,
        shared_delegate,
        sound,
    })
}

fn is_vein_shared_lean_path(path: &str) -> bool {
    let normalized = path.replace('\\', "/");
    normalized == "VeinShared.lean" || normalized.ends_with("/VeinShared.lean")
}

/// Extract a ready-to-use `VeinShared.<name>` delegation hint if the matched Lean theorem lives
/// inside `namespace VeinShared` (including crate-prefixed fleet-index paths such as
/// `crate_name::VeinShared::lemma#statement`) or in a `VeinShared.lean` module.
fn extract_shared_delegate(counterpart_symbol: &str, counterpart_path: &str) -> Option<String> {
    let base = counterpart_symbol
        .strip_suffix("#statement")
        .unwrap_or(counterpart_symbol);
    let segments: Vec<&str> = base.split("::").filter(|s| !s.is_empty()).collect();
    if let Some(pos) = segments.iter().position(|&seg| seg == "VeinShared")
        && pos + 1 < segments.len()
    {
        return Some(format!("VeinShared.{}", segments[pos + 1..].join(".")));
    }
    if is_vein_shared_lean_path(counterpart_path)
        && let Some(&leaf) = segments.last()
    {
        return Some(format!("VeinShared.{leaf}"));
    }
    None
}

/// Advance past a Lean comment (`-- ...` or nested `/- ... -/`), double-quoted string literal,
/// char literal (`'c'` / `'\n'`), or guillemet identifier (`«...»`) starting at `i`.
///
/// Returns `Some(next_index)` when a non-code construct was consumed.
fn skip_lean_non_code(bytes: &[u8], i: usize) -> Option<usize> {
    let b = *bytes.get(i)?;
    if b == b'-' && bytes.get(i + 1) == Some(&b'-') {
        let mut j = i + 2;
        while j < bytes.len() && bytes[j] != b'\n' {
            j += 1;
        }
        return Some(j);
    }
    if b == b'/' && bytes.get(i + 1) == Some(&b'-') {
        let mut j = i + 2;
        let mut depth = 1usize;
        while j < bytes.len() && depth > 0 {
            if bytes[j] == b'/' && bytes.get(j + 1) == Some(&b'-') {
                depth += 1;
                j += 2;
            } else if bytes[j] == b'-' && bytes.get(j + 1) == Some(&b'/') {
                depth -= 1;
                j += 2;
            } else {
                j += 1;
            }
        }
        return Some(j);
    }
    if b == b'"' {
        let mut j = i + 1;
        while j < bytes.len() {
            if bytes[j] == b'\\' && j + 1 < bytes.len() {
                j += 2;
                continue;
            }
            if bytes[j] == b'"' {
                return Some(j + 1);
            }
            j += 1;
        }
        return Some(j);
    }
    if b == b'\'' {
        // Char literal `'c'` or escaped char literal `'\n'` (avoid consuming identifier primes).
        if bytes.get(i + 1) == Some(&b'\\')
            && bytes.get(i + 3) == Some(&b'\'')
            && bytes.get(i + 2).is_some()
        {
            return Some(i + 4);
        }
        if let Some(&ch) = bytes.get(i + 1)
            && ch != b'\''
            && ch != b'\n'
            && bytes.get(i + 2) == Some(&b'\'')
        {
            return Some(i + 3);
        }
    }
    // Guillemet identifier `«...»` (UTF-8 `\xc2\xab` .. `\xc2\xbb`).
    if b == 0xc2 && bytes.get(i + 1) == Some(&0xab) {
        let mut j = i + 2;
        while j < bytes.len() {
            if bytes[j] == 0xc2 && bytes.get(j + 1) == Some(&0xbb) {
                return Some(j + 2);
            }
            j += 1;
        }
        return Some(j);
    }
    None
}

/// If `proof_template` begins with a Lean declaration header (`theorem`, `lemma`, `def`, ...),
/// return the byte offset immediately after its top-level `:=` so header identifiers are not
/// mistaken for proof tactics; otherwise return `0`.
fn lean_proof_body_start(proof_template: &str) -> usize {
    let trimmed = proof_template.trim_start();
    let starts_with_decl = matches!(
        leading_lean_decl_word(trimmed),
        Some("theorem" | "lemma" | "def" | "abbrev" | "example" | "instance")
    );
    if !starts_with_decl {
        return 0;
    }
    let bytes = proof_template.as_bytes();
    let mut i = 0usize;
    let mut depth = 0usize;
    while i < bytes.len() {
        if let Some(next) = skip_lean_non_code(bytes, i) {
            i = next;
            continue;
        }
        match bytes[i] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            b':' if depth == 0 && bytes.get(i + 1) == Some(&b'=') => return i + 2,
            _ => {}
        }
        i += 1;
    }
    0
}

/// Deterministically extract a sorted list of Lean 4 tactic keywords and `vein_tactic_*` macros
/// observed in the proof body of `proof_template`, ignoring comments, strings, char literals,
/// guillemet identifiers, and dot-qualified projections (e.g. `Nat.add_zero`, `Eq.subst`).
fn extract_lean_tactics(proof_template: &str) -> Vec<String> {
    let start = lean_proof_body_start(proof_template);
    let body = proof_template.get(start..).unwrap_or(proof_template);
    let bytes = body.as_bytes();
    let mut tactics = BTreeSet::new();
    let mut i = 0usize;
    let mut after_dot = false;

    while i < bytes.len() {
        if let Some(next) = skip_lean_non_code(bytes, i) {
            after_dot = false;
            i = next;
            continue;
        }
        let b = bytes[i];
        if b == b'.' {
            after_dot = true;
            i += 1;
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let ident_start = i;
            i += 1;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric()
                    || matches!(bytes[i], b'_' | b'\'' | b'?' | b'!'))
            {
                i += 1;
            }
            if !after_dot && let Some(raw_ident) = body.get(ident_start..i) {
                if raw_ident.starts_with("vein_tactic_") {
                    tactics.insert(raw_ident.trim_end_matches(['?', '!']).to_owned());
                } else {
                    let base = raw_ident.trim_end_matches(['?', '!']);
                    if LEAN_TACTIC_KEYWORDS.binary_search(&base).is_ok() {
                        tactics.insert(base.to_owned());
                    }
                }
            }
            after_dot = false;
            continue;
        }
        after_dot = false;
        i += 1;
    }

    tactics.into_iter().collect()
}

/// Prepared snippet ready for matching against fleet index, repo corpus, and/or `lean_elab_json`.
struct PreparedCandidate {
    source: String,
    wrap_label: &'static str,
    snippet_path: String,
    /// Present when `snippet` is a raw elaborated `Lean.Expr` S-expression.
    elab_json: Option<String>,
}

/// Whether `snippet` is a raw elaborated `Lean.Expr` S-expression emitted by
/// `LEAN_ELAB_DUMPER_SCRIPT` (e.g., `(forall Nat (app ...))`).
fn is_elaborated_lean_sexp(snippet: &str) -> bool {
    let trimmed = snippet.trim();
    if !(trimmed.starts_with('(') && trimmed.ends_with(')')) {
        return false;
    }
    let inner = trimmed[1..trimmed.len() - 1].trim_start();
    let head_end = inner
        .find(|c: char| c.is_whitespace() || c == '(' || c == ')')
        .unwrap_or(inner.len());
    matches!(
        &inner[..head_end],
        "forall" | "lam" | "app" | "let" | "proj" | "fvar" | "mvar" | "nat" | "str" | "sort"
    )
}

fn prepare_snippet_candidate(
    snippet: &str,
    language: SourceLanguage,
    unit_filter: UnitFilter,
    extractor: &Analyzer,
) -> Result<PreparedCandidate, String> {
    if language == SourceLanguage::Rust {
        let (source, wrap) = virtual_candidate(snippet, extractor)?;
        return Ok(PreparedCandidate {
            source,
            wrap_label: wrap.as_str(),
            snippet_path: SNIPPET_PATH.to_owned(),
            elab_json: None,
        });
    }
    if language == SourceLanguage::Lean {
        if is_elaborated_lean_sexp(snippet) {
            let synthetic = json!({
                "schema_version": ELAB_LEAN_SCHEMA_VERSION,
                "decls": [{
                    "name": SNIPPET_FN,
                    "kind": "theorem",
                    "path": "snippet.lean",
                    "start_line": 1,
                    "end_line": 1,
                    "type_expr": snippet.trim(),
                    "value_expr": Value::Null,
                    "is_private": false,
                    "is_test": false,
                }]
            })
            .to_string();
            return Ok(PreparedCandidate {
                source: snippet.to_owned(),
                wrap_label: "lean-elab-sexp",
                snippet_path: "snippet.lean".to_owned(),
                elab_json: Some(synthetic),
            });
        }
        let raw_has_match = extractor
            .extract_source_for_language(SourceLanguage::Lean, snippet)
            .is_some_and(|ex| {
                ex.units
                    .iter()
                    .any(|u| unit_filter.matches_symbol(&u.symbol_name))
            });
        if !raw_has_match {
            if let Some(wrapped) = wrap_bare_lean_statement(snippet, unit_filter)
                && extractor
                    .extract_source_for_language(SourceLanguage::Lean, &wrapped)
                    .is_some_and(|ex| {
                        ex.units
                            .iter()
                            .any(|u| u.symbol_name.ends_with("#statement"))
                    })
            {
                return Ok(PreparedCandidate {
                    source: wrapped,
                    wrap_label: "lean-statement",
                    snippet_path: "snippet.lean".to_owned(),
                    elab_json: None,
                });
            }
            if unit_filter == UnitFilter::Proof
                && let Some(wrapped) = wrap_bare_lean_proof(snippet)
                && extractor
                    .extract_source_for_language(SourceLanguage::Lean, &wrapped)
                    .is_some_and(|ex| ex.units.iter().any(|u| u.symbol_name.ends_with("#proof")))
            {
                return Ok(PreparedCandidate {
                    source: wrapped,
                    wrap_label: "lean-proof",
                    snippet_path: "snippet.lean".to_owned(),
                    elab_json: None,
                });
            }
        }
        return Ok(PreparedCandidate {
            source: snippet.to_owned(),
            wrap_label: "raw",
            snippet_path: "snippet.lean".to_owned(),
            elab_json: None,
        });
    }
    let ext = language.extensions().first().copied().unwrap_or("txt");
    Ok(PreparedCandidate {
        source: snippet.to_owned(),
        wrap_label: "raw",
        snippet_path: format!("snippet.{ext}"),
        elab_json: None,
    })
}

/// Wrap a bare Lean theorem header or goal proposition without `:=` into a complete
/// theorem stub (`... := by sorry`) so the Lean frontend emits its `#statement` unit.
fn wrap_bare_lean_statement(snippet: &str, unit_filter: UnitFilter) -> Option<String> {
    let trimmed = snippet.trim();
    if trimmed.is_empty() || trimmed.contains(":=") {
        return None;
    }
    let first_word = leading_lean_decl_word(trimmed);
    if matches!(first_word, Some("theorem" | "lemma")) {
        return Some(format!("{trimmed} := by sorry\n"));
    }
    if unit_filter != UnitFilter::Statement {
        return None;
    }
    if matches!(
        first_word,
        Some(
            "def"
                | "abbrev"
                | "structure"
                | "inductive"
                | "coinductive"
                | "class"
                | "instance"
                | "opaque"
                | "axiom"
                | "example"
                | "namespace"
                | "section"
                | "end"
                | "import"
                | "open"
                | "variable"
                | "variables"
                | "universe"
                | "universes"
                | "mutual"
                | "set_option"
                | "attribute"
        )
    ) {
        return None;
    }
    if trimmed.starts_with(['(', '{', '[', '⦃']) {
        Some(format!("theorem {SNIPPET_FN} {trimmed} := by sorry\n"))
    } else {
        Some(format!("theorem {SNIPPET_FN} : {trimmed} := by sorry\n"))
    }
}

/// Wrap a bare Lean `by ...` tactic script so `#proof` matching works directly.
fn wrap_bare_lean_proof(snippet: &str) -> Option<String> {
    let trimmed = snippet.trim();
    let rest = trimmed.strip_prefix("by")?;
    if !rest.starts_with(char::is_whitespace) {
        return None;
    }
    Some(format!("theorem {SNIPPET_FN} : True := {trimmed}\n"))
}

/// First non-modifier keyword at the start of a Lean declaration (skipping `@[...]` and modifiers).
fn leading_lean_decl_word(s: &str) -> Option<&str> {
    let mut rest = s.trim_start();
    loop {
        if let Some(after_at) = rest.strip_prefix("@[") {
            let close = after_at.find(']')?;
            rest = after_at[close + 1..].trim_start();
            continue;
        }
        let end = rest
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .unwrap_or(rest.len());
        if end == 0 {
            return None;
        }
        let word = &rest[..end];
        if matches!(
            word,
            "private"
                | "protected"
                | "public"
                | "noncomputable"
                | "partial"
                | "unsafe"
                | "nonrec"
                | "scoped"
                | "local"
                | "meta"
                | "irreducible"
        ) {
            rest = rest[end..].trim_start();
            continue;
        }
        return Some(word);
    }
}

fn exact_kind_rank(kind: ExactMatchKind) -> u8 {
    match kind {
        ExactMatchKind::ExactNormalizedAst => 3,
        ExactMatchKind::LiteralParameterized => 2,
        ExactMatchKind::NearClone => 1,
    }
}

fn exact_kind_label(kind: ExactMatchKind) -> &'static str {
    match kind {
        ExactMatchKind::ExactNormalizedAst => "exact",
        ExactMatchKind::LiteralParameterized => "literal-parameterized",
        ExactMatchKind::NearClone => "near-clone",
    }
}

fn fleet_match_to_diagnostic(
    snippet_path: &str,
    matched: &FleetExtractionMatch,
    config: &OctetSeamCheckConfig,
) -> OctetSeamDiagnostic {
    let entry = &matched.best_match.entry;
    let kind = matched.best_match.match_kind;
    let jaccard = matched.best_match.jaccard;
    let severity = match kind {
        ExactMatchKind::ExactNormalizedAst => config.exact_severity,
        ExactMatchKind::LiteralParameterized => config.literal_severity,
        ExactMatchKind::NearClone => config.near_severity,
    };
    OctetSeamDiagnostic {
        rule_id: RULE_FLEET_LEAF_DUPLICATE.to_owned(),
        severity,
        repo: SNIPPET_REPO.to_owned(),
        path: snippet_path.to_owned(),
        start_line: matched.candidate_start_line,
        end_line: matched.candidate_end_line,
        symbol: matched.candidate_symbol.clone(),
        counterpart_repo: entry.package_name.clone(),
        counterpart_path: entry.source_path.clone(),
        counterpart_symbol: entry.qualified_path.clone(),
        counterpart_start_line: entry.start_line,
        jaccard,
        message: format!(
            "duplicates owned leaf crate helper `{}` ({}; jaccard={jaccard:.2}) — \
             delegate to `{}(...)` (add `{}` dependency if needed) instead of reimplementing",
            entry.qualified_path,
            exact_kind_label(kind),
            entry.qualified_path,
            entry.package_name,
        ),
    }
}

/// Extract a bounded `proof_template` from a `FleetLeafEntry` whose `signature` carries a
/// verified proof body or elaborated `value_expr` (`lean-elab <sym> := <expr>`,
/// `lean <sym> := <proof>`, `verus <sym> := <proof>`, or a direct Lean/Verus declaration).
fn extract_fleet_entry_proof_template(
    entry: &vein_core::fleet_index::FleetLeafEntry,
) -> Option<String> {
    for prefix in ["lean-elab ", "lean ", "verus "] {
        if let Some(rest) = entry.signature.strip_prefix(prefix) {
            let (_, body) = rest.split_once(" := ")?;
            return bound_proof_template(body, MAX_PROOF_TEMPLATE_BYTES);
        }
    }
    if entry.qualified_path.ends_with("#statement") && entry.signature.contains(" := ") {
        return bound_proof_template(&entry.signature, MAX_PROOF_TEMPLATE_BYTES);
    }
    if entry.qualified_path.ends_with("#spec") && entry.signature.contains('{') {
        return bound_proof_template(&entry.signature, MAX_PROOF_TEMPLATE_BYTES);
    }
    None
}

fn query_fleet_index_for_candidate(
    fleet_index: &FleetLeafIndex,
    prepared: &PreparedCandidate,
    config: &OctetSeamCheckConfig,
    unit_filter: UnitFilter,
    valence_cache: Option<&ValenceProofCache>,
) -> Result<Vec<McpSimilarResult>, String> {
    if let Some(elab_json) = &prepared.elab_json {
        let min_leaf_tokens = config
            .analysis
            .min_fn_tokens
            .min(DEFAULT_MIN_LEAF_FN_TOKENS);
        let by_path = extract_elaborated_lean_json(elab_json, min_leaf_tokens)?;
        let mut ranked: Vec<(ExactMatchKind, McpSimilarResult)> = Vec::new();
        for extracted in by_path.values() {
            for m in fleet_index.query_extraction(SNIPPET_REPO, extracted, &config.analysis) {
                let diagnostic = fleet_match_to_diagnostic(&prepared.snippet_path, &m, config);
                if !unit_filter.matches_diagnostic(&diagnostic) {
                    continue;
                }
                let proof_template = extract_fleet_entry_proof_template(&m.best_match.entry);
                ranked.push((
                    m.best_match.match_kind,
                    McpSimilarResult::new(diagnostic, proof_template)
                        .attach_fleet_metadata(&m.best_match.entry, valence_cache),
                ));
            }
        }
        ranked.sort_by(|(ka, a), (kb, b)| {
            exact_kind_rank(*kb)
                .cmp(&exact_kind_rank(*ka))
                .then_with(|| b.diagnostic.jaccard.total_cmp(&a.diagnostic.jaccard))
                .then_with(|| {
                    (
                        a.diagnostic.repo.as_str(),
                        a.diagnostic.path.as_str(),
                        a.diagnostic.start_line,
                        a.diagnostic.end_line,
                        a.diagnostic.symbol.as_str(),
                        a.diagnostic.counterpart_symbol.as_str(),
                    )
                        .cmp(&(
                            b.diagnostic.repo.as_str(),
                            b.diagnostic.path.as_str(),
                            b.diagnostic.start_line,
                            b.diagnostic.end_line,
                            b.diagnostic.symbol.as_str(),
                            b.diagnostic.counterpart_symbol.as_str(),
                        ))
                })
        });
        return Ok(ranked
            .into_iter()
            .take(config.analysis.max_matches)
            .map(|(_, item)| item)
            .collect());
    }

    let diagnostics = check_candidate_against_fleet_index(
        SNIPPET_REPO,
        &prepared.snippet_path,
        &prepared.source,
        fleet_index,
        config,
    );
    Ok(diagnostics
        .into_iter()
        .filter(|d| unit_filter.matches_diagnostic(d))
        .map(|diagnostic| {
            let matched_entry = fleet_index.entries.iter().find(|e| {
                e.package_name == diagnostic.counterpart_repo
                    && e.source_path == diagnostic.counterpart_path
                    && e.qualified_path == diagnostic.counterpart_symbol
                    && e.start_line == diagnostic.counterpart_start_line
            });
            let proof_template = matched_entry.and_then(extract_fleet_entry_proof_template);
            let item = McpSimilarResult::new(diagnostic, proof_template);
            match matched_entry {
                Some(entry) => item.attach_fleet_metadata(entry, valence_cache),
                None => item,
            }
        })
        .collect())
}

fn query_lean_elab_json_files(
    paths: &[PathBuf],
    language: SourceLanguage,
    prepared: &PreparedCandidate,
    config: &OctetSeamCheckConfig,
    unit_filter: UnitFilter,
) -> Result<(usize, Vec<McpSimilarResult>), String> {
    let elab_analysis = AnalysisConfig {
        max_matches: usize::MAX,
        cross_repo: CrossRepoPolicy::CrossRepoOnly,
        dep_match_scope: DepMatchScope::FirstPartyVsDeps,
        dep_public_only: false,
        ..config.analysis.clone()
    };
    let mut analyzer = Analyzer::new(elab_analysis);
    if let Some(elab_json) = &prepared.elab_json {
        analyzer.ingest_elaborated_lean_json(SNIPPET_REPO, elab_json)?;
    } else {
        analyzer.ingest_source_for_language(
            language,
            SNIPPET_REPO,
            &prepared.snippet_path,
            &prepared.source,
        );
    }

    let mut used_labels: BTreeMap<String, usize> = BTreeMap::new();
    let mut elab_value_exprs: BTreeMap<(String, String, String, usize), String> = BTreeMap::new();
    let mut modules_scanned = 0usize;

    for json_path in paths {
        let raw = fs::read_to_string(json_path).map_err(|e| {
            format!(
                "failed to read elaborated Lean JSON {}: {e}",
                json_path.display()
            )
        })?;
        let export: ElaboratedLeanExport = serde_json::from_str(&raw)
            .map_err(|e| format!("invalid elaborated Lean JSON {}: {e}", json_path.display()))?;
        let base = json_path
            .file_stem()
            .and_then(|s| s.to_str())
            .filter(|s| !s.is_empty())
            .unwrap_or("lean-elab");
        let count = used_labels.entry(base.to_owned()).or_insert(0);
        *count += 1;
        let repo_label = if *count == 1 {
            base.to_owned()
        } else {
            format!("{base}#{count}")
        };
        for decl in &export.decls {
            if decl.kind == ElaboratedDeclKind::Theorem
                && let Some(val) = decl
                    .value_expr
                    .as_deref()
                    .and_then(|v| bound_proof_template(v, MAX_PROOF_TEMPLATE_BYTES))
            {
                elab_value_exprs.insert(
                    (
                        repo_label.clone(),
                        decl.path.clone(),
                        decl.name.replace('.', "::"),
                        decl.start_line.max(1),
                    ),
                    val,
                );
            }
        }
        analyzer.set_repo_role(&repo_label, SourceRole::DirectDependency, None);
        let mod_count = analyzer
            .ingest_elaborated_lean_json(&repo_label, &raw)
            .map_err(|e| format!("invalid elaborated Lean JSON {}: {e}", json_path.display()))?;
        modules_scanned += mod_count;
    }

    let report = analyzer.finish();
    let mut diag_cfg = config.clone();
    diag_cfg.include_type_shapes = false;
    let results = diagnostics_from_report(&report, &diag_cfg)
        .into_iter()
        .filter(|d| d.repo == SNIPPET_REPO && unit_filter.matches_diagnostic(d))
        .map(|diagnostic| {
            let base_sym = diagnostic
                .counterpart_symbol
                .strip_suffix("#statement")
                .unwrap_or(&diagnostic.counterpart_symbol);
            let proof_template = elab_value_exprs
                .get(&(
                    diagnostic.counterpart_repo.clone(),
                    diagnostic.counterpart_path.clone(),
                    base_sym.to_owned(),
                    diagnostic.counterpart_start_line,
                ))
                .cloned();
            McpSimilarResult::new(diagnostic, proof_template)
        })
        .collect();
    Ok((modules_scanned, results))
}

fn symbol_matches_qualified(counterpart_base: &str, unit_symbol: &str) -> bool {
    counterpart_base == unit_symbol
        || counterpart_base
            .strip_suffix(unit_symbol)
            .is_some_and(|prefix| prefix.ends_with("::"))
}

fn slice_matching_decl_body(
    source: &str,
    extracted: &FileExtraction,
    base_symbol: &str,
    counterpart_start_line: usize,
) -> Option<String> {
    let unit = extracted
        .units
        .iter()
        .find(|u| {
            matches!(u.kind, UnitKind::Function | UnitKind::Method)
                && u.start_line == counterpart_start_line
                && symbol_matches_qualified(base_symbol, &u.symbol_name)
        })
        .or_else(|| {
            extracted.units.iter().find(|u| {
                matches!(u.kind, UnitKind::Function | UnitKind::Method)
                    && u.start_line == counterpart_start_line
            })
        })?;
    slice_lines_bounded(
        source,
        unit.start_line,
        unit.end_line,
        MAX_PROOF_TEMPLATE_BYTES,
    )
}

/// Slice the full verified declaration/proof body for a matched Lean `#statement` or Verus `#spec`.
fn extract_source_proof_template(
    source: &str,
    path: &str,
    counterpart_symbol: &str,
    counterpart_start_line: usize,
) -> Option<String> {
    if let Some(base_symbol) = counterpart_symbol.strip_suffix("#statement") {
        if SourceLanguage::from_path(path) != Some(SourceLanguage::Lean) {
            return None;
        }
        let extracted = vein_core::lang::lean::extract_lean(source, 1, usize::MAX);
        return slice_matching_decl_body(source, &extracted, base_symbol, counterpart_start_line);
    }

    if let Some(base_symbol) = counterpart_symbol.strip_suffix("#spec") {
        if SourceLanguage::from_path(path) != Some(SourceLanguage::Rust) {
            return None;
        }
        let min1 = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 1,
            min_file_tokens: usize::MAX,
            ..AnalysisConfig::default()
        });
        let extracted = min1.extract_source(source)?;
        return slice_matching_decl_body(source, &extracted, base_symbol, counterpart_start_line);
    }

    None
}

/// Slice 1-based inclusive lines `[start_line..=end_line]` from `source`, bounded to `max_bytes`.
fn slice_lines_bounded(
    source: &str,
    start_line: usize,
    end_line: usize,
    max_bytes: usize,
) -> Option<String> {
    let start_idx = start_line.saturating_sub(1);
    let end_idx = end_line.max(start_line);
    let count = end_idx.saturating_sub(start_idx);
    if count == 0 {
        return None;
    }
    let sliced: String = source
        .lines()
        .skip(start_idx)
        .take(count)
        .collect::<Vec<_>>()
        .join("\n");
    bound_proof_template(&sliced, max_bytes)
}

/// Bound a proof template to at most `max_bytes` UTF-8 bytes without splitting a char.
fn bound_proof_template(raw: &str, max_bytes: usize) -> Option<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || max_bytes == 0 {
        return None;
    }
    Some(bound_utf8_snippet(trimmed, max_bytes))
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::io::Cursor;
    use std::time::{SystemTime, UNIX_EPOCH};

    use super::*;
    use crate::walk::{WalkOptions, walk_rs_files};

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

    /// Call a tool on `server` and return `(isError, parsed-or-raw text payload)`.
    fn call_on(server: &mut McpServer, name: &str, arguments: Value) -> (bool, Value) {
        let request = json!({
            "jsonrpc": "2.0", "id": 7, "method": "tools/call",
            "params": { "name": name, "arguments": arguments }
        });
        let line = server
            .handle_line(&request.to_string())
            .expect("request expects a response");
        let response: Value = serde_json::from_str(&line).unwrap();
        assert_eq!(response["id"], 7, "{response}");
        let result = &response["result"];
        let text = result["content"][0]["text"].as_str().unwrap();
        assert_eq!(result["content"][0]["type"], "text");
        let payload = serde_json::from_str(text).unwrap_or_else(|_| Value::String(text.to_owned()));
        (result["isError"].as_bool().unwrap(), payload)
    }

    /// Call a tool on a fresh, stateless server.
    fn call(name: &str, arguments: Value) -> (bool, Value) {
        call_on(&mut McpServer::new(), name, arguments)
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
    fn tools_list_exposes_seven_read_only_schemas() {
        let list = rpc(&json!({"jsonrpc": "2.0", "id": 2, "method": "tools/list"}));
        let tools = list["result"]["tools"].as_array().unwrap();
        let names: Vec<&str> = tools.iter().map(|t| t["name"].as_str().unwrap()).collect();
        assert_eq!(
            names,
            [
                "vein_find_similar",
                "vein_scan_summary",
                "vein_recommend_crate",
                "vein_index_stats",
                "vein_find_algo_equiv",
                "vein_check_semantic_drift",
                "vein_check_rust_nickel_drift",
                "vein_preflight",
            ]
        );
        for tool in tools {
            assert_eq!(tool["inputSchema"]["type"], "object");
            assert_eq!(tool["annotations"]["readOnlyHint"], true);
        }
        assert_eq!(tools[0]["inputSchema"]["required"], json!(["snippet"]));
        let find_props = tools[0]["inputSchema"]["properties"].as_object().unwrap();
        assert!(find_props.contains_key("fleet_index"), "{find_props:?}");
        for idx in [0, 1] {
            let props = tools[idx]["inputSchema"]["properties"].as_object().unwrap();
            assert!(props.contains_key("include_deps"), "{props:?}");
            assert!(props.contains_key("include_private_deps"), "{props:?}");
            assert!(props.contains_key("offline"), "{props:?}");
        }
        assert_eq!(tools[4]["inputSchema"]["required"], json!(["repos"]));
        let algo_props = tools[4]["inputSchema"]["properties"].as_object().unwrap();
        for key in [
            "repos",
            "min_nodes",
            "include_tests",
            "exclude",
            "max_matches",
        ] {
            assert!(
                algo_props.contains_key(key),
                "missing {key}: {algo_props:?}"
            );
        }
        assert_eq!(tools[5]["inputSchema"]["required"], json!(["repos"]));
        let drift_props = tools[5]["inputSchema"]["properties"].as_object().unwrap();
        for key in [
            "repos",
            "min_nodes",
            "min_similarity",
            "verify_lean",
            "exclude",
            "max_findings",
        ] {
            assert!(
                drift_props.contains_key(key),
                "missing {key}: {drift_props:?}"
            );
        }
        assert_eq!(tools[6]["inputSchema"]["required"], json!(["repos"]));
        let rn_props = tools[6]["inputSchema"]["properties"].as_object().unwrap();
        for key in ["repos", "min_nodes", "max_findings", "verify_lean"] {
            assert!(rn_props.contains_key(key), "missing {key}: {rn_props:?}");
        }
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
        let (is_error, message) = call("vein_index_stats", json!({"clear": "yes"}));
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

    /// Backdate `rel` so its stamp is outside the racy window and trusted unread.
    fn backdate(repo: &TempDir, rel: &str, seconds_ago: u64) {
        let file = fs::File::options()
            .write(true)
            .open(repo.0.join(rel))
            .unwrap();
        file.set_modified(SystemTime::now() - Duration::from_secs(seconds_ago))
            .unwrap();
    }

    fn counts(payload: &Value) -> (u64, u64) {
        (
            payload["index_cache_hits"].as_u64().unwrap(),
            payload["index_reparsed_files"].as_u64().unwrap(),
        )
    }

    #[test]
    fn stateful_index_reuses_unchanged_files_and_tracks_edits_and_deletes() {
        let repo = TempDir::new("stateful");
        repo.write("src/lib.rs", FN_ALPHA);
        repo.write("src/other.rs", "pub fn hello() -> u8 { 1 }\n");
        repo.write("src/gone.rs", "pub fn gone() -> u8 { 2 }\n");
        for rel in ["src/lib.rs", "src/other.rs", "src/gone.rs"] {
            backdate(&repo, rel, 3600);
        }
        let mut server = McpServer::new();
        let args = json!({"snippet": SNIPPET, "repos": [repo.path_str("")]});
        let find = |server: &mut McpServer| {
            let (is_error, payload) = call_on(server, "vein_find_similar", args.clone());
            assert!(!is_error, "{payload}");
            assert_eq!(payload["result_count"], 1, "{payload}");
            assert_eq!(payload["results"][0]["counterpart_symbol"], "verify_digest");
            assert!(payload["elapsed_ms"].as_f64().unwrap() >= 0.0);
            payload
        };

        let cold = find(&mut server);
        assert_eq!(counts(&cold), (0, 3));
        assert_eq!(cold["files_scanned"], 3);
        // Only the file sharing shingles with the snippet reaches the candidate check.
        assert_eq!(cold["corpus_files_checked"], 1);

        // Unchanged stamps are trusted without reading: an unreadable file still hits.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let other = repo.0.join("src/other.rs");
            fs::set_permissions(&other, fs::Permissions::from_mode(0o000)).unwrap();
            let readable = fs::read(&other).is_ok(); // root ignores permissions
            let warm = find(&mut server);
            fs::set_permissions(&other, fs::Permissions::from_mode(0o644)).unwrap();
            assert_eq!(counts(&warm), (3, 0), "readable={readable}");
        }
        let warm = find(&mut server);
        assert_eq!(counts(&warm), (3, 0));

        // A touch without a content change re-hashes but does not re-extract.
        backdate(&repo, "src/lib.rs", 1800);
        assert_eq!(counts(&find(&mut server)), (3, 0));

        // An edit re-extracts exactly that file.
        repo.write("src/other.rs", "pub fn hello() -> u16 { 300 }\n");
        backdate(&repo, "src/other.rs", 900);
        assert_eq!(counts(&find(&mut server)), (2, 1));

        // A deleted file is pruned from results and from the index.
        fs::remove_file(repo.0.join("src/gone.rs")).unwrap();
        let after_delete = find(&mut server);
        assert_eq!(counts(&after_delete), (2, 0));
        assert_eq!(after_delete["files_scanned"], 2);

        // The scan summary derives its own extraction once, then reuses it.
        let scan_args = json!({"repos": [repo.path_str("")]});
        let (_, scan) = call_on(&mut server, "vein_scan_summary", scan_args.clone());
        assert_eq!(counts(&scan), (0, 2), "{scan}");
        let (_, scan) = call_on(&mut server, "vein_scan_summary", scan_args);
        assert_eq!(counts(&scan), (2, 0), "{scan}");
        assert_eq!(scan["files_indexed"], 2);

        let (_, stats) = call_on(&mut server, "vein_index_stats", json!({}));
        let find_calls_hits = if cfg!(unix) { 3 } else { 0 };
        assert_eq!(stats["cached_repos"], 1, "{stats}");
        assert_eq!(stats["cached_files"], 2, "{stats}");
        assert_eq!(
            stats["total_hits"],
            find_calls_hits + 3 + 3 + 2 + 2 + 2,
            "{stats}"
        );
        assert_eq!(stats["total_misses"], 3 + 1 + 2, "{stats}");
        assert_eq!(stats["cleared"], false);

        let (_, cleared) = call_on(&mut server, "vein_index_stats", json!({"clear": true}));
        assert_eq!(cleared["cleared"], true);
        assert_eq!(cleared["cached_repos"], 0);
        assert_eq!(cleared["cached_files"], 0);
        assert_eq!(cleared["total_hits"], 0);
        assert_eq!(cleared["total_misses"], 0);
        assert_eq!(counts(&find(&mut server)), (0, 2));
    }

    #[test]
    fn recently_modified_files_are_rehashed_until_their_stamp_settles() {
        let repo = TempDir::new("racy");
        repo.write("src/lib.rs", FN_ALPHA);
        let mut server = McpServer::new();
        let args = json!({"snippet": SNIPPET, "repos": [repo.path_str("")]});
        let (_, first) = call_on(&mut server, "vein_find_similar", args.clone());
        assert_eq!(counts(&first), (0, 1));
        // Same length, same (racy) mtime tick: only the content hash can tell.
        repo.write("src/lib.rs", &FN_ALPHA.replace("31", "37"));
        let (_, second) = call_on(&mut server, "vein_find_similar", args);
        assert_eq!(counts(&second), (0, 1), "{second}");
        assert_eq!(
            second["results"][0]["rule_id"], "vein/literal-clone",
            "{second}"
        );
    }

    #[test]
    fn prefiltered_corpus_matches_the_full_candidate_check() {
        let root = TempDir::new("prefilter");
        let near = FN_ALPHA.replace("verify_digest", "near_digest").replace(
            "    if expected_hex.is_empty() {\n        return Err(\"empty\".to_owned());\n    }\n",
            "",
        );
        root.write("alpha/src/lib.rs", FN_ALPHA);
        root.write("alpha/src/near.rs", &near);
        root.write(
            "beta/src/types.rs",
            "pub struct WireJob { pub id: String, pub retries: u32 }\npub fn unrelated(name: &str) -> String { let mut out = String::new(); out.push_str(name); out }\n",
        );
        root.write(
            "beta/src/lit.rs",
            &FN_ALPHA
                .replace("\"empty\"", "\"none\"")
                .replace("verify_digest", "lit_digest"),
        );
        root.write("beta/src/broken.rs", "fn (");
        root.write(
            "beta/src/render.rs",
            "pub fn render(name: &str) -> String {\n    let mut out = String::new();\n    out.push_str(\"hello \");\n    out.push_str(name);\n    out\n}\n",
        );
        let repos = [root.path_str("alpha"), root.path_str("beta")];
        let snippet = format!("{SNIPPET}\npub struct Job {{ pub id: String, pub retries: u32 }}\n");
        for min_tokens in [5, 20, 45] {
            let (is_error, payload) = call(
                "vein_find_similar",
                json!({"snippet": snippet, "repos": repos, "min_tokens": min_tokens, "max_results": 200}),
            );
            assert!(!is_error, "{payload}");

            let defaults = AnalysisConfig::default();
            let config = OctetSeamCheckConfig {
                analysis: AnalysisConfig {
                    min_fn_tokens: min_tokens,
                    min_file_tokens: usize::MAX,
                    min_shared_shingles: defaults
                        .min_shared_shingles
                        .min(min_tokens.saturating_sub(4).max(1)),
                    max_matches: 200,
                    cross_repo: CrossRepoPolicy::CrossRepoOnly,
                    ..defaults
                },
                include_type_shapes: true,
                ..OctetSeamCheckConfig::default()
            };
            let mut corpus = Vec::new();
            for dir in &repos {
                let dir = PathBuf::from(dir);
                for file in walk_rs_files(&dir, &WalkOptions::default()).unwrap() {
                    corpus.push((resolve_repo_name(&dir), file.rel_path, file.source));
                }
            }
            let full = check_candidate_against_corpus(
                SNIPPET_REPO,
                SNIPPET_PATH,
                &snippet,
                &corpus,
                &config,
            );
            assert!(!full.is_empty());
            assert_eq!(payload["results"], json!(full), "min_tokens {min_tokens}");
            assert!(
                payload["corpus_files_checked"].as_u64().unwrap() < corpus.len() as u64,
                "{payload}"
            );
        }
    }

    #[test]
    fn index_walk_matches_the_scan_walker() {
        let root = TempDir::new("walk");
        for rel in [
            "src/lib.rs",
            "src/nested/mod.rs",
            "tests/t.rs",
            "benches/b.rs",
            "target/debug/gen.rs",
            "vendor-x/v.rs",
            "result-1/r.rs",
            ".hidden/h.rs",
            "ignored/i.rs",
            "src/notes.txt",
            "Cargo.toml",
            "crates/a/Cargo.toml",
        ] {
            root.write(rel, "pub fn f() {}\n");
        }
        root.write(".gitignore", "ignored/\n");
        #[cfg(unix)]
        std::os::unix::fs::symlink(root.0.join("src/lib.rs"), root.0.join("src/link.rs")).unwrap();
        for include_tests in [false, true] {
            let opts = WalkOptions {
                include_tests,
                excludes: Vec::new(),
            };
            let expected: Vec<String> = walk_rs_files(&root.0, &opts)
                .unwrap()
                .into_iter()
                .map(|f| f.rel_path)
                .collect();
            let actual: Vec<String> = walk_paths(&root.0, include_tests, is_rs_file)
                .unwrap()
                .into_iter()
                .map(|(rel, _)| rel)
                .collect();
            assert_eq!(actual, expected, "include_tests={include_tests}");
        }
        let manifests: Vec<String> = walk_paths(&root.0, false, is_cargo_manifest)
            .unwrap()
            .into_iter()
            .map(|(rel, _)| rel)
            .collect();
        let expected: Vec<String> =
            crate::walk::walk_cargo_manifests(&root.0, &WalkOptions::default())
                .unwrap()
                .into_iter()
                .map(|(rel, _)| rel)
                .collect();
        assert_eq!(manifests, expected);
    }

    #[test]
    fn eviction_drops_least_recently_used_repos_first() {
        let mut state = McpServerState::default();
        for i in 0..(MAX_INDEXED_REPOS as u64 + 3) {
            let repo = IndexedRepo {
                last_used: 1000 - i,
                ..IndexedRepo::default()
            };
            state.repos.insert(PathBuf::from(format!("/r{i:03}")), repo);
        }
        state.enforce_bounds();
        assert_eq!(state.repos.len(), MAX_INDEXED_REPOS);
        // The three highest indices were used least recently.
        for i in 0..MAX_INDEXED_REPOS as u64 {
            assert!(
                state
                    .repos
                    .contains_key(&PathBuf::from(format!("/r{i:03}")))
            );
        }

        let mut state = McpServerState::default();
        for (i, files) in [
            (1u64, MAX_INDEXED_FILES / 2 + 1),
            (2, MAX_INDEXED_FILES / 2),
        ] {
            let mut repo = IndexedRepo {
                last_used: i,
                ..IndexedRepo::default()
            };
            for n in 0..files {
                repo.manifests.insert(
                    format!("{n}/Cargo.toml"),
                    CachedText {
                        stamp: FileStamp {
                            mtime_secs: 0,
                            mtime_nanos: 0,
                            byte_len: 0,
                        },
                        racy: false,
                        blake3: [0; 32],
                        text: String::new(),
                        derived: (),
                    },
                );
            }
            state.repos.insert(PathBuf::from(format!("/f{i}")), repo);
        }
        state.enforce_bounds();
        let kept: Vec<&PathBuf> = state.repos.keys().collect();
        assert_eq!(kept, [&PathBuf::from("/f2")]);
    }

    #[test]
    fn stateful_manifest_index_serves_repeat_recommendations() {
        let root = TempDir::new("ws-state");
        root.write("Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
        root.write(
            "crates/core/Cargo.toml",
            "[package]\nname = \"core\"\nversion = \"0.1.0\"\n",
        );
        for name in ["api", "cli"] {
            root.write(
                &format!("crates/{name}/Cargo.toml"),
                &format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n"),
            );
        }
        let mut server = McpServer::new();
        let args = json!({
            "repo_root": root.path_str(""),
            "left_path": "crates/api/src/lib.rs",
            "right_path": "crates/cli/src/lib.rs"
        });
        let (_, before) = call_on(&mut server, "vein_recommend_crate", args.clone());
        assert_eq!(before["manifests_scanned"], 4);
        assert_ne!(before["recommendation"]["target_crate"], "core", "{before}");

        // Both crates gain a dependency on `core`; the cached manifests must refresh.
        for name in ["api", "cli"] {
            root.write(
                &format!("crates/{name}/Cargo.toml"),
                &format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n\n[dependencies]\ncore = {{ path = \"../core\" }}\n"),
            );
        }
        let (_, after) = call_on(&mut server, "vein_recommend_crate", args);
        assert_eq!(after["recommendation"]["target_crate"], "core", "{after}");
        let (_, stats) = call_on(&mut server, "vein_index_stats", json!({}));
        assert_eq!(stats["cached_manifests"], 4);
    }

    #[cfg(unix)]
    #[test]
    fn symlink_alias_repo_is_deduplicated_and_does_not_inflate_cache_hits() {
        let root = TempDir::new("symlink-alias");
        let real = root.0.join("real");
        fs::create_dir_all(real.join("src")).unwrap();
        fs::write(real.join("src/lib.rs"), FN_ALPHA).unwrap();
        let alias = root.0.join("alias");
        std::os::unix::fs::symlink(&real, &alias).unwrap();

        let repos = json!([
            real.to_string_lossy().into_owned(),
            alias.to_string_lossy().into_owned()
        ]);
        let mut server = McpServer::new();
        let (err, similar) = call_on(
            &mut server,
            "vein_find_similar",
            json!({ "snippet": SNIPPET, "repos": repos, "min_tokens": 15 }),
        );
        assert!(!err, "{similar}");
        assert_eq!(similar["files_scanned"], 1, "{similar}");
        assert_eq!(similar["index_reparsed_files"], 1, "{similar}");
        assert_eq!(similar["index_cache_hits"], 0, "{similar}");

        let (err, summary) = call_on(&mut server, "vein_scan_summary", json!({ "repos": repos }));
        assert!(!err, "{summary}");
        assert_eq!(summary["files_indexed"], 1, "{summary}");
        assert_eq!(summary["match_count"], 0, "{summary}");
        assert_eq!(summary["index_reparsed_files"], 1, "{summary}");
        assert_eq!(summary["index_cache_hits"], 0, "{summary}");
    }

    const FN_BETA: &str = concat!(
        "pub fn dep_only_algo(values: &[u64], salt: u64) -> Result<u64, String> {\n",
        "    if values.is_empty() {\n",
        "        return Err(\"empty input\".to_owned());\n",
        "    }\n",
        "    let mut state = salt ^ 0x9e37_79b9_7f4a_7c15;\n",
        "    for (idx, v) in values.iter().enumerate() {\n",
        "        state = state.rotate_left(7).wrapping_add(*v).wrapping_add(idx as u64);\n",
        "    }\n",
        "    Ok(state ^ (values.len() as u64))\n",
        "}\n",
    );

    const FN_GAMMA_PUB: &str = concat!(
        "pub fn app_gamma_format(prefix: &str, mode: u8, flag: bool) -> String {\n",
        "    let mut out = String::with_capacity(prefix.len() + 16);\n",
        "    out.push_str(prefix);\n",
        "    match mode {\n",
        "        0 => out.push_str(\":zero\"),\n",
        "        1 => out.push_str(\":one\"),\n",
        "        2 => out.push_str(\":two\"),\n",
        "        _ => out.push_str(\":other\"),\n",
        "    }\n",
        "    if flag {\n",
        "        out.push_str(\"!strict\");\n",
        "    } else {\n",
        "        out.push_str(\"?lax\");\n",
        "    }\n",
        "    out\n",
        "}\n",
    );

    fn generate_lockfile(repo_dir: &Path) {
        let cargo = std::env::var_os("CARGO")
            .filter(|v| !v.is_empty())
            .unwrap_or_else(|| std::ffi::OsString::from("cargo"));
        let output = std::process::Command::new(cargo)
            .args(["generate-lockfile", "--offline", "--manifest-path"])
            .arg(repo_dir.join("Cargo.toml"))
            .current_dir(repo_dir)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "cargo generate-lockfile failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    #[test]
    fn mcp_deps_find_similar_scan_summary_cache_isolation_and_readonly_lockfile() {
        let root = TempDir::new("deps-e2e");

        // Direct path dependency 1: has a public fn matching SNIPPET, a private fn ALSO
        // matching SNIPPET (in the same file!), a private fn matching FN_GAMMA_PUB, a
        // public dep-only fn shared with ext_lib2, and a nested Cargo subcrate that MUST
        // be skipped when walking this dependency root.
        let ext_lib = root.0.join("ext_lib");
        let priv_snippet_dup = FN_ALPHA.replacen("pub fn verify_digest", "fn secret_digest", 1);
        let priv_gamma_dup = FN_GAMMA_PUB.replacen("pub fn app_gamma_format", "fn secret_gamma", 1);
        root.write(
            "ext_lib/Cargo.toml",
            "[package]\nname = \"ext_lib\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        root.write(
            "ext_lib/src/lib.rs",
            &format!("{FN_ALPHA}\n{priv_snippet_dup}\n{FN_BETA}\n"),
        );
        root.write("ext_lib/src/internal.rs", &priv_gamma_dup);
        // Nested crate inside ext_lib checkout: must be skipped!
        root.write(
            "ext_lib/nested_crate/Cargo.toml",
            "[package]\nname = \"nested_crate\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        root.write(
            "ext_lib/nested_crate/src/lib.rs",
            &FN_ALPHA.replacen("verify_digest", "nested_crate_digest", 1),
        );

        // Direct path dependency 2: duplicates FN_BETA from ext_lib (dep-vs-dep noise).
        let ext_lib2 = root.0.join("ext_lib2");
        root.write(
            "ext_lib2/Cargo.toml",
            "[package]\nname = \"ext_lib2\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        root.write(
            "ext_lib2/src/lib.rs",
            &FN_BETA.replacen("dep_only_algo", "dep_only_algo_v2", 1),
        );

        // First-party repo depending on both ext_lib and ext_lib2.
        let app = root.0.join("app");
        root.write(
            "app/Cargo.toml",
            &format!(
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\next_lib = {{ path = \"{}\" }}\next_lib2 = {{ path = \"{}\" }}\n",
                ext_lib.display(),
                ext_lib2.display(),
            ),
        );
        root.write("app/src/lib.rs", &format!("{SNIPPET}\n{FN_GAMMA_PUB}\n"));
        generate_lockfile(&app);
        let lock_before = fs::read(app.join("Cargo.lock")).unwrap();

        // Backdate dep files so warm-cache hits don't re-read.
        for rel in [
            "app/src/lib.rs",
            "ext_lib/src/lib.rs",
            "ext_lib/src/internal.rs",
            "ext_lib2/src/lib.rs",
        ] {
            backdate(&root, rel, 3600);
        }

        let mut server = McpServer::new();

        // 1) vein_find_similar with include_deps: "direct" (default include_private_deps = false):
        //    finds `verify_digest` in `dep:cargo:ext_lib@0.1.0`, ignores `secret_digest` in the
        //    same dep file, and skips `nested_crate_digest` from the nested Cargo crate.
        let (is_error, similar) = call_on(
            &mut server,
            "vein_find_similar",
            json!({
                "snippet": SNIPPET,
                "repos": [root.path_str("app")],
                "include_deps": "direct",
            }),
        );
        assert!(!is_error, "{similar}");
        assert_eq!(similar["deps_scanned"], 2, "{similar}");
        let symbols: Vec<(&str, &str)> = similar["results"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| {
                (
                    r["counterpart_repo"].as_str().unwrap(),
                    r["counterpart_symbol"].as_str().unwrap(),
                )
            })
            .collect();
        assert!(
            symbols.contains(&("dep:cargo:ext_lib@0.1.0", "verify_digest")),
            "{symbols:?}"
        );
        assert!(
            !symbols
                .iter()
                .any(|(_, sym)| *sym == "secret_digest" || *sym == "nested_crate_digest"),
            "{symbols:?}"
        );

        // With `include_private_deps: true`, `secret_digest` IS included (while nested crate stays skipped).
        let (is_error, similar_priv) = call_on(
            &mut server,
            "vein_find_similar",
            json!({
                "snippet": SNIPPET,
                "repos": [root.path_str("app")],
                "include_deps": "direct",
                "include_private_deps": true,
            }),
        );
        assert!(!is_error, "{similar_priv}");
        let priv_symbols: Vec<&str> = similar_priv["results"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| r["counterpart_symbol"].as_str().unwrap())
            .collect();
        assert!(priv_symbols.contains(&"secret_digest"), "{priv_symbols:?}");
        assert!(
            !priv_symbols.contains(&"nested_crate_digest"),
            "{priv_symbols:?}"
        );

        // Private-only dep file (`ext_lib/src/internal.rs`) produces zero matches for FN_GAMMA_PUB
        // when `include_private_deps` is false (not even lazily read!).
        let (is_error, gamma_pub) = call_on(
            &mut server,
            "vein_find_similar",
            json!({
                "snippet": FN_GAMMA_PUB,
                "repos": [root.path_str("app")],
                "include_deps": "direct",
            }),
        );
        assert!(!is_error, "{gamma_pub}");
        let gamma_dep_hits: Vec<&Value> = gamma_pub["results"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|r| r["counterpart_repo"].as_str().unwrap().starts_with("dep:"))
            .collect();
        assert!(gamma_dep_hits.is_empty(), "{gamma_dep_hits:?}");

        // 2) vein_scan_summary with include_deps: "direct": reports `dependency-reuse` cluster
        //    for `app` vs `ext_lib::verify_digest`, ignores `secret_gamma` (private), and
        //    suppresses dep-vs-dep noise (`dep_only_algo` vs `dep_only_algo_v2`).
        let (is_error, summary) = call_on(
            &mut server,
            "vein_scan_summary",
            json!({
                "repos": [root.path_str("app")],
                "include_deps": "direct",
            }),
        );
        assert!(!is_error, "{summary}");
        assert_eq!(summary["deps_scanned"], 2, "{summary}");
        let clusters = summary["seam_clusters"].as_array().unwrap();
        let fn_clusters: Vec<&Value> = clusters
            .iter()
            .filter(|c| c["kind"] == "function")
            .collect();
        assert_eq!(fn_clusters.len(), 1, "{summary}");
        let cluster = fn_clusters[0];
        assert_eq!(cluster["category"], "dependency-reuse", "{cluster}");
        assert_eq!(cluster["members"][0]["repo"], "app", "{cluster}");
        assert_eq!(
            cluster["members"][1]["repo"], "dep:cargo:ext_lib@0.1.0",
            "{cluster}"
        );
        assert_eq!(
            cluster["members"][1]["symbol"], "verify_digest",
            "{cluster}"
        );
        // Every cluster must involve first-party `app` and NEVER dep-vs-dep (`ext_lib2`) or private dep fns.
        for c in clusters {
            assert_eq!(c["category"], "dependency-reuse", "{c}");
            assert_eq!(c["members"][0]["repo"], "app", "{c}");
            for member in c["members"].as_array().unwrap() {
                let repo = member["repo"].as_str().unwrap();
                let sym = member["symbol"].as_str().unwrap();
                assert_ne!(repo, "dep:cargo:ext_lib2@0.1.0", "{c}");
                assert_ne!(sym, "secret_digest", "{c}");
                assert_ne!(sym, "secret_gamma", "{c}");
                assert_ne!(sym, "dep_only_algo", "{c}");
            }
        }

        // 3) Verify `McpServerState.repos` is NOT polluted by deps, `DepIndexCache` holds the
        //    deps separately, and `clear: true` drops both caches cleanly.
        assert_eq!(server.index.repos.len(), 1);
        assert_eq!(server.index.dep_cache.package_count(), 2);
        let (is_error, stats) = call_on(&mut server, "vein_index_stats", json!({}));
        assert!(!is_error, "{stats}");
        assert_eq!(stats["cached_repos"], 1, "{stats}");
        assert_eq!(stats["cached_dep_packages"], 2, "{stats}");
        assert_eq!(stats["cached_dep_files"], 3, "{stats}");

        let (is_error, cleared) = call_on(&mut server, "vein_index_stats", json!({"clear": true}));
        assert!(!is_error, "{cleared}");
        assert_eq!(cleared["cached_repos"], 0, "{cleared}");
        assert_eq!(cleared["cached_dep_packages"], 0, "{cleared}");
        assert_eq!(cleared["cached_dep_files"], 0, "{cleared}");

        // 4) Existing Cargo.lock was NEVER modified by MCP.
        assert_eq!(fs::read(app.join("Cargo.lock")).unwrap(), lock_before);
    }

    #[test]
    fn mcp_never_creates_cargo_lock_and_falls_back_to_build_plan_json() {
        let root = TempDir::new("deps-readonly-lock");
        let ext_lib = root.0.join("ext_lib");
        root.write(
            "ext_lib/Cargo.toml",
            "[package]\nname = \"ext_lib\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        root.write("ext_lib/src/lib.rs", FN_ALPHA);

        let app = root.0.join("unlocked_app");
        root.write(
            "unlocked_app/Cargo.toml",
            &format!(
                "[package]\nname = \"unlocked_app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\next_lib = {{ path = \"{}\" }}\n",
                ext_lib.display()
            ),
        );
        root.write("unlocked_app/src/lib.rs", SNIPPET);
        assert!(!app.join("Cargo.lock").exists());

        // Without Cargo.lock (and without build-plan.json), neither offline:true nor offline:false
        // may create Cargo.lock.
        let mut server = McpServer::new();
        for offline in [true, false] {
            let (is_error, payload) = call_on(
                &mut server,
                "vein_find_similar",
                json!({
                    "snippet": SNIPPET,
                    "repos": [root.path_str("unlocked_app")],
                    "include_deps": "direct",
                    "offline": offline,
                }),
            );
            assert!(!is_error, "{payload}");
            assert!(
                !app.join("Cargo.lock").exists(),
                "MCP must never create Cargo.lock (offline={offline})"
            );
        }

        // With a checked-in unit2nix v2 `build-plan.json` (still no Cargo.lock!), MCP
        // resolves `ext_lib` cleanly without touching or creating Cargo.lock.
        let plan_json = format!(
            r#"{{
              "version": 2,
              "workspaceMembers": {{ "unlocked_app": "app-id" }},
              "crates": {{
                "app-id": {{
                  "crateName": "unlocked_app",
                  "version": "0.1.0",
                  "source": {{ "type": "local", "path": "." }},
                  "dependencies": [
                    {{ "packageId": "ext-id", "externCrateName": "ext_lib" }}
                  ]
                }},
                "ext-id": {{
                  "crateName": "ext_lib",
                  "version": "0.1.0",
                  "source": {{ "type": "local", "path": "{}" }},
                  "dependencies": []
                }}
              }}
            }}"#,
            ext_lib.display()
        );
        root.write("unlocked_app/build-plan.json", &plan_json);

        let (is_error, summary) = call_on(
            &mut server,
            "vein_scan_summary",
            json!({
                "repos": [root.path_str("unlocked_app")],
                "include_deps": "direct",
            }),
        );
        assert!(!is_error, "{summary}");
        assert!(!app.join("Cargo.lock").exists());
        assert_eq!(summary["deps_scanned"], 1, "{summary}");
        assert_eq!(summary["seam_cluster_count"], 1, "{summary}");
        assert_eq!(
            summary["seam_clusters"][0]["category"], "dependency-reuse",
            "{summary}"
        );
    }

    #[test]
    fn dep_cache_eviction_is_bounded_independently_of_first_party_repos() {
        let mut state = McpServerState::default();
        state.repos.insert(
            PathBuf::from("/first-party"),
            IndexedRepo {
                last_used: 1,
                ..IndexedRepo::default()
            },
        );
        for i in 0..(MAX_DEP_PACKAGES as u64 + 5) {
            state.dep_cache.packages.insert(
                (PathBuf::from(format!("/dep/{i:04}")), format!("k{i}")),
                CachedDepPackage {
                    last_used: 1000 - i,
                    files: BTreeMap::new(),
                },
            );
        }
        state.enforce_bounds();
        // First-party repo is untouched; dep cache is capped at MAX_DEP_PACKAGES with LRU evicted.
        assert_eq!(state.repos.len(), 1);
        assert!(state.repos.contains_key(&PathBuf::from("/first-party")));
        assert_eq!(state.dep_cache.package_count(), MAX_DEP_PACKAGES);
        for i in 0..MAX_DEP_PACKAGES as u64 {
            assert!(
                state
                    .dep_cache
                    .packages
                    .contains_key(&(PathBuf::from(format!("/dep/{i:04}")), format!("k{i}")))
            );
        }

        // Invalid `include_deps` value is rejected cleanly.
        let (is_error, msg) = call(
            "vein_scan_summary",
            json!({"repos": ["/tmp"], "include_deps": "everything"}),
        );
        assert!(is_error);
        assert!(
            msg.as_str().unwrap().contains("unknown dependency mode"),
            "{msg}"
        );
    }

    #[test]
    fn fleet_index_matches_reflects_truncation_ambient_missing_and_clock_step_back() {
        use vein_core::fleet_index::LeafCrateInput;

        let root = TempDir::new("fleet-index-p2");
        let repo_dir = root.0.join("app");
        root.write("app/src/lib.rs", FN_ALPHA);

        let leaf_a = LeafCrateInput {
            crate_name: "leaf_a".to_owned(),
            package_name: "leaf-a".to_owned(),
            repo: "leaf-a".to_owned(),
            files: vec![("src/lib.rs".to_owned(), FN_ALPHA.to_owned())],
        };
        let leaf_b = LeafCrateInput {
            crate_name: "leaf_b".to_owned(),
            package_name: "leaf-b".to_owned(),
            repo: "leaf-b".to_owned(),
            files: vec![(
                "src/lib.rs".to_owned(),
                FN_ALPHA.replacen("verify_digest", "verify_digest_b", 1),
            )],
        };
        let index = FleetLeafIndex::build(&[leaf_a, leaf_b], &AnalysisConfig::default());
        let index_path = root.0.join("fleet-index.json");
        fs::write(&index_path, index.to_json_bytes().unwrap()).unwrap();

        // 1. `fleet_index_matches` must report the post-truncation count (capped by `max_results`).
        //    Pass a snippet with two functions that both match the fleet index so `fleet_diagnostics`
        //    has 2 entries before truncation, then truncate to `max_results: 1`.
        let two_fn_snippet = format!(
            "{}\n{}",
            SNIPPET,
            SNIPPET.replacen("check_hash", "check_hash_second", 1)
        );
        let mut server = McpServer::new();
        let (is_error, truncated) = call_on(
            &mut server,
            "vein_find_similar",
            json!({
                "snippet": two_fn_snippet,
                "fleet_index": index_path.to_string_lossy().into_owned(),
                "max_results": 1,
                "min_tokens": 10,
            }),
        );
        assert!(!is_error, "{truncated}");
        assert_eq!(truncated["result_count"], 1, "{truncated}");
        assert_eq!(truncated["fleet_index_matches"], 1, "{truncated}");

        // 2. Missing ambient `VEIN_FLEET_INDEX` with `repos` warns and continues with `repos`.
        let missing_path = root.0.join("does-not-exist.json");
        let repos_only_args: Args = serde_json::from_value(json!({
            "snippet": SNIPPET,
            "repos": [repo_dir.to_string_lossy().into_owned()],
            "min_tokens": 15,
        }))
        .unwrap();
        let res = server
            .find_similar_with_ambient_index(&repos_only_args, Some(missing_path.clone()))
            .expect("missing ambient VEIN_FLEET_INDEX must fall back to repos");
        assert_eq!(res["fleet_index_matches"], 0, "{res}");
        assert_eq!(res["result_count"], 1, "{res}");

        // Missing ambient `VEIN_FLEET_INDEX` WITHOUT `repos` still errors.
        let no_repos_args: Args = serde_json::from_value(json!({
            "snippet": SNIPPET,
            "min_tokens": 15,
        }))
        .unwrap();
        let err = server
            .find_similar_with_ambient_index(&no_repos_args, Some(missing_path.clone()))
            .expect_err("missing ambient VEIN_FLEET_INDEX without repos must fail");
        assert!(err.contains("failed to locate fleet index"), "{err}");

        // Explicit missing `fleet_index` WITH `repos` still errors.
        let explicit_missing_args: Args = serde_json::from_value(json!({
            "snippet": SNIPPET,
            "repos": [repo_dir.to_string_lossy().into_owned()],
            "fleet_index": missing_path.to_string_lossy().into_owned(),
            "min_tokens": 15,
        }))
        .unwrap();
        let err = server
            .find_similar_with_ambient_index(&explicit_missing_args, None)
            .expect_err("explicit missing fleet_index must fail even when repos are given");
        assert!(err.contains("failed to locate fleet index"), "{err}");

        // 3. `load_fleet_index_at` reloads on clock step-back (`racy == true` when `cached.racy == false`).
        let mut state = McpServerState::default();
        let far_future = SystemTime::now() + Duration::from_secs(3600);
        let first = state
            .load_fleet_index_at(&index_path, far_future)
            .map_err(FleetIndexLoadError::into_message)
            .unwrap();
        assert_eq!(first.crates.len(), 2);
        assert!(!state.fleet_index.as_ref().unwrap().racy);

        // Overwrite with a different index of the SAME byte length or backdated, then simulate
        // clock step-back so `now < mtime` makes `racy == true` even if stamp matched.
        let empty_index = FleetLeafIndex::build(&[], &AnalysisConfig::default());
        fs::write(&index_path, empty_index.to_json_bytes().unwrap()).unwrap();
        // Force cached stamp to equal the new file's stamp while `cached.racy == false`
        // so ONLY `|| racy` triggers a reload when `now` steps backward before mtime.
        let new_meta = fs::metadata(&index_path).unwrap();
        let (new_stamp, _) = stamp_of(&new_meta, far_future);
        if let Some(cached) = state.fleet_index.as_mut() {
            cached.stamp = new_stamp;
            cached.racy = false;
        }
        let stepped_back_now = new_meta
            .modified()
            .unwrap()
            .checked_sub(Duration::from_secs(5))
            .unwrap_or(UNIX_EPOCH);
        let reloaded = state
            .load_fleet_index_at(&index_path, stepped_back_now)
            .map_err(FleetIndexLoadError::into_message)
            .unwrap();
        assert!(
            reloaded.crates.is_empty(),
            "clock step-back must trigger reload via `cached.racy || racy`"
        );
    }

    #[test]
    fn mcp_find_similar_and_scan_summary_support_lean_language() {
        let dir = TempDir::new("mcp-lean");
        let repo_a = dir.0.join("lean-a");
        let repo_b = dir.0.join("lean-b");
        fs::create_dir_all(repo_a.join("lean")).unwrap();
        fs::create_dir_all(repo_b.join("lean")).unwrap();

        let lean_fn_a = concat!(
            "def scoreAlpha (xs : List Int) (bias : Int) (limit : Int) : Int :=\n",
            "  let acc := xs.foldl (fun s x => if x > limit then s + x * 2 else s - 1) bias\n",
            "  let clamped := if acc > limit then limit else acc\n",
            "  if clamped > 0 then clamped + 1 else bias\n",
        );
        let lean_fn_b = concat!(
            "def scoreBeta (entries : List Int) (offset : Int) (cap : Int) : Int :=\n",
            "  let total := entries.foldl (fun t y => if y > cap then t + y * 2 else t - 1) offset\n",
            "  let bounded := if total > cap then cap else total\n",
            "  if bounded > 0 then bounded + 1 else offset\n",
        );
        fs::write(repo_a.join("lean/Alpha.lean"), lean_fn_a).unwrap();
        fs::write(repo_b.join("lean/Beta.lean"), lean_fn_b).unwrap();

        let mut server = McpServer::new();
        let (is_err, find_res) = call_on(
            &mut server,
            "vein_find_similar",
            json!({
                "snippet": lean_fn_b,
                "language": "lean",
                "repos": [repo_a.to_string_lossy().into_owned()],
                "min_tokens": 10,
            }),
        );
        assert!(!is_err, "vein_find_similar lean failed: {find_res}");
        assert!(
            find_res["result_count"].as_u64().unwrap_or(0) >= 1,
            "expected Lean match from vein_find_similar: {find_res}"
        );

        let (is_err, summary_res) = call_on(
            &mut server,
            "vein_scan_summary",
            json!({
                "repos": [
                    repo_a.to_string_lossy().into_owned(),
                    repo_b.to_string_lossy().into_owned(),
                ],
                "languages": ["lean"],
            }),
        );
        assert!(!is_err, "vein_scan_summary lean failed: {summary_res}");
        assert!(
            summary_res["match_count"].as_u64().unwrap_or(0) >= 1,
            "expected Lean match from vein_scan_summary: {summary_res}"
        );
    }

    #[test]
    fn find_similar_schema_documents_unit_filter_and_lean_elab_json() {
        let list = rpc(&json!({"jsonrpc": "2.0", "id": 11, "method": "tools/list"}));
        let tools = list["result"]["tools"].as_array().unwrap();
        let find_props = tools[0]["inputSchema"]["properties"].as_object().unwrap();
        assert!(find_props.contains_key("unit_filter"), "{find_props:?}");
        assert_eq!(
            find_props["unit_filter"]["enum"],
            json!(["all", "statement", "proof"])
        );
        assert!(find_props.contains_key("lean_elab_json"), "{find_props:?}");
        assert_eq!(
            find_props["lean_elab_json"]["maxItems"],
            MAX_LEAN_ELAB_JSON_PATHS
        );
    }

    #[test]
    fn find_similar_rejects_invalid_unit_filter_and_lean_elab_json_args() {
        let dir = TempDir::new("bad-filter");
        dir.write(
            "lean/A.lean",
            "theorem t (n : Nat) : n + 0 = n := by omega\n",
        );

        let (is_err, msg) = call(
            "vein_find_similar",
            json!({
                "snippet": "theorem g (n : Nat) : n + 0 = n := by sorry",
                "language": "lean",
                "unit_filter": "tactics",
                "repos": [dir.path_str("")],
            }),
        );
        assert!(is_err, "{msg}");
        assert!(
            msg.as_str().unwrap().contains("unknown `unit_filter`"),
            "{msg}"
        );

        let (is_err, msg) = call(
            "vein_find_similar",
            json!({
                "snippet": "theorem g (n : Nat) : n + 0 = n := by sorry",
                "language": "lean",
                "unit_filter": 42,
                "repos": [dir.path_str("")],
            }),
        );
        assert!(is_err, "{msg}");
        assert!(
            msg.as_str()
                .unwrap()
                .contains("`unit_filter` must be a string"),
            "{msg}"
        );

        let (is_err, msg) = call(
            "vein_find_similar",
            json!({
                "snippet": "(forall Nat (app P #0))",
                "language": "lean",
                "lean_elab_json": [],
            }),
        );
        assert!(is_err, "{msg}");
        assert!(
            msg.as_str()
                .unwrap()
                .contains("`lean_elab_json` must list 1 to"),
            "{msg}"
        );

        let too_many: Vec<String> = (0..=MAX_LEAN_ELAB_JSON_PATHS)
            .map(|i| format!("/tmp/elab_{i}.json"))
            .collect();
        let (is_err, msg) = call(
            "vein_find_similar",
            json!({
                "snippet": "(forall Nat (app P #0))",
                "language": "lean",
                "lean_elab_json": too_many,
            }),
        );
        assert!(is_err, "{msg}");
        assert!(
            msg.as_str()
                .unwrap()
                .contains("`lean_elab_json` must list 1 to"),
            "{msg}"
        );
    }

    #[test]
    fn find_similar_lean_statement_and_proof_filters_attach_verified_proof_template() {
        let dir = TempDir::new("lean-filters");
        let verified_thm = concat!(
            "theorem add_zero_verified (x : Nat) : x + 0 = x := by\n",
            "  induction x with\n",
            "  | zero => rfl\n",
            "  | succ k ih =>\n",
            "    rw [Nat.succ_add]\n",
            "    rw [ih]\n",
            "\n",
            "theorem unrelated_mul (a : Nat) : a * 1 = a := by\n",
            "  omega\n",
        );
        dir.write("lean/Arith.lean", verified_thm);

        let mut server = McpServer::new();

        // 1. Bare theorem with `:= by sorry` + `unit_filter: "statement"` matches ONLY `#statement`
        //    and includes the complete verified `proof_template`.
        let (is_err, res) = call_on(
            &mut server,
            "vein_find_similar",
            json!({
                "snippet": "theorem goal (n : Nat) : n + 0 = n := by sorry",
                "language": "lean",
                "unit_filter": "statement",
                "repos": [dir.path_str("")],
            }),
        );
        assert!(!is_err, "{res}");
        assert_eq!(res["unit_filter"], "statement", "{res}");
        let results = res["results"].as_array().unwrap();
        assert!(!results.is_empty(), "{res}");
        assert!(
            results.iter().all(|r| {
                r["symbol"].as_str().unwrap().ends_with("#statement")
                    && r["counterpart_symbol"]
                        .as_str()
                        .unwrap()
                        .ends_with("#statement")
            }),
            "every result under unit_filter=statement must be a #statement unit: {res}"
        );
        let hit = &results[0];
        assert_eq!(hit["symbol"], "goal#statement", "{hit}");
        assert_eq!(
            hit["counterpart_symbol"], "add_zero_verified#statement",
            "{hit}"
        );
        assert_eq!(hit["rule_id"], "vein/exact-clone", "{hit}");
        assert_eq!(hit["jaccard"], 1.0, "{hit}");
        let template = hit["proof_template"]
            .as_str()
            .expect("expected paired proof_template on Lean #statement match");
        assert!(
            template.contains("theorem add_zero_verified (x : Nat) : x + 0 = x := by"),
            "{template}"
        );
        assert!(template.contains("induction x with"), "{template}");
        assert!(template.contains("rw [ih]"), "{template}");
        assert!(
            !template.contains("unrelated_mul"),
            "proof_template must slice only the matched theorem: {template}"
        );

        // 2. Header-only Lean statement (without `:= by sorry`) also wraps cleanly and matches.
        let (is_err, bare_res) = call_on(
            &mut server,
            "vein_find_similar",
            json!({
                "snippet": "theorem goal_no_body (m : Nat) : m + 0 = m",
                "language": "lean",
                "unit_filter": "statement",
                "repos": [dir.path_str("")],
            }),
        );
        assert!(!is_err, "{bare_res}");
        assert_eq!(
            bare_res["snippet_wrapped_as"], "lean-statement",
            "{bare_res}"
        );
        assert!(
            bare_res["result_count"].as_u64().unwrap() >= 1,
            "{bare_res}"
        );
        assert_eq!(
            bare_res["results"][0]["counterpart_symbol"],
            "add_zero_verified#statement"
        );
        assert!(bare_res["results"][0]["proof_template"].is_string());

        // 3. `unit_filter: "proof"` matches identical proof tactics even with a different statement,
        //    returns ONLY `#proof` units, and omits `proof_template`.
        let proof_query = concat!(
            "theorem other_goal (y : Nat) : y + 1 = Nat.succ y := by\n",
            "  induction y with\n",
            "  | zero => rfl\n",
            "  | succ j ih =>\n",
            "    rw [Nat.succ_add]\n",
            "    rw [ih]\n",
        );
        let (is_err, proof_res) = call_on(
            &mut server,
            "vein_find_similar",
            json!({
                "snippet": proof_query,
                "language": "lean",
                "unit_filter": "proof",
                "repos": [dir.path_str("")],
            }),
        );
        assert!(!is_err, "{proof_res}");
        assert_eq!(proof_res["unit_filter"], "proof", "{proof_res}");
        assert_eq!(proof_res["result_count"], 1, "{proof_res}");
        let phit = &proof_res["results"][0];
        assert_eq!(phit["symbol"], "other_goal#proof", "{phit}");
        assert_eq!(
            phit["counterpart_symbol"], "add_zero_verified#proof",
            "{phit}"
        );
        assert!(
            phit.get("proof_template").is_none(),
            "proof_template is for statement/spec matches: {phit}"
        );
    }

    #[test]
    fn find_similar_verus_spec_and_body_filters_attach_proof_template() {
        let dir = TempDir::new("verus-filters");
        let verus_corpus = concat!(
            "verus! {\n",
            "    pub proof fn lemma_bound(x: nat, lim: nat)\n",
            "        requires x <= lim,\n",
            "        ensures x + 0 <= lim,\n",
            "    {\n",
            "        let y = x + 0;\n",
            "        assert(y == x);\n",
            "        assert(y <= lim);\n",
            "    }\n",
            "}\n",
        );
        dir.write("src/proofs.rs", verus_corpus);

        let spec_query = concat!(
            "verus! {\n",
            "    pub proof fn goal_bound(a: nat, hi: nat)\n",
            "        requires a <= hi,\n",
            "        ensures a + 0 <= hi,\n",
            "    {\n",
            "        admit();\n",
            "    }\n",
            "}\n",
        );
        let (is_err, res) = call(
            "vein_find_similar",
            json!({
                "snippet": spec_query,
                "language": "rust",
                "unit_filter": "statement",
                "repos": [dir.path_str("")],
            }),
        );
        assert!(!is_err, "{res}");
        assert_eq!(res["result_count"], 1, "{res}");
        let hit = &res["results"][0];
        assert_eq!(hit["symbol"], "goal_bound#spec", "{hit}");
        assert_eq!(hit["counterpart_symbol"], "lemma_bound#spec", "{hit}");
        let template = hit["proof_template"]
            .as_str()
            .expect("expected paired proof_template on Verus #spec match");
        assert!(template.contains("pub proof fn lemma_bound"), "{template}");
        assert!(template.contains("assert(y <= lim);"), "{template}");

        let body_query = concat!(
            "verus! {\n",
            "    pub proof fn other_spec(p: nat, q: nat)\n",
            "        requires p < q,\n",
            "        ensures p < q + 1,\n",
            "    {\n",
            "        let z = p + 0;\n",
            "        assert(z == p);\n",
            "        assert(z <= q);\n",
            "    }\n",
            "}\n",
        );
        let (is_err, body_res) = call(
            "vein_find_similar",
            json!({
                "snippet": body_query,
                "language": "rust",
                "unit_filter": "proof",
                "repos": [dir.path_str("")],
            }),
        );
        assert!(!is_err, "{body_res}");
        assert_eq!(body_res["result_count"], 1, "{body_res}");
        assert_eq!(body_res["results"][0]["symbol"], "other_spec#body");
        assert_eq!(
            body_res["results"][0]["counterpart_symbol"],
            "lemma_bound#body"
        );
    }

    #[test]
    fn find_similar_lean_elab_json_without_repos_returns_value_expr_proof_template() {
        let dir = TempDir::new("elab-json");
        let type_sexp = "(forall Nat (app (app (app Eq Nat) (app (app HAdd.hAdd #0) (nat 0))) #0))";
        let proof_sexp = "(lam Nat (app Nat.add_zero #0))";
        let export = json!({
            "schema_version": 1,
            "decls": [
                {
                    "name": "Vermilion.Arith.add_zero",
                    "kind": "theorem",
                    "path": "Vermilion/Arith.lean",
                    "start_line": 12,
                    "end_line": 16,
                    "type_expr": type_sexp,
                    "value_expr": proof_sexp,
                    "is_private": false,
                    "is_test": false
                }
            ]
        });
        dir.write("elab/vermilion_elab.json", &export.to_string());

        let (is_err, res) = call(
            "vein_find_similar",
            json!({
                "snippet": type_sexp,
                "language": "lean",
                "unit_filter": "statement",
                "lean_elab_json": [dir.path_str("elab/vermilion_elab.json")],
            }),
        );
        assert!(!is_err, "{res}");
        assert_eq!(res["snippet_wrapped_as"], "lean-elab-sexp", "{res}");
        assert_eq!(res["lean_elab_files_scanned"], 1, "{res}");
        assert_eq!(res["result_count"], 1, "{res}");
        let hit = &res["results"][0];
        assert_eq!(hit["rule_id"], "vein/exact-clone", "{hit}");
        assert_eq!(hit["symbol"], "__vein_snippet#statement", "{hit}");
        assert_eq!(
            hit["counterpart_symbol"], "Vermilion::Arith::add_zero#statement",
            "{hit}"
        );
        assert_eq!(hit["counterpart_repo"], "vermilion_elab", "{hit}");
        assert_eq!(hit["proof_template"], proof_sexp, "{hit}");
    }

    #[test]
    fn bound_proof_template_truncates_multibyte_utf8_within_limit() {
        let unicode_proof = "∀ α : Type, ".repeat(500);
        assert!(unicode_proof.len() > MAX_PROOF_TEMPLATE_BYTES);
        let bounded = bound_proof_template(&unicode_proof, MAX_PROOF_TEMPLATE_BYTES).unwrap();
        assert!(bounded.len() <= MAX_PROOF_TEMPLATE_BYTES);
        assert!(bounded.ends_with("... [truncated]"), "{bounded}");
        assert_eq!(
            bound_proof_template("   \n\t  ", MAX_PROOF_TEMPLATE_BYTES),
            None
        );
    }

    #[test]
    fn lean_tactic_keywords_table_is_strictly_sorted() {
        assert!(
            LEAN_TACTIC_KEYWORDS.windows(2).all(|w| w[0] < w[1]),
            "LEAN_TACTIC_KEYWORDS must remain strictly sorted for binary_search"
        );
        assert!(LEAN_TACTIC_KEYWORDS.binary_search(&"sorry").is_err());
        assert!(LEAN_TACTIC_KEYWORDS.binary_search(&"admit").is_err());
    }

    #[test]
    fn extract_lean_tactics_and_shared_delegate_helpers_are_deterministic() {
        let thm = concat!(
            "theorem simp_header_omega (n : Nat) : n + 0 = n := by\n",
            "  -- linarith in comment must be ignored\n",
            "  /- nested /- ring -/ aesop comment -/\n",
            "  let note := \"decide\"\n",
            "  induction n with\n",
            "  | zero => rfl\n",
            "  | succ k ih =>\n",
            "    rw [Nat.add_succ]\n",
            "    simp? [ih]\n",
            "    omega\n",
        );
        assert_eq!(
            extract_lean_tactics(thm),
            vec!["induction", "omega", "rfl", "rw", "simp"]
        );

        let macro_thm = "theorem p (n : Nat) : n + 0 = n := by vein_tactic_add_zero\n";
        assert_eq!(
            extract_lean_tactics(macro_thm),
            vec!["vein_tactic_add_zero"]
        );

        // Bare `by ...` block with a `let :=` inside must keep tactics before `let :=`.
        let bare_by = "by\n  intro x\n  let k := x + 1\n  exact Eq.rfl\n";
        assert_eq!(extract_lean_tactics(bare_by), vec!["exact", "intro"]);

        assert_eq!(
            extract_shared_delegate("VeinShared::add_zero#statement", "lean/Shared.lean"),
            Some("VeinShared.add_zero".to_owned())
        );
        assert_eq!(
            extract_shared_delegate(
                "math_lib::VeinShared::Arith::add_zero#statement",
                "lean/Arith.lean"
            ),
            Some("VeinShared.Arith.add_zero".to_owned())
        );
        assert_eq!(
            extract_shared_delegate("math_lib::add_zero#statement", "lean/VeinShared.lean"),
            Some("VeinShared.add_zero".to_owned())
        );
        assert_eq!(
            extract_shared_delegate("add_zero#statement", "lean/Arith.lean"),
            None
        );
        assert_eq!(
            extract_shared_delegate(
                "NotVeinShared::add_zero#statement",
                "lean/NotVeinShared.lean"
            ),
            None
        );
    }

    #[test]
    fn find_similar_proof_guidance_reports_tactics_shared_delegate_and_soundness() {
        let dir = TempDir::new("proof-guidance");
        dir.write(
            "lean/VeinShared.lean",
            concat!(
                "namespace VeinShared\n",
                "theorem add_zero_shared (x : Nat) : x + 0 = x := by\n",
                "  induction x with\n",
                "  | zero => rfl\n",
                "  | succ k ih =>\n",
                "    simp [Nat.succ_add, ih]\n",
                "    omega\n",
                "end VeinShared\n",
            ),
        );
        dir.write(
            "lean/Draft.lean",
            concat!(
                "theorem mul_one_draft (y : Nat) : y * 1 = y := by\n",
                "  sorry\n",
                "\n",
                "theorem macro_closed (z : Nat) : z + 1 = Nat.succ z := by\n",
                "  vein_tactic_succ_norm\n",
            ),
        );

        let mut server = McpServer::new();

        // 1. Verified theorem inside `namespace VeinShared` -> tactics + shared_delegate + sound: true.
        let (is_err, shared_res) = call_on(
            &mut server,
            "vein_find_similar",
            json!({
                "snippet": "theorem goal_add_zero (n : Nat) : n + 0 = n := by sorry",
                "language": "lean",
                "unit_filter": "statement",
                "repos": [dir.path_str("")],
            }),
        );
        assert!(!is_err, "{shared_res}");
        let hit = &shared_res["results"][0];
        let guidance = &hit["proof_guidance"];
        assert_eq!(
            guidance["tactics"],
            json!(["induction", "omega", "rfl", "simp"]),
            "{hit:#}"
        );
        assert_eq!(
            guidance["shared_delegate"],
            json!("VeinShared.add_zero_shared"),
            "{hit:#}"
        );
        assert_eq!(guidance["sound"], json!(true), "{hit:#}");

        // 2. Unsound `sorry` draft -> sound: false, no shared_delegate, empty tactics.
        let (is_err, draft_res) = call_on(
            &mut server,
            "vein_find_similar",
            json!({
                "snippet": "theorem goal_mul_one (m : Nat) : m * 1 = m := by sorry",
                "language": "lean",
                "unit_filter": "statement",
                "repos": [dir.path_str("")],
            }),
        );
        assert!(!is_err, "{draft_res}");
        let draft_hit = &draft_res["results"][0];
        assert_eq!(
            draft_hit["proof_guidance"]["sound"],
            json!(false),
            "{draft_hit:#}"
        );
        assert_eq!(
            draft_hit["proof_guidance"]["tactics"],
            json!([]),
            "{draft_hit:#}"
        );
        assert!(
            draft_hit["proof_guidance"]["shared_delegate"].is_null(),
            "{draft_hit:#}"
        );

        // 3. `vein_tactic_*` macro theorem -> surfaces macro name in tactics + sound: true.
        let (is_err, macro_res) = call_on(
            &mut server,
            "vein_find_similar",
            json!({
                "snippet": "theorem goal_succ (a : Nat) : a + 1 = Nat.succ a := by sorry",
                "language": "lean",
                "unit_filter": "statement",
                "repos": [dir.path_str("")],
            }),
        );
        assert!(!is_err, "{macro_res}");
        let macro_hit = &macro_res["results"][0];
        assert_eq!(
            macro_hit["proof_guidance"]["tactics"],
            json!(["vein_tactic_succ_norm"]),
            "{macro_hit:#}"
        );
        assert_eq!(
            macro_hit["proof_guidance"]["sound"],
            json!(true),
            "{macro_hit:#}"
        );

        // 4. Non-statement match (`unit_filter: "proof"`) omits `proof_guidance` for backwards compat.
        let (is_err, proof_res) = call_on(
            &mut server,
            "vein_find_similar",
            json!({
                "snippet": concat!(
                    "theorem other (m : Nat) : m + 1 = Nat.succ m := by\n",
                    "  induction m with\n",
                    "  | zero => rfl\n",
                    "  | succ j ih =>\n",
                    "    simp [Nat.succ_add, ih]\n",
                    "    omega\n",
                ),
                "language": "lean",
                "unit_filter": "proof",
                "repos": [dir.path_str("")],
            }),
        );
        assert!(!is_err, "{proof_res}");
        assert_eq!(proof_res["result_count"], 1, "{proof_res}");
        assert!(
            proof_res["results"][0].get("proof_guidance").is_none(),
            "non-statement matches must omit proof_guidance: {proof_res:#}"
        );
    }

    #[test]
    fn find_similar_fleet_index_surfaces_surface_lean_proof_template_and_guidance() {
        let dir = TempDir::new("fleet-proof-guidance");
        let input = vein_core::fleet_index::LeafCrateInput {
            crate_name: "verified_proofs".to_owned(),
            package_name: "verified-proofs".to_owned(),
            repo: "verified-proofs".to_owned(),
            files: vec![
                (
                    "lean/VeinShared.lean".to_owned(),
                    concat!(
                        "namespace VeinShared\n",
                        "theorem zero_add_shared (x : Nat) : 0 + x = x := by\n",
                        "  induction x with\n",
                        "  | zero => rfl\n",
                        "  | succ k ih => simp [Nat.add_succ, ih]\n",
                        "end VeinShared\n",
                    )
                    .to_owned(),
                ),
                (
                    "lean/Unsound.lean".to_owned(),
                    "theorem sub_self_draft (x : Nat) : x - x = 0 := by\n  sorry\n".to_owned(),
                ),
            ],
        };
        let cfg = AnalysisConfig {
            min_fn_tokens: 6,
            ..AnalysisConfig::default()
        };
        let index = FleetLeafIndex::build(&[input], &cfg);
        let index_path = dir.0.join("verified-fleet-index.json");
        fs::write(&index_path, index.to_json_bytes().unwrap()).unwrap();

        let mut server = McpServer::new();
        let (is_err, res) = call_on(
            &mut server,
            "vein_find_similar",
            json!({
                "snippet": "theorem goal (n : Nat) : 0 + n = n := by sorry",
                "language": "lean",
                "unit_filter": "statement",
                "fleet_index": index_path.to_str().unwrap(),
            }),
        );
        assert!(!is_err, "{res}");
        assert_eq!(res["fleet_index_matches"], 1, "{res}");
        let hit = &res["results"][0];
        assert!(
            hit["proof_template"]
                .as_str()
                .unwrap()
                .contains("theorem zero_add_shared"),
            "{hit:#}"
        );
        assert_eq!(
            hit["proof_guidance"]["tactics"],
            json!(["induction", "rfl", "simp"]),
            "{hit:#}"
        );
        assert_eq!(
            hit["proof_guidance"]["shared_delegate"],
            json!("VeinShared.zero_add_shared"),
            "{hit:#}"
        );
        assert_eq!(hit["proof_guidance"]["sound"], json!(true), "{hit:#}");

        let (is_err, bad_res) = call_on(
            &mut server,
            "vein_find_similar",
            json!({
                "snippet": "theorem goal_sub (m : Nat) : m - m = 0 := by sorry",
                "language": "lean",
                "unit_filter": "statement",
                "fleet_index": index_path.to_str().unwrap(),
            }),
        );
        assert!(!is_err, "{bad_res}");
        assert_eq!(bad_res["fleet_index_matches"], 1, "{bad_res}");
        let bad_hit = &bad_res["results"][0];
        assert_eq!(
            bad_hit["proof_guidance"]["sound"],
            json!(false),
            "{bad_hit:#}"
        );
        assert!(
            bad_hit["proof_guidance"]["shared_delegate"].is_null(),
            "{bad_hit:#}"
        );
    }

    #[test]
    fn find_algo_equiv_tool_detects_non_syntactic_clones_and_honors_exclude() {
        let root = TempDir::new("mcp-algo-equiv");
        root.write(
            "repo-a/src/lib.rs",
            r#"
pub fn check_hex_loop(s: &str) -> bool {
    for b in s.bytes() {
        if !(b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) {
            return false;
        }
    }
    true
}
"#,
        );
        root.write(
            "repo-b/src/lib.rs",
            r#"
pub fn check_hex_all(input: &str) -> bool {
    input.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
}
"#,
        );
        root.write(
            "repo-b/src/excluded.rs",
            r#"
pub fn check_hex_extra(v: &str) -> bool {
    v.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}
"#,
        );

        let repos = json!([root.path_str("repo-a"), root.path_str("repo-b")]);
        let (is_err, payload) = call(
            "vein_find_algo_equiv",
            json!({
                "repos": repos,
                "min_nodes": 3,
                "exclude": ["**/excluded.rs"],
                "max_matches": 10,
            }),
        );
        assert!(!is_err, "{payload}");
        assert_eq!(payload["match_count"], 1, "{payload:#}");
        assert_eq!(payload["non_syntactic_count"], 1, "{payload:#}");
        assert_eq!(payload["lean_proof_synthesized_count"], 1, "{payload:#}");
        let m = &payload["matches"][0];
        assert_eq!(m["left_repo"], "repo-a");
        assert_eq!(m["left_path"], "src/lib.rs");
        assert_eq!(m["left_symbol"], "check_hex_loop");
        assert_eq!(m["right_repo"], "repo-b");
        assert_eq!(m["right_path"], "src/lib.rs");
        assert_eq!(m["right_symbol"], "check_hex_all");
        assert_eq!(m["syntactic_match"], false);
        assert_eq!(m["has_lean_proof"], true);
        assert!(
            m["canonical_ir"].as_str().is_some_and(|s| !s.is_empty()),
            "{m:#}"
        );
    }

    #[test]
    fn check_semantic_drift_tool_handles_unverified_and_lean_verified_modes() {
        let root = TempDir::new("mcp-semantic-drift");
        root.write(
            "repo-a/src/a.rs",
            "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) }\n",
        );
        root.write(
            "repo-a/src/b.rs",
            "pub fn valid_digest(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }\n",
        );
        root.write(
            "repo-b/src/drift.rs",
            "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit()) }\n",
        );
        let repos = json!([root.path_str("repo-a"), root.path_str("repo-b")]);

        // 1. Unverified mode (`verify_lean: false`) returns candidate summaries without invoking Lean.
        let (is_err, unverified) = call(
            "vein_check_semantic_drift",
            json!({
                "repos": repos,
                "min_nodes": 3,
                "min_similarity": 0.55,
                "verify_lean": false,
                "max_findings": 10,
            }),
        );
        assert!(!is_err, "{unverified}");
        assert_eq!(unverified["lean_verified"], false, "{unverified:#}");
        assert_eq!(unverified["finding_count"], 1, "{unverified:#}");
        assert_eq!(
            unverified["findings"][0]["shared_names"],
            json!(["is_blake3_hex"]),
            "{unverified:#}"
        );
        assert_eq!(
            unverified["findings"][0]["has_implication_probes"], true,
            "{unverified:#}"
        );
        assert_eq!(
            unverified["findings"][0]["has_pointwise_cex_probe"], true,
            "{unverified:#}"
        );

        // 2. Verified mode (`verify_lean: true`): uses Lean 4 when available, otherwise falls back cleanly.
        let (is_err, verified) = call(
            "vein_check_semantic_drift",
            json!({
                "repos": repos,
                "verify_lean": true,
            }),
        );
        assert!(!is_err, "{verified}");
        if find_lean_binary().is_some() {
            assert_eq!(verified["lean_verified"], true, "{verified:#}");
            assert_eq!(verified["finding_count"], 1, "{verified:#}");
            assert_eq!(verified["strictly_weaker_count"], 1, "{verified:#}");
            assert_eq!(verified["high_confidence_weaker_count"], 1, "{verified:#}");
            assert_eq!(
                verified["findings"][0]["relation"], "strictly-weaker",
                "{verified:#}"
            );
            assert_eq!(
                verified["findings"][0]["high_confidence"], true,
                "{verified:#}"
            );
            assert!(
                verified["findings"][0]["counterexample"]
                    .as_str()
                    .is_some_and(|s| !s.is_empty()),
                "{verified:#}"
            );
            assert!(
                verified["findings"][0]["full_input_witness"]
                    .as_str()
                    .is_some_and(|s| s.len() == 64),
                "{verified:#}"
            );
        } else {
            assert_eq!(verified["lean_verified"], false, "{verified:#}");
            assert_eq!(verified["finding_count"], 1, "{verified:#}");
        }
    }

    #[test]
    fn check_rust_nickel_drift_tool_discovers_candidates_and_verifies_with_lean() {
        let root = TempDir::new("mcp-rust-nickel-drift");
        root.write(
            "repo-a/src/validators.rs",
            concat!(
                "pub fn is_blake3_hex(v: &str) -> bool {\n",
                "    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
                "}\n",
                "pub fn is_valid_port(port: u64) -> bool {\n",
                "    port >= 1 && port <= 65535\n",
                "}\n",
            ),
        );
        let ncl_original = concat!(
            "let Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match \"^[0-9a-fA-F]{64}$\" s) in\n",
            "let ValidPort = std.contract.from_predicate (fun p => p >= 1 && p <= 65535) in\n",
            "{\n",
            "  Blake3Hex = Blake3Hex,\n",
            "  ValidPort = ValidPort,\n",
            "}\n",
        );
        root.write("repo-a/contracts/policy.ncl", ncl_original);
        let repos = json!([root.path_str("repo-a")]);

        // 1. Default mode (`verify_lean: false`) returns candidate summaries without invoking Lean.
        let mut server = McpServer::new();
        let (is_err, unverified) = call_on(
            &mut server,
            "vein_check_rust_nickel_drift",
            json!({
                "repos": repos,
                "min_nodes": 3,
                "max_findings": 10,
            }),
        );
        assert!(!is_err, "{unverified}");
        assert_eq!(unverified["mode"], "rust-nickel-drift", "{unverified:#}");
        assert_eq!(unverified["verified_lean"], false, "{unverified:#}");
        assert_eq!(unverified["rust_files_scanned"], 1, "{unverified:#}");
        assert_eq!(unverified["nickel_files_scanned"], 1, "{unverified:#}");
        assert_eq!(unverified["candidate_count"], 2, "{unverified:#}");
        assert_eq!(unverified["proven_equivalent_count"], 0, "{unverified:#}");
        assert_eq!(unverified["drifted_count"], 0, "{unverified:#}");
        assert_eq!(
            unverified["high_confidence_weaker_count"], 0,
            "{unverified:#}"
        );
        assert_eq!(unverified["planned_fixes"], json!([]), "{unverified:#}");
        let cands = unverified["candidates"].as_array().unwrap();
        assert_eq!(cands.len(), 2, "{unverified:#}");
        assert!(
            cands.iter().any(|c| {
                c["rust_site"]["symbol"] == "is_blake3_hex"
                    && c["nickel_site"]["symbol"] == "Blake3Hex"
                    && c["has_pointwise_cex_probe"] == true
            }),
            "{unverified:#}"
        );
        assert!(
            cands.iter().any(|c| {
                c["rust_site"]["symbol"] == "is_valid_port"
                    && c["nickel_site"]["symbol"] == "ValidPort"
            }),
            "{unverified:#}"
        );

        // 2. Verified mode (`verify_lean: true`): runs Lean 4 when available, else falls back cleanly.
        let (is_err, verified) = call_on(
            &mut server,
            "vein_check_rust_nickel_drift",
            json!({
                "repos": repos,
                "verify_lean": true,
            }),
        );
        assert!(!is_err, "{verified}");
        assert_eq!(verified["mode"], "rust-nickel-drift", "{verified:#}");
        assert_eq!(verified["candidate_count"], 2, "{verified:#}");
        if find_lean_binary().is_some() {
            assert_eq!(verified["verified_lean"], true, "{verified:#}");
            assert_eq!(verified["finding_count"], 2, "{verified:#}");
            assert_eq!(verified["proven_equivalent_count"], 1, "{verified:#}");
            assert_eq!(verified["drifted_count"], 1, "{verified:#}");
            assert_eq!(verified["high_confidence_weaker_count"], 1, "{verified:#}");
            let planned_fixes = verified["planned_fixes"].as_array().unwrap();
            assert_eq!(planned_fixes.len(), 1, "{verified:#}");
            assert_eq!(planned_fixes[0]["symbol"], "Blake3Hex", "{verified:#}");
            assert_eq!(
                planned_fixes[0]["path"], "contracts/policy.ncl",
                "{verified:#}"
            );
            assert_eq!(
                planned_fixes[0]["old_regex"], "^[0-9a-fA-F]{64}$",
                "{verified:#}"
            );
            assert_eq!(
                planned_fixes[0]["new_regex"], "^[0-9a-f]{64}$",
                "{verified:#}"
            );
            // MCP is strictly read-only: planning fixes must not mutate disk.
            assert_eq!(
                fs::read_to_string(root.0.join("repo-a/contracts/policy.ncl")).unwrap(),
                ncl_original
            );
            let findings = verified["findings"].as_array().unwrap();
            assert_eq!(findings[0]["rust_site"]["symbol"], "is_blake3_hex");
            assert_eq!(findings[0]["nickel_site"]["symbol"], "Blake3Hex");
            assert_eq!(findings[0]["relation"], "strictly-weaker");
            assert!(
                findings[0]["counterexample"]
                    .as_str()
                    .is_some_and(|s| !s.is_empty()),
                "{verified:#}"
            );
            assert_eq!(findings[1]["rust_site"]["symbol"], "is_valid_port");
            assert_eq!(findings[1]["nickel_site"]["symbol"], "ValidPort");
            assert_eq!(findings[1]["relation"], "proven-equivalent");
        } else {
            assert_eq!(verified["verified_lean"], false, "{verified:#}");
            assert_eq!(verified["candidates"].as_array().unwrap().len(), 2);
        }
    }
}
