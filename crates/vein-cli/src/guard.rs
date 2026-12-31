//! Fast (`<30ms`) post-edit agent guard (`vein guard <FILE>`).
//!
//! Designed to run as a post-edit hook after an agent edits a single `.rs` or `.ncl`
//! file. Catches:
//! 1. Duplicates of owned fleet leaf-crate primitives (`duplicate-primitive`) against a
//!    pre-built [`FleetLeafIndex`], emitting the exact `canonical_import` and Kamacite
//!    function address.
//! 2. Strictly-weaker semantic drift (`weaker-drift`) compared against canonical pure
//!    validators in the enclosing repository, emitting a concrete `full_input_witness`
//!    and 1-line suggested repair span (with optional Lean 4 verification via
//!    `--verify-lean`).
//! 3. Honors `--mneme-decisions` so human-rejected seams/drifts never nag.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use clap::Parser;
use rayon::prelude::*;
use vein_core::SourceLanguage;
use vein_core::algo_equiv::{group_indexed_algo_functions, index_algo_functions_in_file};
use vein_core::ca_store::CaArtifactKind;
use vein_core::effect_index::{
    EffectMask, compute_transitive_effects, effect_names, extract_file_effects, is_pure_scope_path,
    is_shell_scope_path, matches_explicit_pure_scope_path, parse_dylint_shell_source_scopes,
    suggest_onix_replacement,
};
use vein_core::extract::check_lean_proof_soundness_tokens;
use vein_core::fleet_index::{FleetLeafEntry, FleetLeafIndex, FleetTypeEntry};
use vein_core::index::{AnalysisConfig, TestPolicy};
use vein_core::mneme::{MnemeDecisionFilter, parse_mneme_decisions_json};
use vein_core::mneme_guards::{
    CompiledMnemeGuardPack, evaluate_compiled_mneme_guards, parse_mneme_compiled_guards_json,
};
use vein_core::nickel_drift::{
    BUILTIN_CANONICAL_NICKEL_PATH, BUILTIN_CANONICAL_NICKEL_REPO, BUILTIN_CANONICAL_NICKEL_SOURCE,
    NickelContractDriftFinding, extract_nickel_regex_contracts, find_nickel_contract_drifts,
    plan_nickel_regex_repair, validate_nickel_syntax,
};
use vein_core::normalize::UnitKind;
use vein_core::octet_api::{
    OctetSeamCheckConfig, OctetSeamDiagnostic, check_sources_against_fleet_index,
};
use vein_core::pqc_guard::{
    DEPRECATED_CLASSICAL_CRYPTO_KIND, builtin_pqc_guard_pack, is_cargo_manifest_path,
};
use vein_core::semantic_drift::{
    DriftCandidate, DriftConfidenceInput, DriftRelation, DriftSite, RustDriftRepairPlan,
    SemanticDriftConfig, SemanticDriftFinding, classify_drift_probes, drift_probe_fingerprint,
    find_fleet_drift_candidates_for_source, find_semantic_drift_candidates_from_groups,
    has_domain_name_affinity, is_high_confidence_drift_with_affinity, is_length_constant_only_diff,
    parse_bv_decide_counterexample, plan_fleet_primitive_delegation_repair,
    plan_semantic_drift_repairs, synthesize_full_input_witness,
};
use vein_core::valence_cache::{ProvenanceBadges, ValenceProofCache};

use crate::ca_store::{
    CaDiskStore, MAX_CA_DRIFT_PROBES_BYTES, MAX_CA_FLEET_INDEX_BYTES, MAX_CA_VALENCE_CACHE_BYTES,
    resolve_ca_store_dir,
};
use crate::cache::DriftProbeCache;
use crate::cas_proof_cache::{DiskCasProofCache, hash_current_executable, hash_file_blake3};
use crate::walk::{WalkOptions, canonical_or_self, resolve_repo_name, walk_source_files};

/// Schema version for `vein guard --json` reports.
pub const GUARD_SCHEMA_VERSION: u32 = 1;

/// Minimum e-graph IR node count for pure Rust drift checks in `vein guard`.
const GUARD_DRIFT_MIN_NODES: usize = 3;

/// Command-line arguments for `vein guard`.
#[derive(Debug, Clone, Parser)]
#[command(
    name = "vein guard",
    about = "Fast (<30ms) post-edit agent guard for fleet primitive duplicates and weaker semantic drift"
)]
pub struct GuardArgs {
    /// Path to the edited source file (`.rs` or `.ncl`) to inspect.
    #[arg(value_name = "FILE")]
    pub file: PathBuf,

    /// Enclosing repository directory for semantic-drift comparison (defaults to enclosing
    /// `.git`/`Cargo.toml` root or parent directory).
    #[arg(long, value_name = "DIR")]
    pub repo: Option<PathBuf>,

    /// Pre-built fleet leaf-crate index JSON (`vein --build-fleet-index`) for duplicate checks
    /// (falls back to `$VEIN_FLEET_INDEX` when set and present on disk).
    #[arg(long, value_name = "PATH")]
    pub fleet_index: Option<PathBuf>,

    /// Optional Mneme human-decisions JSON file to suppress rejected seams/drifts.
    #[arg(long, value_name = "PATH")]
    pub mneme_decisions: Option<PathBuf>,

    /// Optional Mneme compiled guards JSON (`mneme-compiled-guards.v1`).
    /// Falls back to `$VEIN_MNEME_GUARDS` or `~/.cache/vein/mneme-compiled-guards.json` if present.
    #[arg(long, value_name = "PATH")]
    pub mneme_guards: Option<PathBuf>,

    /// Disable automatic ambient Mneme compiled guards discovery (`~/.cache/vein/mneme-compiled-guards.json`).
    #[arg(long)]
    pub no_mneme_guards: bool,

    /// Optional Valence proof-cache JSON (`valence.verification-cache.v1`;
    /// defaults to `$VEIN_VALENCE_CACHE` or `~/.cache/vein/valence-proof-cache.json` if present).
    #[arg(long, value_name = "PATH")]
    pub valence_cache: Option<PathBuf>,

    /// Path prefix or glob treated as a pure/core scope for `[effect-leak]` checks
    /// (repeatable; `*-core/src/` paths are auto-detected).
    #[arg(long, value_name = "GLOB_OR_PREFIX")]
    pub pure_scope: Vec<String>,

    /// Exit non-zero if any `duplicate-primitive` finding is reported.
    #[arg(long)]
    pub fail_on_duplicates: bool,

    /// Exit non-zero if any `weaker-drift` finding is reported.
    #[arg(long)]
    pub fail_on_weaker_drift: bool,

    /// Exit non-zero if any `effect-leak` finding is reported.
    #[arg(long)]
    pub fail_on_effect_leaks: bool,

    /// Verify weaker-drift findings in Lean 4 via `lean --stdin`.
    #[arg(long)]
    pub verify_lean: bool,

    /// Atomically apply non-overlapping verified `suggested_repair` spans to `<FILE>`
    /// after validating the resulting source parses cleanly.
    #[arg(long)]
    pub fix: bool,

    /// Read proposed file contents from stdin instead of disk, using `<FILE>` purely as the
    /// logical path (allows pre-write guarding even before `<FILE>` exists on disk).
    #[arg(long)]
    pub stdin: bool,

    /// Optional Unix socket path of a resident `vein daemon` to query in `<2ms`;
    /// falls back gracefully to local in-process analysis if missing or unreachable.
    #[arg(long, value_name = "PATH")]
    pub daemon_socket: Option<PathBuf>,

    /// Content-addressed object store directory (`<DIR>/blobs/<blake3>.blob`;
    /// falls back to `$VEIN_CA_STORE` when unset) used as a BLAKE3-verified fallback
    /// for `--fleet-index`, `--valence-cache`, and drift probes when not passed explicitly.
    #[arg(long, value_name = "DIR")]
    pub ca_store: Option<PathBuf>,

    /// Emit structured JSON output.
    #[arg(long)]
    pub json: bool,
}

/// Actionable 1-line source repair span attached to a `weaker-drift` finding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GuardRepairSpan {
    pub start_byte: usize,
    pub end_byte: usize,
    pub replacement: String,
    pub description: String,
}

impl GuardRepairSpan {
    fn to_json(&self) -> serde_json::Value {
        serde_json::json!({
            "start_byte": self.start_byte,
            "end_byte": self.end_byte,
            "replacement": self.replacement,
            "description": self.description,
        })
    }

    fn from_json(val: &serde_json::Value) -> Result<Self, String> {
        let obj = val
            .as_object()
            .ok_or_else(|| "suggested_repair must be a JSON object".to_owned())?;
        let start_byte = json_usize(obj, "start_byte")?;
        let end_byte = json_usize(obj, "end_byte")?;
        let replacement = json_str(obj, "replacement")?;
        let description = json_str(obj, "description")?;
        Ok(Self {
            start_byte,
            end_byte,
            replacement,
            description,
        })
    }
}

fn json_usize(
    obj: &serde_json::Map<String, serde_json::Value>,
    key: &str,
) -> Result<usize, String> {
    let raw = obj
        .get(key)
        .and_then(serde_json::Value::as_u64)
        .ok_or_else(|| format!("missing or non-integer `{key}`"))?;
    usize::try_from(raw).map_err(|_| format!("`{key}` overflows usize"))
}

fn json_opt_usize(obj: &serde_json::Map<String, serde_json::Value>, key: &str) -> Option<usize> {
    obj.get(key)
        .and_then(serde_json::Value::as_u64)
        .and_then(|v| usize::try_from(v).ok())
}

fn json_str(obj: &serde_json::Map<String, serde_json::Value>, key: &str) -> Result<String, String> {
    obj.get(key)
        .and_then(serde_json::Value::as_str)
        .map(str::to_owned)
        .ok_or_else(|| format!("missing or non-string `{key}`"))
}

fn json_opt_str(obj: &serde_json::Map<String, serde_json::Value>, key: &str) -> Option<String> {
    obj.get(key)
        .and_then(serde_json::Value::as_str)
        .map(str::to_owned)
}

fn json_opt_str_vec(
    obj: &serde_json::Map<String, serde_json::Value>,
    key: &str,
) -> Option<Vec<String>> {
    let arr = obj.get(key)?.as_array()?;
    Some(
        arr.iter()
            .filter_map(|v| v.as_str().map(str::to_owned))
            .collect(),
    )
}

/// One finding emitted by `vein guard`.
#[derive(Debug, Clone, PartialEq)]
pub struct GuardFinding {
    /// `"duplicate-primitive"`, `"weaker-drift"`, `"effect-leak"`, or `"mneme-guard"`.
    pub kind: String,
    pub symbol: String,
    pub line: usize,
    pub end_line: Option<usize>,
    pub message: String,

    pub canonical_import: Option<String>,
    pub crate_name: Option<String>,
    pub package_name: Option<String>,
    pub canonical_symbol: Option<String>,
    pub canonical_path: Option<String>,
    pub kamacite_function_address: Option<String>,
    pub mir_hash: Option<String>,
    pub jaccard: Option<f64>,

    pub counterexample: Option<String>,
    pub full_input_witness: Option<String>,
    pub repair_kind: Option<String>,
    pub suggested_repair: Option<GuardRepairSpan>,
    pub lean_verified: Option<bool>,

    pub effect_mask: Option<u32>,
    pub effect_names: Option<Vec<String>>,
    pub effect_witness_chain: Option<String>,
    pub onix_replacement_hint: Option<String>,
    pub provenance_badges: Option<ProvenanceBadges>,

    pub mneme_rule_id: Option<String>,
    pub mneme_rule_kind: Option<String>,
    pub mneme_severity: Option<String>,
    pub mneme_replacement_hint: Option<String>,
}

impl GuardFinding {
    fn to_json(&self) -> serde_json::Value {
        let mut map = serde_json::Map::new();
        map.insert("kind".to_owned(), serde_json::json!(self.kind));
        map.insert("symbol".to_owned(), serde_json::json!(self.symbol));
        map.insert("line".to_owned(), serde_json::json!(self.line));
        if let Some(v) = self.end_line {
            map.insert("end_line".to_owned(), serde_json::json!(v));
        }
        map.insert("message".to_owned(), serde_json::json!(self.message));
        if let Some(v) = &self.canonical_import {
            map.insert("canonical_import".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.crate_name {
            map.insert("crate_name".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.package_name {
            map.insert("package_name".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.canonical_symbol {
            map.insert("canonical_symbol".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.canonical_path {
            map.insert("canonical_path".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.kamacite_function_address {
            map.insert("kamacite_function_address".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.mir_hash {
            map.insert("mir_hash".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = self.jaccard {
            map.insert("jaccard".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.counterexample {
            map.insert("counterexample".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.full_input_witness {
            map.insert("full_input_witness".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.repair_kind {
            map.insert("repair_kind".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.suggested_repair {
            map.insert("suggested_repair".to_owned(), v.to_json());
        }
        if let Some(v) = self.lean_verified {
            map.insert("lean_verified".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = self.effect_mask {
            map.insert("effect_mask".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.effect_names {
            map.insert("effect_names".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.effect_witness_chain {
            map.insert("effect_witness_chain".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.onix_replacement_hint {
            map.insert("onix_replacement_hint".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.provenance_badges {
            map.insert("provenance_badges".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.mneme_rule_id {
            map.insert("mneme_rule_id".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.mneme_rule_kind {
            map.insert("mneme_rule_kind".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.mneme_severity {
            map.insert("mneme_severity".to_owned(), serde_json::json!(v));
        }
        if let Some(v) = &self.mneme_replacement_hint {
            map.insert("mneme_replacement_hint".to_owned(), serde_json::json!(v));
        }
        serde_json::Value::Object(map)
    }

    fn from_json(val: &serde_json::Value) -> Result<Self, String> {
        let obj = val
            .as_object()
            .ok_or_else(|| "guard finding must be a JSON object".to_owned())?;
        let suggested_repair = match obj.get("suggested_repair") {
            Some(v) if !v.is_null() => Some(GuardRepairSpan::from_json(v)?),
            _ => None,
        };
        let provenance_badges = obj
            .get("provenance_badges")
            .filter(|v| !v.is_null())
            .and_then(|v| serde_json::from_value::<ProvenanceBadges>(v.clone()).ok());
        Ok(Self {
            kind: json_str(obj, "kind")?,
            symbol: json_str(obj, "symbol")?,
            line: json_usize(obj, "line")?,
            end_line: json_opt_usize(obj, "end_line"),
            message: json_str(obj, "message")?,
            canonical_import: json_opt_str(obj, "canonical_import"),
            crate_name: json_opt_str(obj, "crate_name"),
            package_name: json_opt_str(obj, "package_name"),
            canonical_symbol: json_opt_str(obj, "canonical_symbol"),
            canonical_path: json_opt_str(obj, "canonical_path"),
            kamacite_function_address: json_opt_str(obj, "kamacite_function_address"),
            mir_hash: json_opt_str(obj, "mir_hash"),
            jaccard: obj.get("jaccard").and_then(serde_json::Value::as_f64),
            counterexample: json_opt_str(obj, "counterexample"),
            full_input_witness: json_opt_str(obj, "full_input_witness"),
            repair_kind: json_opt_str(obj, "repair_kind"),
            suggested_repair,
            lean_verified: obj
                .get("lean_verified")
                .and_then(serde_json::Value::as_bool),
            effect_mask: obj
                .get("effect_mask")
                .and_then(serde_json::Value::as_u64)
                .and_then(|v| u32::try_from(v).ok()),
            effect_names: json_opt_str_vec(obj, "effect_names"),
            effect_witness_chain: json_opt_str(obj, "effect_witness_chain"),
            onix_replacement_hint: json_opt_str(obj, "onix_replacement_hint"),
            provenance_badges,
            mneme_rule_id: json_opt_str(obj, "mneme_rule_id"),
            mneme_rule_kind: json_opt_str(obj, "mneme_rule_kind"),
            mneme_severity: json_opt_str(obj, "mneme_severity"),
            mneme_replacement_hint: json_opt_str(obj, "mneme_replacement_hint"),
        })
    }
}

/// Record of one verified repair span applied by `vein guard --fix`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GuardAppliedFix {
    pub kind: String,
    pub symbol: String,
    pub line: usize,
    pub start_byte: usize,
    pub end_byte: usize,
    pub replacement: String,
    pub description: String,
}

impl GuardAppliedFix {
    fn to_json(&self) -> serde_json::Value {
        serde_json::json!({
            "kind": self.kind,
            "symbol": self.symbol,
            "line": self.line,
            "start_byte": self.start_byte,
            "end_byte": self.end_byte,
            "replacement": self.replacement,
            "description": self.description,
        })
    }
}

/// Top-level JSON report emitted by `vein guard --json`.
#[derive(Debug, Clone)]
pub struct GuardReport {
    pub schema_version: u32,
    pub mode: &'static str,
    pub file: String,
    pub elapsed_ms: u64,
    pub duplicate_count: usize,
    pub weaker_drift_count: usize,
    pub effect_leak_count: usize,
    pub mneme_guard_count: usize,
    pub suppressed_count: usize,
    pub findings: Vec<GuardFinding>,
    pub applied_fixes: Option<usize>,
    pub applied_fix_details: Option<Vec<GuardAppliedFix>>,
}

impl GuardReport {
    pub(crate) fn to_json(&self) -> serde_json::Value {
        let findings: Vec<serde_json::Value> =
            self.findings.iter().map(GuardFinding::to_json).collect();
        let mut map = serde_json::Map::new();
        map.insert(
            "schema_version".to_owned(),
            serde_json::json!(self.schema_version),
        );
        map.insert("mode".to_owned(), serde_json::json!(self.mode));
        map.insert("file".to_owned(), serde_json::json!(self.file));
        map.insert("elapsed_ms".to_owned(), serde_json::json!(self.elapsed_ms));
        map.insert(
            "duplicate_count".to_owned(),
            serde_json::json!(self.duplicate_count),
        );
        map.insert(
            "weaker_drift_count".to_owned(),
            serde_json::json!(self.weaker_drift_count),
        );
        map.insert(
            "effect_leak_count".to_owned(),
            serde_json::json!(self.effect_leak_count),
        );
        map.insert(
            "mneme_guard_count".to_owned(),
            serde_json::json!(self.mneme_guard_count),
        );
        map.insert(
            "suppressed_count".to_owned(),
            serde_json::json!(self.suppressed_count),
        );
        map.insert("findings".to_owned(), serde_json::Value::Array(findings));
        if let Some(count) = self.applied_fixes {
            map.insert("applied_fixes".to_owned(), serde_json::json!(count));
        }
        if let Some(details) = &self.applied_fix_details {
            let items: Vec<serde_json::Value> =
                details.iter().map(GuardAppliedFix::to_json).collect();
            map.insert(
                "applied_fix_details".to_owned(),
                serde_json::Value::Array(items),
            );
        }
        serde_json::Value::Object(map)
    }

    pub(crate) fn from_json(val: &serde_json::Value) -> Result<Self, String> {
        let obj = val
            .as_object()
            .ok_or_else(|| "guard report must be a JSON object".to_owned())?;
        if obj.get("mode").and_then(serde_json::Value::as_str) != Some("guard") {
            return Err("unexpected daemon response: missing `mode: \"guard\"`".to_owned());
        }
        let schema_version = obj
            .get("schema_version")
            .and_then(serde_json::Value::as_u64)
            .and_then(|v| u32::try_from(v).ok())
            .ok_or_else(|| "missing or invalid `schema_version`".to_owned())?;
        let findings_arr = obj
            .get("findings")
            .and_then(serde_json::Value::as_array)
            .ok_or_else(|| "missing or non-array `findings`".to_owned())?;
        let mut findings = Vec::with_capacity(findings_arr.len());
        for item in findings_arr {
            findings.push(GuardFinding::from_json(item)?);
        }
        Ok(Self {
            schema_version,
            mode: "guard",
            file: json_str(obj, "file")?,
            elapsed_ms: obj
                .get("elapsed_ms")
                .and_then(serde_json::Value::as_u64)
                .unwrap_or(0),
            duplicate_count: json_usize(obj, "duplicate_count")?,
            weaker_drift_count: json_usize(obj, "weaker_drift_count")?,
            effect_leak_count: json_usize(obj, "effect_leak_count")?,
            mneme_guard_count: json_opt_usize(obj, "mneme_guard_count").unwrap_or(0),
            suppressed_count: json_usize(obj, "suppressed_count")?,
            findings,
            applied_fixes: None,
            applied_fix_details: None,
        })
    }
}

/// Pre-loaded hot inputs for [`evaluate_guard_in_memory`], shared by both CLI `vein guard`
/// and the resident `<2ms` Unix-socket `vein daemon`.
pub(crate) struct GuardEvalInput<'a> {
    pub file: &'a Path,
    pub repo: Option<&'a Path>,
    pub source: Option<&'a str>,
    pub pure_scope: &'a [String],
    pub verify_lean: bool,
    pub fleet_index: Option<&'a FleetLeafIndex>,
    pub external_effects: Option<&'a BTreeMap<String, (u32, Option<String>)>>,
    pub valence_cache: Option<&'a ValenceProofCache>,
    pub drift_probes: Option<&'a DriftProbeCache>,
    pub decisions: Option<&'a MnemeDecisionFilter>,
    pub mneme_guards: Option<&'a CompiledMnemeGuardPack>,
    pub include_builtin_guards: bool,
}

/// Evaluate all `vein guard` checks (duplicate fleet primitives, weaker semantic drift,
/// pure-scope transitive effect leaks, and Valence provenance badges) using pre-loaded
/// in-memory indices.
pub(crate) fn evaluate_guard_in_memory(input: &GuardEvalInput<'_>) -> Result<GuardReport, String> {
    let started = Instant::now();
    let file_display = input.file.display().to_string();

    if input.source.is_none() {
        let file_meta = fs::metadata(input.file)
            .map_err(|e| format!("failed to stat {}: {e}", input.file.display()))?;
        if !file_meta.is_file() {
            return Err(format!("not a regular file: {}", input.file.display()));
        }
    }

    let lang = guard_supported_language(input.file);
    let is_cargo = is_cargo_manifest_path(&file_display);
    if lang.is_none() && !is_cargo {
        return Ok(GuardReport {
            schema_version: GUARD_SCHEMA_VERSION,
            mode: "guard",
            file: file_display,
            elapsed_ms: elapsed_millis(started),
            duplicate_count: 0,
            weaker_drift_count: 0,
            effect_leak_count: 0,
            mneme_guard_count: 0,
            suppressed_count: 0,
            findings: Vec::new(),
            applied_fixes: None,
            applied_fix_details: None,
        });
    }

    let source: Cow<'_, str> = match input.source {
        Some(src) => Cow::Borrowed(src),
        None => Cow::Owned(
            fs::read_to_string(input.file)
                .map_err(|e| format!("failed to read {}: {e}", input.file.display()))?,
        ),
    };

    if vein_core::is_generated_source(&source) {
        return Ok(GuardReport {
            schema_version: GUARD_SCHEMA_VERSION,
            mode: "guard",
            file: file_display,
            elapsed_ms: elapsed_millis(started),
            duplicate_count: 0,
            weaker_drift_count: 0,
            effect_leak_count: 0,
            mneme_guard_count: 0,
            suppressed_count: 0,
            findings: Vec::new(),
            applied_fixes: None,
            applied_fix_details: None,
        });
    }

    let (repo_root, repo_name, rel_path) = resolve_guard_repo_context(input.file, input.repo)?;

    let mut findings = Vec::new();
    let mut suppressed_count = 0usize;

    if let Some(lang) = lang {
        // 1. Fast duplicate-primitive check against FleetLeafIndex.
        if let Some(index) = input.fleet_index {
            let dup_ctx = GuardDuplicateContext {
                lang,
                repo_name: &repo_name,
                rel_path: &rel_path,
                source: &source,
                index,
                decisions: input.decisions,
                valence_cache: input.valence_cache,
            };
            let (dup_findings, dup_suppressed) = check_guard_duplicates(&dup_ctx);
            findings.extend(dup_findings);
            suppressed_count += dup_suppressed;
        }

        // 2. Fast weaker semantic-drift check against enclosing repo, FleetLeafIndex, or Nickel baselines.
        match lang {
            SourceLanguage::Rust => {
                let drift_ctx = GuardDriftContext {
                    repo_root: &repo_root,
                    repo_name: &repo_name,
                    rel_path: &rel_path,
                    source: &source,
                    verify_lean: input.verify_lean,
                    fleet_index: input.fleet_index,
                    drift_probes: input.drift_probes,
                    decisions: input.decisions,
                    valence_cache: input.valence_cache,
                };
                let (drift_findings, drift_suppressed) = check_guard_weaker_drift(&drift_ctx)?;
                findings.extend(drift_findings);
                suppressed_count += drift_suppressed;

                // 3. Fast direct + transitive effect-leak check for pure/core scopes (`*-core/src/` or `--pure-scope`),
                //    respecting hexagonal `shell_source_scopes` in `dylint.toml` unless explicitly forced via `--pure-scope`.
                let repo_qualified_path = format!("{repo_name}/{rel_path}");
                let raw_file_path = normalize_path_slashes(input.file);
                let explicitly_forced_pure =
                    matches_explicit_pure_scope_path(&rel_path, input.pure_scope)
                        || matches_explicit_pure_scope_path(&repo_qualified_path, input.pure_scope)
                        || matches_explicit_pure_scope_path(&raw_file_path, input.pure_scope);
                let dylint_shell_scopes = load_dylint_shell_scopes(&repo_root);
                let is_declared_shell =
                    !explicitly_forced_pure && is_shell_scope_path(&rel_path, &dylint_shell_scopes);
                if !is_declared_shell
                    && (is_pure_scope_path(&rel_path, input.pure_scope)
                        || is_pure_scope_path(&repo_qualified_path, input.pure_scope)
                        || is_pure_scope_path(&raw_file_path, input.pure_scope))
                {
                    let (effect_findings, effect_suppressed) = check_guard_effect_leaks(
                        &repo_name,
                        &rel_path,
                        &source,
                        input.fleet_index,
                        input.external_effects,
                        input.decisions,
                    );
                    findings.extend(effect_findings);
                    suppressed_count += effect_suppressed;
                }
            }
            SourceLanguage::Nickel => {
                let (ncl_findings, ncl_suppressed) = check_guard_nickel_weaker_drift(
                    &repo_root,
                    &repo_name,
                    &rel_path,
                    &source,
                    input.decisions,
                )?;
                findings.extend(ncl_findings);
                suppressed_count += ncl_suppressed;
            }
            _ => {}
        }
    }

    // 4. Fast (<5ms) compiled Mneme epistemic guards (`mneme-compiled-guards.v1`) and built-in
    //    CNSA 2.0 / USG Article 4687735 `deprecated_classical_crypto` guard.
    if let Some(pack) = input.mneme_guards {
        let (mneme_findings, mneme_suppressed) =
            check_guard_mneme_compiled(&repo_name, &rel_path, &source, pack, input.decisions);
        findings.extend(mneme_findings);
        suppressed_count += mneme_suppressed;
    }
    let pack_defines_pqc_guard = input.mneme_guards.is_some_and(|pack| {
        pack.rules
            .iter()
            .any(|rule| rule.kind == DEPRECATED_CLASSICAL_CRYPTO_KIND)
    });
    if input.include_builtin_guards && !pack_defines_pqc_guard {
        let builtin_pack = builtin_pqc_guard_pack();
        let (pqc_findings, pqc_suppressed) = check_guard_mneme_compiled(
            &repo_name,
            &rel_path,
            &source,
            &builtin_pack,
            input.decisions,
        );
        findings.extend(pqc_findings);
        suppressed_count += pqc_suppressed;
    }

    let duplicate_count = findings
        .iter()
        .filter(|f| f.kind == "duplicate-primitive")
        .count();
    let weaker_drift_count = findings.iter().filter(|f| f.kind == "weaker-drift").count();
    let effect_leak_count = findings.iter().filter(|f| f.kind == "effect-leak").count();
    let mneme_guard_count = findings.iter().filter(|f| f.kind == "mneme-guard").count();

    Ok(GuardReport {
        schema_version: GUARD_SCHEMA_VERSION,
        mode: "guard",
        file: file_display,
        elapsed_ms: elapsed_millis(started),
        duplicate_count,
        weaker_drift_count,
        effect_leak_count,
        mneme_guard_count,
        suppressed_count,
        findings,
        applied_fixes: None,
        applied_fix_details: None,
    })
}

/// Parse `vein guard ...` arguments from `args` (starting with `"vein guard"` as argv[0])
/// and execute the guard.
pub fn run_guard_from_args(args: Vec<OsString>) -> Result<(), String> {
    let parsed = GuardArgs::parse_from(args);
    run_guard(&parsed)
}

fn absolutize_for_daemon(path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else if let Ok(cwd) = std::env::current_dir() {
        cwd.join(path)
    } else {
        path.to_path_buf()
    }
}

fn build_guard_cas_key_input(
    args: &GuardArgs,
) -> Result<
    (
        vein_core::ca_store::CaBlobDigest,
        vein_core::ca_store::CaBlobDigest,
        usize,
    ),
    String,
> {
    let mut sources = BTreeMap::new();
    let target_hash = hash_file_blake3(&args.file)?;
    let target_rel = args
        .repo
        .as_deref()
        .and_then(|repo| args.file.strip_prefix(repo).ok())
        .unwrap_or(&args.file)
        .to_string_lossy()
        .replace('\\', "/");
    sources.insert(format!("target:{target_rel}"), target_hash);

    if let Some(repo) = args.repo.as_deref() {
        let languages = BTreeSet::from([SourceLanguage::Rust, SourceLanguage::Nickel]);
        let walked = walk_source_files(
            repo,
            &WalkOptions {
                include_tests: false,
                excludes: Vec::new(),
            },
            &languages,
        )?;
        for (file, _) in walked {
            let rel = file.rel_path.replace('\\', "/");
            let full = repo.join(&file.rel_path);
            if let Ok(digest) = hash_file_blake3(&full) {
                sources.insert(rel, digest);
            }
        }
    }

    for (label, opt_path) in [
        ("fleet_index", args.fleet_index.as_deref()),
        ("mneme_decisions", args.mneme_decisions.as_deref()),
        ("mneme_guards", args.mneme_guards.as_deref()),
        ("valence_cache", args.valence_cache.as_deref()),
    ] {
        if let Some(path) = opt_path {
            sources.insert(format!("aux:{label}"), hash_file_blake3(path)?);
        }
    }

    let flags_summary = format!(
        "no_mneme_guards={};verify_lean={};pure_scope={}",
        args.no_mneme_guards,
        args.verify_lean,
        args.pure_scope.join(",")
    );
    sources.insert(
        "flags:guard".to_owned(),
        vein_core::ca_store::CaBlobDigest::from_bytes(flags_summary.as_bytes()),
    );

    let bin_hash = hash_current_executable()?;
    let source_count = sources.len();
    let input =
        vein_core::cas_proof_cache::CasProofKeyInput::from_source_hashes(sources, bin_hash.clone());
    Ok((input.compute_key(), bin_hash, source_count))
}

/// Execute `vein guard` with parsed [`GuardArgs`].
pub fn run_guard(args: &GuardArgs) -> Result<(), String> {
    if args.stdin && args.fix {
        return Err(
            "vein guard: --stdin cannot be combined with --fix (cannot modify stdin in-place)"
                .to_owned(),
        );
    }

    if !args.stdin {
        let file_meta = fs::metadata(&args.file)
            .map_err(|e| format!("failed to stat {}: {e}", args.file.display()))?;
        if !file_meta.is_file() {
            return Err(format!("not a regular file: {}", args.file.display()));
        }
    }

    let stdin_source = if args.stdin {
        let mut buf = String::new();
        std::io::stdin()
            .lock()
            .read_to_string(&mut buf)
            .map_err(|e| format!("failed to read stdin for {}: {e}", args.file.display()))?;
        Some(buf)
    } else {
        None
    };

    // Fast path: forward to resident `vein daemon` over Unix socket when `--daemon-socket` is
    // provided and no local Mneme compiled-guard override is active, falling back gracefully
    // to local in-process evaluation on connection failure.
    let has_mneme_guard_override = args.no_mneme_guards
        || args.mneme_guards.is_some()
        || std::env::var_os("VEIN_MNEME_GUARDS").is_some_and(|v| !v.is_empty());
    let mut report = if let Some(sock_path) = args
        .daemon_socket
        .as_deref()
        .filter(|_| !has_mneme_guard_override)
    {
        let abs_file = absolutize_for_daemon(&args.file);
        let mut req = serde_json::Map::new();
        req.insert("op".to_owned(), serde_json::json!("guard"));
        req.insert(
            "path".to_owned(),
            serde_json::json!(abs_file.to_string_lossy().into_owned()),
        );
        if let Some(src) = stdin_source.as_deref() {
            req.insert("source".to_owned(), serde_json::json!(src));
        }
        if let Some(repo) = args.repo.as_deref() {
            let abs_repo = absolutize_for_daemon(repo);
            req.insert(
                "repo".to_owned(),
                serde_json::json!(abs_repo.to_string_lossy().into_owned()),
            );
        }
        if !args.pure_scope.is_empty() {
            req.insert("pure_scope".to_owned(), serde_json::json!(args.pure_scope));
        }
        if args.verify_lean {
            req.insert("verify_lean".to_owned(), serde_json::json!(true));
        }
        match crate::daemon::query_daemon_guard(sock_path, &serde_json::Value::Object(req))
            .and_then(|val| GuardReport::from_json(&val))
        {
            Ok(mut remote) => {
                remote.file = args.file.display().to_string();
                Some(remote)
            }
            Err(_) => None,
        }
    } else {
        None
    };

    let cas_cache = if !args.fix && !args.stdin {
        DiskCasProofCache::from_env()
    } else {
        None
    };
    let cas_context = if report.is_none() {
        cas_cache
            .as_ref()
            .and_then(|_| build_guard_cas_key_input(args).ok())
    } else {
        None
    };
    if report.is_none()
        && let (Some(cache), Some((key, _bin_hash, _source_count))) = (&cas_cache, &cas_context)
        && let vein_core::cas_proof_cache::CasLookupOutcome::Hit(record) = cache.lookup(key)
        && let Ok(val) = serde_json::from_str::<serde_json::Value>(&record.payload_json)
        && let Ok(mut cached_report) = GuardReport::from_json(&val)
    {
        cached_report.file = args.file.display().to_string();
        report = Some(cached_report);
    }

    if report.is_none() {
        let ca_store = match resolve_ca_store_dir(args.ca_store.as_deref()) {
            Some(dir) => Some(CaDiskStore::open(dir)?),
            None => None,
        };
        let decisions = load_guard_mneme_decisions(args.mneme_decisions.as_deref())?;
        let mneme_guards =
            load_guard_mneme_guards(args.mneme_guards.as_deref(), args.no_mneme_guards)?;
        let fleet_index =
            load_guard_fleet_index_with_ca(args.fleet_index.as_deref(), ca_store.as_ref())?;
        let valence_cache =
            load_optional_valence_cache_with_ca(args.valence_cache.as_deref(), ca_store.as_ref())?
                .map(|(_, cache)| cache);
        let drift_probes = load_guard_drift_probes_from_ca(ca_store.as_ref())?;
        let eval_input = GuardEvalInput {
            file: &args.file,
            repo: args.repo.as_deref(),
            source: stdin_source.as_deref(),
            pure_scope: &args.pure_scope,
            verify_lean: args.verify_lean,
            fleet_index: fleet_index.as_ref(),
            external_effects: None,
            valence_cache: valence_cache.as_ref(),
            drift_probes: drift_probes.as_ref(),
            decisions: decisions.as_ref(),
            mneme_guards: mneme_guards.as_ref(),
            include_builtin_guards: !args.no_mneme_guards,
        };
        let evaluated = evaluate_guard_in_memory(&eval_input)?;
        if let (Some(cache), Some((key, bin_hash, source_count))) = (&cas_cache, &cas_context)
            && let Ok(payload_json) = serde_json::to_string(&evaluated.to_json())
        {
            let verdict = if evaluated.findings.is_empty() {
                vein_core::cas_proof_cache::CasProofVerdict::Passed
            } else {
                vein_core::cas_proof_cache::CasProofVerdict::Failed
            };
            let record = vein_core::cas_proof_cache::CasProofRecord::new(
                key.clone(),
                bin_hash.clone(),
                *source_count,
                verdict,
                payload_json,
            );
            let _ = cache.store(&record);
        }
        report = Some(evaluated);
    }

    let Some(mut report) = report else {
        return Err("internal error: missing guard report".to_owned());
    };

    if args.fix {
        let applied = if let Some(lang) = guard_supported_language(&args.file) {
            let source = fs::read_to_string(&args.file)
                .map_err(|e| format!("failed to read {}: {e}", args.file.display()))?;
            if vein_core::is_generated_source(&source) {
                Vec::new()
            } else {
                apply_guard_fixes(&args.file, lang, &source, &report.findings)?
            }
        } else {
            Vec::new()
        };
        report.applied_fixes = Some(applied.len());
        report.applied_fix_details = Some(applied);
    }

    let fixed_keys: BTreeSet<(&str, &str, usize)> = report
        .applied_fix_details
        .as_deref()
        .unwrap_or(&[])
        .iter()
        .map(|f| (f.kind.as_str(), f.symbol.as_str(), f.line))
        .collect();
    let remaining_duplicates = report
        .findings
        .iter()
        .filter(|f| {
            f.kind == "duplicate-primitive"
                && !fixed_keys.contains(&(f.kind.as_str(), f.symbol.as_str(), f.line))
        })
        .count();
    let remaining_weaker_drift = report
        .findings
        .iter()
        .filter(|f| {
            f.kind == "weaker-drift"
                && !fixed_keys.contains(&(f.kind.as_str(), f.symbol.as_str(), f.line))
        })
        .count();

    emit_guard_report(&report, args.json)?;

    let mut failures = Vec::new();
    if args.fail_on_duplicates && remaining_duplicates > 0 {
        failures.push(format!(
            "{remaining_duplicates} duplicate fleet primitive(s)"
        ));
    }
    if args.fail_on_weaker_drift && remaining_weaker_drift > 0 {
        failures.push(format!(
            "{remaining_weaker_drift} weaker semantic drift finding(s)"
        ));
    }
    if args.fail_on_effect_leaks && report.effect_leak_count > 0 {
        failures.push(format!(
            "{} pure-scope effect leak(s)",
            report.effect_leak_count
        ));
    }
    if !failures.is_empty() {
        return Err(format!(
            "guard failed for {}: {}",
            report.file,
            failures.join(" and ")
        ));
    }

    Ok(())
}

pub(crate) fn apply_guard_fixes(
    file_path: &Path,
    lang: SourceLanguage,
    source: &str,
    findings: &[GuardFinding],
) -> Result<Vec<GuardAppliedFix>, String> {
    let weaker_drift_sites: BTreeSet<(&str, usize)> = findings
        .iter()
        .filter(|f| f.kind == "weaker-drift" && f.suggested_repair.is_some())
        .map(|f| (f.symbol.as_str(), f.line))
        .collect();

    let mut repairs: Vec<GuardAppliedFix> = Vec::new();
    for finding in findings {
        if finding.kind == "duplicate-primitive"
            && weaker_drift_sites.contains(&(finding.symbol.as_str(), finding.line))
        {
            continue;
        }
        let Some(span) = &finding.suggested_repair else {
            continue;
        };
        if span.start_byte > span.end_byte
            || span.end_byte > source.len()
            || !source.is_char_boundary(span.start_byte)
            || !source.is_char_boundary(span.end_byte)
        {
            return Err(format!(
                "vein guard --fix refused out-of-bounds repair span {}..{} for `{}`",
                span.start_byte, span.end_byte, finding.symbol
            ));
        }
        repairs.push(GuardAppliedFix {
            kind: finding.kind.clone(),
            symbol: finding.symbol.clone(),
            line: finding.line,
            start_byte: span.start_byte,
            end_byte: span.end_byte,
            replacement: span.replacement.clone(),
            description: span.description.clone(),
        });
    }
    if repairs.is_empty() {
        return Ok(Vec::new());
    }

    repairs.sort_by_key(|r| (r.start_byte, r.end_byte));
    for pair in repairs.windows(2) {
        if pair[0].end_byte > pair[1].start_byte {
            return Err(format!(
                "vein guard --fix refused overlapping repair spans: `{}` ({}..{}) overlaps `{}` ({}..{})",
                pair[0].symbol,
                pair[0].start_byte,
                pair[0].end_byte,
                pair[1].symbol,
                pair[1].start_byte,
                pair[1].end_byte,
            ));
        }
    }

    let mut patched = String::with_capacity(source.len());
    let mut cursor = 0usize;
    for repair in &repairs {
        patched.push_str(&source[cursor..repair.start_byte]);
        patched.push_str(&repair.replacement);
        cursor = repair.end_byte;
    }
    patched.push_str(&source[cursor..]);

    match lang {
        SourceLanguage::Rust => {
            vein_core::validate_rust_syntax(&patched).map_err(|e| {
                format!(
                    "vein guard --fix refused to write invalid Rust to {}: {e}",
                    file_path.display()
                )
            })?;
        }
        SourceLanguage::Nickel => {
            validate_nickel_syntax(&patched).map_err(|e| {
                format!(
                    "vein guard --fix refused to write invalid Nickel to {}: {e}",
                    file_path.display()
                )
            })?;
        }
        _ => {}
    }

    atomic_write_file(file_path, patched.as_bytes())?;
    Ok(repairs)
}

fn atomic_write_file(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let file_name = path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| "file".to_owned());
    let tmp_path = parent.join(format!(
        ".{file_name}.vein-guard-fix-{}.tmp",
        std::process::id()
    ));
    let existing_perms = match fs::metadata(path) {
        Ok(meta) => Some(meta.permissions()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => {
            return Err(format!(
                "failed to stat existing file {}: {e}",
                path.display()
            ));
        }
    };
    if let Err(e) = fs::write(&tmp_path, bytes) {
        return Err(format!(
            "failed to write temp file {}: {e}",
            tmp_path.display()
        ));
    }
    if let Some(perms) = existing_perms
        && let Err(e) = fs::set_permissions(&tmp_path, perms)
    {
        let _ = fs::remove_file(&tmp_path);
        return Err(format!(
            "failed to preserve permissions on temp file {}: {e}",
            tmp_path.display()
        ));
    }
    if let Err(e) = fs::rename(&tmp_path, path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(format!(
            "failed to atomically replace {}: {e}",
            path.display()
        ));
    }
    Ok(())
}

fn elapsed_millis(started: Instant) -> u64 {
    u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX)
}

pub(crate) fn guard_supported_language(path: &Path) -> Option<SourceLanguage> {
    let ext = path.extension()?.to_str()?;
    if ext.eq_ignore_ascii_case("rs") {
        Some(SourceLanguage::Rust)
    } else if ext.eq_ignore_ascii_case("ncl") {
        Some(SourceLanguage::Nickel)
    } else if ext.eq_ignore_ascii_case("nssa") {
        Some(SourceLanguage::Nssa)
    } else {
        None
    }
}

pub(crate) fn load_guard_mneme_decisions(
    path: Option<&Path>,
) -> Result<Option<MnemeDecisionFilter>, String> {
    let Some(path) = path else {
        return Ok(None);
    };
    let text = fs::read_to_string(path)
        .map_err(|e| format!("failed to read Mneme decisions {}: {e}", path.display()))?;
    parse_mneme_decisions_json(&text)
        .map(Some)
        .map_err(|e| format!("invalid Mneme decisions {}: {e}", path.display()))
}

pub(crate) fn default_mneme_guards_path() -> Option<PathBuf> {
    std::env::var_os("HOME")
        .filter(|h| !h.is_empty())
        .map(|home| PathBuf::from(home).join(".cache/vein/mneme-compiled-guards.json"))
}

pub(crate) fn load_mneme_compiled_guards_strict(
    path: &Path,
) -> Result<CompiledMnemeGuardPack, String> {
    let text = fs::read_to_string(path).map_err(|e| {
        format!(
            "failed to read Mneme compiled guards {}: {e}",
            path.display()
        )
    })?;
    parse_mneme_compiled_guards_json(&text)
        .map_err(|e| format!("invalid Mneme compiled guards {}: {e}", path.display()))
}

pub(crate) fn load_guard_mneme_guards_with_env(
    explicit: Option<&Path>,
    no_mneme_guards: bool,
    env_mneme_guards: Option<&std::ffi::OsStr>,
    home: Option<&std::ffi::OsStr>,
) -> Result<Option<CompiledMnemeGuardPack>, String> {
    if no_mneme_guards {
        return Ok(None);
    }
    if let Some(path) = explicit {
        return load_mneme_compiled_guards_strict(path).map(Some);
    }
    if let Some(env_path) = env_mneme_guards.filter(|v| !v.is_empty()) {
        let path = PathBuf::from(env_path);
        return load_mneme_compiled_guards_strict(&path)
            .map(Some)
            .map_err(|e| format!("VEIN_MNEME_GUARDS: {e}"));
    }
    if let Some(home_dir) = home.filter(|h| !h.is_empty()) {
        let ambient = PathBuf::from(home_dir).join(".cache/vein/mneme-compiled-guards.json");
        if ambient.is_file()
            && let Ok(pack) = load_mneme_compiled_guards_strict(&ambient)
        {
            return Ok(Some(pack));
        }
    }
    Ok(None)
}

pub(crate) fn load_guard_mneme_guards(
    explicit: Option<&Path>,
    no_mneme_guards: bool,
) -> Result<Option<CompiledMnemeGuardPack>, String> {
    let env_val = std::env::var_os("VEIN_MNEME_GUARDS");
    let home = std::env::var_os("HOME");
    load_guard_mneme_guards_with_env(
        explicit,
        no_mneme_guards,
        env_val.as_deref(),
        home.as_deref(),
    )
}

fn check_guard_mneme_compiled(
    repo_name: &str,
    rel_path: &str,
    source: &str,
    pack: &CompiledMnemeGuardPack,
    decisions: Option<&MnemeDecisionFilter>,
) -> (Vec<GuardFinding>, usize) {
    let violations = evaluate_compiled_mneme_guards(pack, rel_path, source);
    let mut findings = Vec::with_capacity(violations.len());
    let mut suppressed = 0usize;

    for v in violations {
        if let Some(filter) = decisions
            && (filter.matches_site(repo_name, rel_path, &v.rule_id)
                || filter.matches_cluster_id(&v.rule_id))
        {
            suppressed += 1;
            continue;
        }
        let message = if v.rationale.trim().is_empty() {
            format!(
                "mneme guard `{}` ({}) matched `{}`",
                v.rule_id, v.kind, v.matched_pattern
            )
        } else {
            format!("{} (matched `{}`)", v.rationale.trim(), v.matched_pattern)
        };
        findings.push(GuardFinding {
            kind: "mneme-guard".to_owned(),
            symbol: v.rule_id.clone(),
            line: v.line,
            end_line: None,
            message,
            canonical_import: None,
            crate_name: None,
            package_name: None,
            canonical_symbol: None,
            canonical_path: None,
            kamacite_function_address: None,
            mir_hash: None,
            jaccard: None,
            counterexample: None,
            full_input_witness: None,
            repair_kind: None,
            suggested_repair: None,
            lean_verified: None,
            effect_mask: None,
            effect_names: None,
            effect_witness_chain: None,
            onix_replacement_hint: None,
            provenance_badges: None,
            mneme_rule_id: Some(v.rule_id),
            mneme_rule_kind: Some(v.kind),
            mneme_severity: Some(v.severity),
            mneme_replacement_hint: v.replacement_hint,
        });
    }

    (findings, suppressed)
}

pub(crate) fn load_guard_fleet_index(
    explicit: Option<&Path>,
) -> Result<Option<FleetLeafIndex>, String> {
    load_guard_fleet_index_with_ca(explicit, None)
}

fn load_guard_fleet_index_with_ca(
    explicit: Option<&Path>,
    ca_store: Option<&CaDiskStore>,
) -> Result<Option<FleetLeafIndex>, String> {
    if let Some(path) = explicit {
        let raw = fs::read(path)
            .map_err(|e| format!("failed to read fleet index {}: {e}", path.display()))?;
        let index = FleetLeafIndex::from_json_bytes(&raw)
            .map_err(|e| format!("invalid fleet index {}: {e}", path.display()))?;
        return Ok(Some(index));
    }

    if let Some(store) = ca_store
        && let Some(raw) =
            store.get_artifact_bytes(CaArtifactKind::FleetIndex, MAX_CA_FLEET_INDEX_BYTES)?
    {
        let index = FleetLeafIndex::from_json_bytes(&raw)
            .map_err(|e| format!("invalid CA fleet index: {e}"))?;
        return Ok(Some(index));
    }

    if let Some(env_path) = std::env::var_os("VEIN_FLEET_INDEX")
        && !env_path.is_empty()
    {
        let path = PathBuf::from(env_path);
        if path.is_file()
            && let Ok(raw) = fs::read(&path)
            && let Ok(index) = FleetLeafIndex::from_json_bytes(&raw)
        {
            return Ok(Some(index));
        }
    }

    Ok(None)
}

/// Default ambient path for the Valence verification proof cache (`~/.cache/vein/valence-proof-cache.json`).
pub(crate) fn default_valence_cache_path() -> Option<PathBuf> {
    std::env::var_os("HOME")
        .filter(|h| !h.is_empty())
        .map(|h| PathBuf::from(h).join(".cache/vein/valence-proof-cache.json"))
}

/// Load a [`ValenceProofCache`] from an explicit path (failing closed on error), or fall back
/// softly to `$VEIN_VALENCE_CACHE` and `~/.cache/vein/valence-proof-cache.json` when present.
pub(crate) fn load_optional_valence_cache(
    explicit: Option<&Path>,
) -> Result<Option<(PathBuf, ValenceProofCache)>, String> {
    load_optional_valence_cache_with_ca(explicit, None)
}

fn load_optional_valence_cache_with_ca(
    explicit: Option<&Path>,
    ca_store: Option<&CaDiskStore>,
) -> Result<Option<(PathBuf, ValenceProofCache)>, String> {
    if let Some(path) = explicit {
        let raw = fs::read(path)
            .map_err(|e| format!("failed to read Valence proof cache {}: {e}", path.display()))?;
        let cache = ValenceProofCache::from_json_bytes(&raw)
            .map_err(|e| format!("invalid Valence proof cache {}: {e}", path.display()))?;
        return Ok(Some((path.to_path_buf(), cache)));
    }

    if let Some(store) = ca_store
        && let Some(raw) =
            store.get_artifact_bytes(CaArtifactKind::ValenceCache, MAX_CA_VALENCE_CACHE_BYTES)?
    {
        let cache = ValenceProofCache::from_json_bytes(&raw)
            .map_err(|e| format!("invalid CA Valence proof cache: {e}"))?;
        return Ok(Some((
            store.artifact_ref_path(CaArtifactKind::ValenceCache),
            cache,
        )));
    }

    let ambient_candidates = [
        std::env::var_os("VEIN_VALENCE_CACHE")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from),
        default_valence_cache_path(),
    ];
    for path in ambient_candidates.into_iter().flatten() {
        if path.is_file()
            && let Ok(raw) = fs::read(&path)
            && let Ok(cache) = ValenceProofCache::from_json_bytes(&raw)
        {
            return Ok(Some((path, cache)));
        }
    }

    Ok(None)
}

fn load_guard_drift_probes_from_ca(
    ca_store: Option<&CaDiskStore>,
) -> Result<Option<DriftProbeCache>, String> {
    let Some(store) = ca_store else {
        return Ok(None);
    };
    let Some(raw) =
        store.get_artifact_bytes(CaArtifactKind::DriftProbes, MAX_CA_DRIFT_PROBES_BYTES)?
    else {
        return Ok(None);
    };
    let label = store
        .artifact_ref_path(CaArtifactKind::DriftProbes)
        .display()
        .to_string();
    DriftProbeCache::from_json_bytes(&raw, &label).map(Some)
}

fn canonicalize_logical_path(path: &Path) -> PathBuf {
    if let Ok(canon) = fs::canonicalize(path) {
        return canon;
    }
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else if let Ok(cwd) = std::env::current_dir() {
        cwd.join(path)
    } else {
        path.to_path_buf()
    };
    let mut suffix: Vec<OsString> = Vec::new();
    let mut cursor = abs.as_path();
    while !cursor.exists() {
        let Some(name) = cursor.file_name() else {
            break;
        };
        suffix.push(name.to_os_string());
        let Some(parent) = cursor.parent() else {
            break;
        };
        cursor = parent;
    }
    let mut base = canonical_or_self(cursor);
    for comp in suffix.into_iter().rev() {
        base.push(comp);
    }
    base
}

fn resolve_guard_repo_context(
    file: &Path,
    explicit_repo: Option<&Path>,
) -> Result<(PathBuf, String, String), String> {
    let file_canon = canonicalize_logical_path(file);
    let repo_root = if let Some(dir) = explicit_repo {
        if !dir.is_dir() {
            return Err(format!("--repo path is not a directory: {}", dir.display()));
        }
        canonical_or_self(dir)
    } else {
        discover_enclosing_repo_root(&file_canon)
    };

    let repo_name = resolve_repo_name(&repo_root);
    let rel_path = file_canon
        .strip_prefix(&repo_root)
        .ok()
        .map(normalize_path_slashes)
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| {
            file_canon
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_else(|| normalize_path_slashes(&file_canon))
        });

    Ok((repo_root, repo_name, rel_path))
}

fn discover_enclosing_repo_root(file_canon: &Path) -> PathBuf {
    let parent = file_canon
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let mut cursor = Some(parent);
    let mut cargo_root: Option<PathBuf> = None;
    while let Some(dir) = cursor {
        if dir.join(".git").exists() {
            return dir.to_path_buf();
        }
        if dir.join("Cargo.toml").is_file() {
            cargo_root = Some(dir.to_path_buf());
        }
        cursor = dir.parent();
    }
    cargo_root.unwrap_or_else(|| parent.to_path_buf())
}

fn normalize_path_slashes(path: &Path) -> String {
    path.to_string_lossy().replace('\\', "/")
}

fn kamacite_function_address(entry: &FleetLeafEntry) -> String {
    let seed = format!(
        "kamacite:fn:{}:{}:{}",
        entry.crate_name, entry.qualified_path, entry.ast_hash
    );
    blake3::hash(seed.as_bytes()).to_hex().to_string()
}

fn kamacite_type_address(entry: &FleetTypeEntry) -> String {
    let seed = format!(
        "kamacite:type:{}:{}:{}",
        entry.crate_name, entry.qualified_path, entry.shape_hash
    );
    blake3::hash(seed.as_bytes()).to_hex().to_string()
}

fn canonical_import_for_leaf_entry(entry: &FleetLeafEntry) -> String {
    match entry.unit_kind {
        UnitKind::Method => {
            if let Some((owner, _)) = entry.qualified_path.rsplit_once("::") {
                format!("use {owner}")
            } else {
                format!("use {}", entry.qualified_path)
            }
        }
        _ => format!("use {}", entry.qualified_path),
    }
}

struct GuardDuplicateContext<'a> {
    lang: SourceLanguage,
    repo_name: &'a str,
    rel_path: &'a str,
    source: &'a str,
    index: &'a FleetLeafIndex,
    decisions: Option<&'a MnemeDecisionFilter>,
    valence_cache: Option<&'a ValenceProofCache>,
}

fn check_guard_duplicates(ctx: &GuardDuplicateContext<'_>) -> (Vec<GuardFinding>, usize) {
    let check_cfg = OctetSeamCheckConfig {
        analysis: AnalysisConfig {
            test_policy: TestPolicy::ExcludeTests,
            ..AnalysisConfig::default()
        },
        include_type_shapes: true,
        ..OctetSeamCheckConfig::default()
    };
    let sources = vec![(
        ctx.repo_name.to_owned(),
        ctx.rel_path.to_owned(),
        ctx.source.to_owned(),
    )];
    let diagnostics = check_sources_against_fleet_index(&sources, ctx.index, &check_cfg);

    let mut fn_lookup: BTreeMap<(&str, &str), &FleetLeafEntry> = BTreeMap::new();
    for entry in &ctx.index.entries {
        fn_lookup
            .entry((entry.package_name.as_str(), entry.qualified_path.as_str()))
            .or_insert(entry);
    }
    let mut type_lookup: BTreeMap<(&str, &str), &FleetTypeEntry> = BTreeMap::new();
    for entry in &ctx.index.type_entries {
        type_lookup
            .entry((entry.package_name.as_str(), entry.qualified_path.as_str()))
            .or_insert(entry);
    }

    let mut findings = Vec::new();
    let mut suppressed = 0usize;

    for diag in diagnostics {
        let (crate_name, canonical_import, kamacite_addr) =
            resolve_fleet_entry_metadata(&diag, &fn_lookup, &type_lookup);

        if let Some(filter) = ctx.decisions
            && is_duplicate_suppressed(filter, &diag, kamacite_addr.as_deref())
        {
            suppressed += 1;
            continue;
        }

        let matched_entry = fn_lookup
            .get(&(
                diag.counterpart_repo.as_str(),
                diag.counterpart_symbol.as_str(),
            ))
            .copied();
        let delegation_repair = if ctx.lang == SourceLanguage::Rust {
            matched_entry.and_then(|entry| {
                plan_fleet_primitive_delegation_repair(
                    ctx.source,
                    &diag.symbol,
                    diag.start_line,
                    entry,
                )
            })
        } else {
            None
        };
        let provenance_badges = matched_entry.and_then(|entry| {
            ctx.valence_cache
                .and_then(|cache| cache.lookup_for_fleet_entry(entry))
        });
        let message = match &provenance_badges {
            Some(badges) => format!("{} [valence: {}]", diag.message, badges.summary_line),
            None => diag.message,
        };

        findings.push(GuardFinding {
            kind: "duplicate-primitive".to_owned(),
            symbol: diag.symbol,
            line: diag.start_line,
            end_line: Some(diag.end_line),
            message,
            canonical_import: Some(canonical_import),
            crate_name: Some(crate_name),
            package_name: Some(diag.counterpart_repo),
            canonical_symbol: Some(diag.counterpart_symbol),
            canonical_path: Some(diag.counterpart_path),
            kamacite_function_address: kamacite_addr,
            mir_hash: matched_entry.and_then(|entry| entry.mir_hash.clone()),
            jaccard: Some(diag.jaccard),
            counterexample: None,
            full_input_witness: None,
            repair_kind: delegation_repair
                .as_ref()
                .map(|_| "delegate-fleet-primitive".to_owned()),
            suggested_repair: delegation_repair.map(|r| GuardRepairSpan {
                start_byte: r.start_byte,
                end_byte: r.end_byte,
                replacement: r.replacement,
                description: r.description,
            }),
            lean_verified: None,
            effect_mask: matched_entry.map(|entry| entry.effect_mask),
            effect_names: matched_entry.map(|entry| {
                effect_names(entry.effect_mask)
                    .into_iter()
                    .map(str::to_owned)
                    .collect()
            }),
            effect_witness_chain: matched_entry.and_then(|entry| entry.effect_witness.clone()),
            onix_replacement_hint: None,
            provenance_badges,
            mneme_rule_id: None,
            mneme_rule_kind: None,
            mneme_severity: None,
            mneme_replacement_hint: None,
        });
    }

    (findings, suppressed)
}

fn load_dylint_shell_scopes(repo_root: &Path) -> Vec<String> {
    const MAX_DYLINT_BYTES: u64 = 256 * 1024;
    let dylint_path = repo_root.join("dylint.toml");
    let Ok(meta) = std::fs::symlink_metadata(&dylint_path) else {
        return Vec::new();
    };
    if meta.file_type().is_symlink() || !meta.is_file() || meta.len() > MAX_DYLINT_BYTES {
        return Vec::new();
    }
    let Ok(file) = crate::ca_store::open_options_no_follow()
        .read(true)
        .open(&dylint_path)
    else {
        return Vec::new();
    };
    let Ok(opened_meta) = file.metadata() else {
        return Vec::new();
    };
    if !opened_meta.is_file() || opened_meta.len() > MAX_DYLINT_BYTES {
        return Vec::new();
    }
    let mut text = String::new();
    if file
        .take(MAX_DYLINT_BYTES.saturating_add(1))
        .read_to_string(&mut text)
        .is_err()
        || (text.len() as u64) > MAX_DYLINT_BYTES
    {
        return Vec::new();
    }
    parse_dylint_shell_source_scopes(&text)
}

fn check_guard_effect_leaks(
    repo_name: &str,
    rel_path: &str,
    source: &str,
    fleet_index: Option<&FleetLeafIndex>,
    precomputed_effects: Option<&BTreeMap<String, (u32, Option<String>)>>,
    decisions: Option<&MnemeDecisionFilter>,
) -> (Vec<GuardFinding>, usize) {
    let Ok(summaries) = extract_file_effects(rel_path, source) else {
        return (Vec::new(), 0);
    };
    let owned_effects;
    let external_effects = if let Some(cached) = precomputed_effects {
        cached
    } else {
        owned_effects = fleet_index
            .map(FleetLeafIndex::effect_map)
            .unwrap_or_default();
        &owned_effects
    };
    let transitive = compute_transitive_effects(&summaries, external_effects);

    let mut leaks: Vec<_> = transitive
        .into_values()
        .filter(|res| (res.transitive_mask & EffectMask::CORE_LEAK_MASK) != 0)
        .collect();
    leaks.sort_by(|a, b| {
        (a.start_line, a.end_line, a.symbol.as_str()).cmp(&(
            b.start_line,
            b.end_line,
            b.symbol.as_str(),
        ))
    });

    let mut findings = Vec::new();
    let mut suppressed = 0usize;
    for res in leaks {
        if let Some(filter) = decisions
            && filter.matches_site(repo_name, rel_path, &res.symbol)
        {
            suppressed += 1;
            continue;
        }
        let leak_mask = res.transitive_mask & EffectMask::CORE_LEAK_MASK;
        let names: Vec<String> = effect_names(leak_mask)
            .into_iter()
            .map(str::to_owned)
            .collect();
        let replacement_hint = suggest_onix_replacement(leak_mask).map(str::to_owned);
        let is_transitive = (res.direct_mask & EffectMask::CORE_LEAK_MASK) == 0;
        let origin = if is_transitive {
            "transitive"
        } else {
            "direct"
        };
        let witness_note = res
            .witness_chain
            .as_deref()
            .map(|w| format!(" via `{w}`"))
            .unwrap_or_default();
        let hint_note = replacement_hint
            .as_deref()
            .map(|h| format!("; {h}"))
            .unwrap_or_default();

        findings.push(GuardFinding {
            kind: "effect-leak".to_owned(),
            symbol: res.symbol.clone(),
            line: res.start_line,
            end_line: Some(res.end_line),
            message: format!(
                "{origin} effect leak [{}] in pure scope `{}`{witness_note}{hint_note}",
                names.join(", "),
                res.symbol
            ),
            canonical_import: None,
            crate_name: None,
            package_name: None,
            canonical_symbol: None,
            canonical_path: None,
            kamacite_function_address: None,
            mir_hash: None,
            jaccard: None,
            counterexample: None,
            full_input_witness: None,
            repair_kind: None,
            suggested_repair: None,
            lean_verified: None,
            effect_mask: Some(leak_mask),
            effect_names: Some(names),
            effect_witness_chain: res.witness_chain,
            onix_replacement_hint: replacement_hint,
            provenance_badges: None,
            mneme_rule_id: None,
            mneme_rule_kind: None,
            mneme_severity: None,
            mneme_replacement_hint: None,
        });
    }

    (findings, suppressed)
}

fn resolve_fleet_entry_metadata(
    diag: &OctetSeamDiagnostic,
    fn_lookup: &BTreeMap<(&str, &str), &FleetLeafEntry>,
    type_lookup: &BTreeMap<(&str, &str), &FleetTypeEntry>,
) -> (String, String, Option<String>) {
    let key = (
        diag.counterpart_repo.as_str(),
        diag.counterpart_symbol.as_str(),
    );
    if let Some(entry) = fn_lookup.get(&key) {
        return (
            entry.crate_name.clone(),
            canonical_import_for_leaf_entry(entry),
            Some(kamacite_function_address(entry)),
        );
    }
    if let Some(entry) = type_lookup.get(&key) {
        return (
            entry.crate_name.clone(),
            format!("use {}", entry.qualified_path),
            Some(kamacite_type_address(entry)),
        );
    }
    let fallback_crate = diag
        .counterpart_symbol
        .split("::")
        .next()
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .unwrap_or_else(|| diag.counterpart_repo.replace('-', "_"));
    (
        fallback_crate,
        format!("use {}", diag.counterpart_symbol),
        None,
    )
}

fn is_duplicate_suppressed(
    filter: &MnemeDecisionFilter,
    diag: &OctetSeamDiagnostic,
    kamacite_addr: Option<&str>,
) -> bool {
    if filter.matches_site(&diag.repo, &diag.path, &diag.symbol)
        || filter.matches_site(
            &diag.counterpart_repo,
            &diag.counterpart_path,
            &diag.counterpart_symbol,
        )
    {
        return true;
    }
    kamacite_addr.is_some_and(|addr| filter.matches_cluster_id(addr))
}

struct GuardDriftContext<'a> {
    repo_root: &'a Path,
    repo_name: &'a str,
    rel_path: &'a str,
    source: &'a str,
    verify_lean: bool,
    fleet_index: Option<&'a FleetLeafIndex>,
    drift_probes: Option<&'a DriftProbeCache>,
    decisions: Option<&'a MnemeDecisionFilter>,
    valence_cache: Option<&'a ValenceProofCache>,
}

fn check_guard_weaker_drift(
    ctx: &GuardDriftContext<'_>,
) -> Result<(Vec<GuardFinding>, usize), String> {
    // Fast-path: index the edited file first; if it has no pure indexable functions,
    // skip walking the repository and fleet-index drift comparisons entirely.
    let edited_entries = index_algo_functions_in_file(
        ctx.repo_name,
        ctx.rel_path,
        ctx.source,
        GUARD_DRIFT_MIN_NODES,
    );
    if edited_entries.is_empty() {
        return Ok((Vec::new(), 0));
    }

    let edited_groups = group_indexed_algo_functions(edited_entries);
    let edited_param_counts: BTreeSet<usize> = edited_groups.keys().map(|(pc, _)| *pc).collect();

    let rust_only = BTreeSet::from([SourceLanguage::Rust]);
    let walk_opts = WalkOptions {
        include_tests: false,
        excludes: Vec::new(),
    };
    let walked = if ctx.repo_root.is_dir() {
        walk_source_files(ctx.repo_root, &walk_opts, &rust_only)?
    } else {
        Vec::new()
    };

    let mut sources: Vec<(String, String, String)> = Vec::with_capacity(walked.len() + 1);
    let mut saw_edited = false;
    for (file, _) in walked {
        if file.rel_path == ctx.rel_path {
            sources.push((
                ctx.repo_name.to_owned(),
                ctx.rel_path.to_owned(),
                ctx.source.to_owned(),
            ));
            saw_edited = true;
        } else {
            sources.push((ctx.repo_name.to_owned(), file.rel_path, file.source));
        }
    }
    if !saw_edited {
        sources.push((
            ctx.repo_name.to_owned(),
            ctx.rel_path.to_owned(),
            ctx.source.to_owned(),
        ));
    }

    let mut out = Vec::new();
    let mut suppressed = 0usize;
    let mut seen_sites: BTreeSet<(String, String, usize, String)> = BTreeSet::new();

    // 2a. Enclosing-repo weaker semantic-drift comparison (requires >= 2 Rust files).
    if sources.len() >= 2 {
        let all_entries: Vec<_> = sources
            .par_iter()
            .flat_map(|(r, p, src)| index_algo_functions_in_file(r, p, src, GUARD_DRIFT_MIN_NODES))
            .collect();
        let mut groups = group_indexed_algo_functions(all_entries);
        groups.retain(|(param_count, _), _| edited_param_counts.contains(param_count));

        let raw_candidates =
            find_semantic_drift_candidates_from_groups(&groups, &SemanticDriftConfig::default());

        let oriented_candidates: Vec<DriftCandidate> = raw_candidates
            .into_iter()
            .filter_map(|cand| orient_candidate_for_edited_file(cand, ctx.repo_name, ctx.rel_path))
            .collect();

        if !oriented_candidates.is_empty() {
            let lean_bin = if ctx.verify_lean {
                Some(crate::resolve_lean_binary()?)
            } else {
                None
            };

            let mut drift_findings: Vec<(SemanticDriftFinding, Option<bool>)> = Vec::new();
            for cand in &oriented_candidates {
                if is_length_constant_only_diff(&cand.canonical_ir, &cand.drift_ir) {
                    continue;
                }
                if !has_domain_name_affinity(
                    &cand.canonical_sites,
                    &cand.drift_sites,
                    &cand.shared_names,
                ) {
                    continue;
                }

                let Some(eval) =
                    evaluate_guard_drift_candidate(cand, lean_bin.as_deref(), ctx.drift_probes)
                else {
                    continue;
                };

                if eval.relation != DriftRelation::StrictlyWeaker {
                    continue;
                }

                let effective_witness = eval
                    .counterexample
                    .as_deref()
                    .or(eval.full_input_witness.as_deref());
                let high_confidence =
                    is_high_confidence_drift_with_affinity(&DriftConfidenceInput {
                        relation: eval.relation,
                        canonical_ir: &cand.canonical_ir,
                        drift_ir: &cand.drift_ir,
                        shared_names: &cand.shared_names,
                        canonical_sites: &cand.canonical_sites,
                        drift_sites: &cand.drift_sites,
                        counterexample: effective_witness,
                        include_cross_domain: false,
                    }) || (effective_witness.is_some()
                        && has_domain_name_affinity(
                            &cand.canonical_sites,
                            &cand.drift_sites,
                            &cand.shared_names,
                        ));

                drift_findings.push((
                    SemanticDriftFinding {
                        canonical_algo_hash: cand.canonical_algo_hash.clone(),
                        drift_algo_hash: cand.drift_algo_hash.clone(),
                        relation: eval.relation,
                        signature_key: cand.signature_key.clone(),
                        shared_names: cand.shared_names.clone(),
                        token_similarity: cand.token_similarity,
                        canonical_ir: cand.canonical_ir.clone(),
                        drift_ir: cand.drift_ir.clone(),
                        canonical_sites: cand.canonical_sites.clone(),
                        drift_sites: cand.drift_sites.clone(),
                        counterexample: eval.counterexample,
                        full_input_witness: eval.full_input_witness,
                        high_confidence,
                    },
                    eval.lean_verified,
                ));
            }

            let raw_findings: Vec<SemanticDriftFinding> =
                drift_findings.iter().map(|(f, _)| f.clone()).collect();
            let repair_plans = plan_semantic_drift_repairs(&raw_findings, &sources);
            let mut repairs_by_site: BTreeMap<(&str, &str, usize, &str), &RustDriftRepairPlan> =
                BTreeMap::new();
            for plan in &repair_plans {
                repairs_by_site.insert(
                    (
                        plan.repo.as_str(),
                        plan.path.as_str(),
                        plan.line,
                        plan.symbol.as_str(),
                    ),
                    plan,
                );
            }

            for (finding, lean_verified) in &drift_findings {
                let Some(canonical) = finding.canonical_sites.first() else {
                    continue;
                };
                for site in &finding.drift_sites {
                    if site.repo != ctx.repo_name || site.path != ctx.rel_path {
                        continue;
                    }
                    if !seen_sites.insert((
                        site.repo.clone(),
                        site.path.clone(),
                        site.line,
                        site.symbol.clone(),
                    )) {
                        continue;
                    }

                    if let Some(filter) = ctx.decisions
                        && is_drift_suppressed(filter, finding, site, canonical)
                    {
                        suppressed += 1;
                        continue;
                    }

                    let repair = repairs_by_site.get(&(
                        site.repo.as_str(),
                        site.path.as_str(),
                        site.line,
                        site.symbol.as_str(),
                    ));

                    let witness_note = finding
                        .full_input_witness
                        .as_deref()
                        .map(|w| format!("; witness={w:?}"))
                        .unwrap_or_default();
                    let repair_note = repair
                        .map(|r| format!("; suggested repair: `{}`", r.edit.replacement))
                        .unwrap_or_default();

                    out.push(GuardFinding {
                        kind: "weaker-drift".to_owned(),
                        symbol: site.symbol.clone(),
                        line: site.line,
                        end_line: None,
                        message: format!(
                            "function `{}` is strictly weaker than canonical `{}` at {}:{}{witness_note}{repair_note}",
                            site.symbol, canonical.symbol, canonical.path, canonical.line
                        ),
                        canonical_import: None,
                        crate_name: None,
                        package_name: None,
                        canonical_symbol: Some(canonical.symbol.clone()),
                        canonical_path: Some(canonical.path.clone()),
                        kamacite_function_address: None,
                        mir_hash: None,
                        jaccard: Some(finding.token_similarity),
                        counterexample: finding.counterexample.clone(),
                        full_input_witness: finding.full_input_witness.clone(),
                        repair_kind: repair.map(|r| r.repair_kind.clone()),
                        suggested_repair: repair.map(|r| GuardRepairSpan {
                            start_byte: r.edit.start_byte,
                            end_byte: r.edit.end_byte,
                            replacement: r.edit.replacement.clone(),
                            description: r.edit.description.clone(),
                        }),
                        lean_verified: *lean_verified,
                        effect_mask: None,
                        effect_names: None,
                        effect_witness_chain: None,
                        onix_replacement_hint: None,
                        provenance_badges: None,
                        mneme_rule_id: None,
                        mneme_rule_kind: None,
                        mneme_severity: None,
                        mneme_replacement_hint: None,
                    });
                }
            }
        }
    }

    // 2b. Cross-repo weaker semantic-drift comparison against IR-enriched FleetLeafIndex
    //     (works even when `--repo` contains only 1 file!).
    if let Some(index) = ctx.fleet_index {
        let fleet_matches = find_fleet_drift_candidates_for_source(
            ctx.repo_name,
            ctx.rel_path,
            ctx.source,
            index,
            GUARD_DRIFT_MIN_NODES,
        );
        let edited_only = vec![(
            ctx.repo_name.to_owned(),
            ctx.rel_path.to_owned(),
            ctx.source.to_owned(),
        )];
        for m in fleet_matches {
            let site_key = (
                m.edited_site.repo.clone(),
                m.edited_site.path.clone(),
                m.edited_site.line,
                m.edited_site.symbol.clone(),
            );
            if seen_sites.contains(&site_key) {
                continue;
            }
            let (Some(canon_algo_hash), Some(canon_ir)) = (
                m.canonical_entry.algo_hash.as_deref(),
                m.canonical_entry.canonical_ir.as_deref(),
            ) else {
                continue;
            };
            let Some((counterexample, full_input_witness)) =
                classify_static_weaker_drift(canon_ir, &m.edited_ir)
            else {
                continue;
            };

            let canonical_site = DriftSite {
                repo: m.canonical_entry.package_name.clone(),
                path: m.canonical_entry.source_path.clone(),
                symbol: m.canonical_entry.qualified_path.clone(),
                line: m.canonical_entry.start_line,
            };
            let synthetic_finding = SemanticDriftFinding {
                canonical_algo_hash: canon_algo_hash.to_owned(),
                drift_algo_hash: m.edited_algo_hash.clone(),
                relation: DriftRelation::StrictlyWeaker,
                signature_key: m.signature_key.clone(),
                shared_names: m.shared_names.clone(),
                token_similarity: m.token_similarity,
                canonical_ir: canon_ir.to_owned(),
                drift_ir: m.edited_ir.clone(),
                canonical_sites: vec![canonical_site.clone()],
                drift_sites: vec![m.edited_site.clone()],
                counterexample: counterexample.clone(),
                full_input_witness: full_input_witness.clone(),
                high_confidence: true,
            };

            seen_sites.insert(site_key);
            let kamacite_addr = kamacite_function_address(&m.canonical_entry);
            if let Some(filter) = ctx.decisions
                && (is_drift_suppressed(
                    filter,
                    &synthetic_finding,
                    &m.edited_site,
                    &canonical_site,
                ) || filter.matches_cluster_id(&kamacite_addr))
            {
                suppressed += 1;
                continue;
            }

            let repair_plans =
                plan_semantic_drift_repairs(std::slice::from_ref(&synthetic_finding), &edited_only);
            let (repair_kind, suggested_repair) =
                if let Some(plan) = repair_plans.into_iter().next() {
                    (
                        Some(plan.repair_kind),
                        Some(GuardRepairSpan {
                            start_byte: plan.edit.start_byte,
                            end_byte: plan.edit.end_byte,
                            replacement: plan.edit.replacement,
                            description: plan.edit.description,
                        }),
                    )
                } else if let Some(deleg) = plan_fleet_primitive_delegation_repair(
                    ctx.source,
                    &m.edited_site.symbol,
                    m.edited_site.line,
                    &m.canonical_entry,
                ) {
                    (
                        Some("delegate-fleet-primitive".to_owned()),
                        Some(GuardRepairSpan {
                            start_byte: deleg.start_byte,
                            end_byte: deleg.end_byte,
                            replacement: deleg.replacement,
                            description: deleg.description,
                        }),
                    )
                } else {
                    (None, None)
                };

            let canonical_import = canonical_import_for_leaf_entry(&m.canonical_entry);
            let witness_note = full_input_witness
                .as_deref()
                .map(|w| format!("; witness={w:?}"))
                .unwrap_or_default();
            let repair_note = suggested_repair
                .as_ref()
                .map(|r| format!("; suggested repair: `{}`", r.replacement))
                .unwrap_or_default();

            let provenance_badges = ctx
                .valence_cache
                .and_then(|cache| cache.lookup_for_fleet_entry(&m.canonical_entry));
            let valence_note = provenance_badges
                .as_ref()
                .map(|b| format!(" [valence: {}]", b.summary_line))
                .unwrap_or_default();

            out.push(GuardFinding {
                kind: "weaker-drift".to_owned(),
                symbol: m.edited_site.symbol.clone(),
                line: m.edited_site.line,
                end_line: None,
                message: format!(
                    "function `{}` is strictly weaker than canonical `{}` ({}:{}){witness_note}{repair_note}{valence_note}",
                    m.edited_site.symbol,
                    m.canonical_entry.qualified_path,
                    m.canonical_entry.source_path,
                    m.canonical_entry.start_line
                ),
                canonical_import: Some(canonical_import),
                crate_name: Some(m.canonical_entry.crate_name.clone()),
                package_name: Some(m.canonical_entry.package_name.clone()),
                canonical_symbol: Some(m.canonical_entry.qualified_path.clone()),
                canonical_path: Some(m.canonical_entry.source_path.clone()),
                kamacite_function_address: Some(kamacite_addr),
                mir_hash: m.canonical_entry.mir_hash.clone(),
                jaccard: Some(m.token_similarity),
                counterexample,
                full_input_witness,
                repair_kind,
                suggested_repair,
                lean_verified: None,
                effect_mask: Some(m.canonical_entry.effect_mask),
                effect_names: Some(
                    effect_names(m.canonical_entry.effect_mask)
                        .into_iter()
                        .map(str::to_owned)
                        .collect(),
                ),
                effect_witness_chain: m.canonical_entry.effect_witness.clone(),
                onix_replacement_hint: None,
                provenance_badges,
                mneme_rule_id: None,
                mneme_rule_kind: None,
                mneme_severity: None,
                mneme_replacement_hint: None,
            });
        }
    }

    Ok((out, suppressed))
}

fn check_guard_nickel_weaker_drift(
    repo_root: &Path,
    repo_name: &str,
    rel_path: &str,
    source: &str,
    decisions: Option<&MnemeDecisionFilter>,
) -> Result<(Vec<GuardFinding>, usize), String> {
    // Fast-path: if the edited `.ncl` file defines no anchored regex contracts, skip walking.
    let edited_contracts = extract_nickel_regex_contracts(repo_name, rel_path, source);
    if edited_contracts.is_empty() {
        return Ok((Vec::new(), 0));
    }

    let nickel_only = BTreeSet::from([SourceLanguage::Nickel]);
    let walk_opts = WalkOptions {
        include_tests: false,
        excludes: Vec::new(),
    };
    let walked = if repo_root.is_dir() {
        walk_source_files(repo_root, &walk_opts, &nickel_only)?
    } else {
        Vec::new()
    };

    let mut sibling_sources: Vec<(String, String, String)> = Vec::with_capacity(walked.len() + 1);
    let mut saw_edited = false;
    for (file, _) in walked {
        if file.rel_path == rel_path {
            sibling_sources.push((repo_name.to_owned(), rel_path.to_owned(), source.to_owned()));
            saw_edited = true;
        } else {
            sibling_sources.push((repo_name.to_owned(), file.rel_path, file.source));
        }
    }
    if !saw_edited {
        sibling_sources.push((repo_name.to_owned(), rel_path.to_owned(), source.to_owned()));
    }

    let mut out = Vec::new();
    let mut suppressed = 0usize;
    let mut seen_sites: BTreeSet<(String, String, usize, String)> = BTreeSet::new();

    let mut absorb = |drift_findings: Vec<NickelContractDriftFinding>| {
        for f in drift_findings {
            if f.relation != DriftRelation::StrictlyWeaker {
                continue;
            }
            if f.drift_repo != repo_name || f.drift_path != rel_path {
                continue;
            }
            let site_key = (
                f.drift_repo.clone(),
                f.drift_path.clone(),
                f.drift_line,
                f.drift_symbol.clone(),
            );
            if !seen_sites.insert(site_key) {
                continue;
            }
            if let Some(filter) = decisions
                && (filter.matches_site(&f.drift_repo, &f.drift_path, &f.drift_symbol)
                    || filter.matches_site(
                        &f.canonical_repo,
                        &f.canonical_path,
                        &f.canonical_symbol,
                    ))
            {
                suppressed += 1;
                continue;
            }
            let repair =
                plan_nickel_regex_repair(source, &f.drift_symbol, f.drift_line, &f.canonical_regex);
            let repair_note = repair
                .as_ref()
                .map(|r| format!("; suggested repair: `{}`", r.replacement))
                .unwrap_or_default();
            out.push(GuardFinding {
                kind: "weaker-drift".to_owned(),
                symbol: f.drift_symbol.clone(),
                line: f.drift_line,
                end_line: None,
                message: format!(
                    "Nickel contract `{}` (`{}`) is strictly weaker than canonical `{}` (`{}`) at {}:{}; witness={:?}{repair_note}",
                    f.drift_symbol,
                    f.drift_regex,
                    f.canonical_symbol,
                    f.canonical_regex,
                    f.canonical_path,
                    f.canonical_line,
                    f.witness,
                ),
                canonical_import: None,
                crate_name: None,
                package_name: None,
                canonical_symbol: Some(f.canonical_symbol),
                canonical_path: Some(f.canonical_path),
                kamacite_function_address: None,
                mir_hash: None,
                jaccard: None,
                counterexample: None,
                full_input_witness: Some(f.witness),
                repair_kind: repair.as_ref().map(|_| "tighten-nickel-regex".to_owned()),
                suggested_repair: repair.map(|r| GuardRepairSpan {
                    start_byte: r.start_byte,
                    end_byte: r.end_byte,
                    replacement: r.replacement,
                    description: r.description,
                }),
                lean_verified: None,
                effect_mask: None,
                effect_names: None,
                effect_witness_chain: None,
                onix_replacement_hint: None,
                provenance_badges: None,
                mneme_rule_id: None,
                mneme_rule_kind: None,
                mneme_severity: None,
                mneme_replacement_hint: None,
            });
        }
    };

    // (a) Compare against sibling `.ncl` files in `repo_root` (prefer repo canonicals first).
    if sibling_sources.len() >= 2 {
        let sibling_report = find_nickel_contract_drifts(&sibling_sources);
        absorb(sibling_report.findings);
    }

    // (b) Compare against built-in canonical lowercase domain baselines so even a 1-file
    //     repo or `--stdin` pre-write check catches `^[0-9a-fA-F]{64}$` immediately.
    let builtin_sources = vec![
        (repo_name.to_owned(), rel_path.to_owned(), source.to_owned()),
        (
            BUILTIN_CANONICAL_NICKEL_REPO.to_owned(),
            BUILTIN_CANONICAL_NICKEL_PATH.to_owned(),
            BUILTIN_CANONICAL_NICKEL_SOURCE.to_owned(),
        ),
    ];
    let builtin_report = find_nickel_contract_drifts(&builtin_sources);
    absorb(builtin_report.findings);

    Ok((out, suppressed))
}

/// Ensure the edited file's site(s) are on the `drift` side and the canonical codebase's
/// site(s) are on the `canonical` side, returning `None` if the candidate does not involve
/// the edited file at all.
fn orient_candidate_for_edited_file(
    mut cand: DriftCandidate,
    repo_name: &str,
    rel_path: &str,
) -> Option<DriftCandidate> {
    let is_edited = |s: &DriftSite| s.repo == repo_name && s.path == rel_path;
    let drift_has_edited = cand.drift_sites.iter().any(is_edited);
    let canon_has_edited = cand.canonical_sites.iter().any(is_edited);

    if drift_has_edited {
        // Keep orientation when the edited file is already on the drift side and at least
        // one canonical site exists outside (or alongside) it.
        if cand.canonical_sites.iter().any(|s| !is_edited(s)) {
            return Some(cand);
        }
        return None;
    }

    if canon_has_edited && cand.drift_sites.iter().any(|s| !is_edited(s)) {
        std::mem::swap(&mut cand.canonical_algo_hash, &mut cand.drift_algo_hash);
        std::mem::swap(&mut cand.canonical_sites, &mut cand.drift_sites);
        std::mem::swap(&mut cand.canonical_ir, &mut cand.drift_ir);
        std::mem::swap(
            &mut cand.left_implies_right_lean,
            &mut cand.right_implies_left_lean,
        );
        return Some(cand);
    }

    None
}

struct GuardDriftEval {
    relation: DriftRelation,
    counterexample: Option<String>,
    full_input_witness: Option<String>,
    lean_verified: Option<bool>,
}

fn evaluate_guard_drift_candidate(
    cand: &DriftCandidate,
    lean_bin: Option<&Path>,
    drift_probes: Option<&DriftProbeCache>,
) -> Option<GuardDriftEval> {
    if let Some(cache) = drift_probes {
        let fp = drift_probe_fingerprint(cand);
        if let Some(verdict) = cache.get(&fp) {
            if verdict.equiv_ok {
                return None;
            }
            let relation = classify_drift_probes(
                false,
                verdict.left_implies_right,
                verdict.right_implies_left,
            );
            if relation != DriftRelation::StrictlyWeaker {
                return Some(GuardDriftEval {
                    relation,
                    counterexample: None,
                    full_input_witness: None,
                    lean_verified: Some(true),
                });
            }
            let full_input_witness = synthesize_full_input_witness(
                &cand.canonical_ir,
                &cand.drift_ir,
                verdict.counterexample.as_deref(),
            );
            return Some(GuardDriftEval {
                relation,
                counterexample: verdict.counterexample.clone(),
                full_input_witness,
                lean_verified: Some(true),
            });
        }
    }

    if let Some(lean) = lean_bin {
        let (equiv_ok, _) = run_lean_probe_stdin(lean, &cand.equiv_probe_lean);
        if equiv_ok {
            return None;
        }
        let left_imp_right = cand
            .left_implies_right_lean
            .as_deref()
            .is_some_and(|src| run_lean_probe_stdin(lean, src).0);
        let right_imp_left = cand
            .right_implies_left_lean
            .as_deref()
            .is_some_and(|src| run_lean_probe_stdin(lean, src).0);
        let relation = classify_drift_probes(false, left_imp_right, right_imp_left);
        if relation != DriftRelation::StrictlyWeaker {
            return Some(GuardDriftEval {
                relation,
                counterexample: None,
                full_input_witness: None,
                lean_verified: Some(true),
            });
        }
        let counterexample = cand.pointwise_cex_lean.as_deref().and_then(|src| {
            let (ok, out) = run_lean_probe_stdin(lean, src);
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
        return Some(GuardDriftEval {
            relation,
            counterexample,
            full_input_witness,
            lean_verified: Some(true),
        });
    }

    // Fast static path (<30ms, zero subprocesses): detect known strictly-weaker validator
    // patterns and synthesize their concrete full-input witness.
    classify_static_weaker_drift(&cand.canonical_ir, &cand.drift_ir).map(|(cex, witness)| {
        GuardDriftEval {
            relation: DriftRelation::StrictlyWeaker,
            counterexample: cex,
            full_input_witness: witness,
            lean_verified: None,
        }
    })
}

fn ir_is_lowercase_hex(ir: &str) -> bool {
    ir.contains("is_ascii_lower_hex")
        || (ir.contains("is_ascii_hexdigit") && ir.contains("is_ascii_uppercase"))
        || (ir.contains("byte(97)") && ir.contains("byte(102)"))
}

fn ir_allows_uppercase_hex(ir: &str) -> bool {
    !ir_is_lowercase_hex(ir)
        && (ir.contains("is_ascii_hexdigit")
            || (ir.contains("byte(65)") && ir.contains("byte(70)")))
}

fn ir_has_non_empty_guard(ir: &str) -> bool {
    ir.contains("(not (is_empty $P0))")
        || ir.contains("(ne (len $P0) int(0))")
        || ir.contains("(ne int(0) (len $P0))")
        || ir.contains("(gt (len $P0) int(0))")
        || ir.contains("(ge (len $P0) int(1))")
        || ir.contains("(lt int(0) (len $P0))")
        || ir.contains("(le int(1) (len $P0))")
}

fn classify_static_weaker_drift(
    canonical_ir: &str,
    drift_ir: &str,
) -> Option<(Option<String>, Option<String>)> {
    // 1. Lowercase-hex weakening: canonical enforces lowercase hex, edited accepts uppercase.
    if ir_is_lowercase_hex(canonical_ir) && ir_allows_uppercase_hex(drift_ir) {
        let cex = Some("b = 65 ('A')".to_owned());
        let witness = synthesize_full_input_witness(canonical_ir, drift_ir, cex.as_deref());
        return Some((cex, witness));
    }

    // 2. Missing non-empty guard: canonical rejects empty strings, edited accepts `""`.
    if ir_has_non_empty_guard(canonical_ir)
        && !ir_has_non_empty_guard(drift_ir)
        && !drift_ir.contains("(eq (len $P0)")
    {
        let witness = synthesize_full_input_witness(canonical_ir, drift_ir, None);
        return Some((None, witness));
    }

    // 3. Missing all-zero digest rejection guard (`(ne $B0 byte(48))`).
    let zero_guard = "(ne $B0 byte(48))";
    if canonical_ir.contains(zero_guard) && !drift_ir.contains(zero_guard) {
        let witness = synthesize_full_input_witness(canonical_ir, drift_ir, None);
        return Some((None, witness));
    }

    None
}

fn is_drift_suppressed(
    filter: &MnemeDecisionFilter,
    finding: &SemanticDriftFinding,
    site: &DriftSite,
    canonical: &DriftSite,
) -> bool {
    filter.matches_site(&site.repo, &site.path, &site.symbol)
        || filter.matches_site(&canonical.repo, &canonical.path, &canonical.symbol)
        || filter.matches_cluster_id(&finding.drift_algo_hash)
        || filter.matches_cluster_id(&finding.canonical_algo_hash)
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

fn emit_guard_report(report: &GuardReport, json: bool) -> Result<(), String> {
    let mut out = std::io::stdout().lock();
    if json {
        serde_json::to_writer_pretty(&mut out, &report.to_json())
            .map_err(|e| format!("failed to write JSON output: {e}"))?;
        writeln!(out).map_err(|e| format!("failed to write output: {e}"))?;
    } else if report.findings.is_empty() {
        writeln!(
            out,
            "vein guard [{}]: clean (0 findings, {}ms)",
            report.file, report.elapsed_ms
        )
        .map_err(|e| format!("failed to write output: {e}"))?;
    } else {
        writeln!(
            out,
            "vein guard [{}]: {} finding(s) ({} duplicate, {} weaker-drift, {} effect-leak, {} mneme-guard, {}ms)",
            report.file,
            report.findings.len(),
            report.duplicate_count,
            report.weaker_drift_count,
            report.effect_leak_count,
            report.mneme_guard_count,
            report.elapsed_ms
        )
        .map_err(|e| format!("failed to write output: {e}"))?;
        for f in &report.findings {
            writeln!(
                out,
                "  [{}] {}:{} `{}` — {}",
                f.kind, report.file, f.line, f.symbol, f.message
            )
            .map_err(|e| format!("failed to write output: {e}"))?;
            if let Some(import) = &f.canonical_import {
                writeln!(out, "    reuse: {import}")
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
            if let Some(badges) = &f.provenance_badges {
                writeln!(out, "    valence: {}", badges.summary_line)
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
            if let Some(chain) = &f.effect_witness_chain
                && f.kind == "effect-leak"
            {
                writeln!(out, "    witness-chain: {chain}")
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
            if let Some(hint) = &f.onix_replacement_hint {
                writeln!(out, "    hint: {hint}")
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
            if let Some(hint) = &f.mneme_replacement_hint {
                writeln!(out, "    hint: {hint}")
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
            if let Some(witness) = &f.full_input_witness {
                writeln!(out, "    witness: {witness:?}")
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
            if let Some(repair) = &f.suggested_repair {
                writeln!(out, "    repair: {}", repair.replacement)
                    .map_err(|e| format!("failed to write output: {e}"))?;
            }
        }
    }
    out.flush()
        .map_err(|e| format!("failed to flush output: {e}"))
}
