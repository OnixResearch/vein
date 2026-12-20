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

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use clap::Parser;
use rayon::prelude::*;
use vein_core::SourceLanguage;
use vein_core::algo_equiv::{group_indexed_algo_functions, index_algo_functions_in_file};
use vein_core::extract::check_lean_proof_soundness_tokens;
use vein_core::fleet_index::{FleetLeafEntry, FleetLeafIndex, FleetTypeEntry};
use vein_core::index::{AnalysisConfig, TestPolicy};
use vein_core::mneme::{MnemeDecisionFilter, parse_mneme_decisions_json};
use vein_core::normalize::UnitKind;
use vein_core::octet_api::{
    OctetSeamCheckConfig, OctetSeamDiagnostic, check_sources_against_fleet_index,
};
use vein_core::semantic_drift::{
    DriftCandidate, DriftConfidenceInput, DriftRelation, DriftSite, RustDriftRepairPlan,
    SemanticDriftConfig, SemanticDriftFinding, classify_drift_probes,
    find_semantic_drift_candidates_from_groups, has_domain_name_affinity,
    is_high_confidence_drift_with_affinity, is_length_constant_only_diff,
    parse_bv_decide_counterexample, plan_semantic_drift_repairs, synthesize_full_input_witness,
};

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

    /// Exit non-zero if any `duplicate-primitive` finding is reported.
    #[arg(long)]
    pub fail_on_duplicates: bool,

    /// Exit non-zero if any `weaker-drift` finding is reported.
    #[arg(long)]
    pub fail_on_weaker_drift: bool,

    /// Verify weaker-drift findings in Lean 4 via `lean --stdin`.
    #[arg(long)]
    pub verify_lean: bool,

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
}

/// One finding emitted by `vein guard`.
#[derive(Debug, Clone, PartialEq)]
pub struct GuardFinding {
    /// `"duplicate-primitive"` or `"weaker-drift"`.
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
    pub jaccard: Option<f64>,

    pub counterexample: Option<String>,
    pub full_input_witness: Option<String>,
    pub repair_kind: Option<String>,
    pub suggested_repair: Option<GuardRepairSpan>,
    pub lean_verified: Option<bool>,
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
        serde_json::Value::Object(map)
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
    pub suppressed_count: usize,
    pub findings: Vec<GuardFinding>,
}

impl GuardReport {
    fn to_json(&self) -> serde_json::Value {
        let findings: Vec<serde_json::Value> =
            self.findings.iter().map(GuardFinding::to_json).collect();
        serde_json::json!({
            "schema_version": self.schema_version,
            "mode": self.mode,
            "file": self.file,
            "elapsed_ms": self.elapsed_ms,
            "duplicate_count": self.duplicate_count,
            "weaker_drift_count": self.weaker_drift_count,
            "suppressed_count": self.suppressed_count,
            "findings": findings,
        })
    }
}

/// Parse `vein guard ...` arguments from `args` (starting with `"vein guard"` as argv[0])
/// and execute the guard.
pub fn run_guard_from_args(args: Vec<OsString>) -> Result<(), String> {
    let parsed = GuardArgs::parse_from(args);
    run_guard(&parsed)
}

/// Execute `vein guard` with parsed [`GuardArgs`].
pub fn run_guard(args: &GuardArgs) -> Result<(), String> {
    let started = Instant::now();

    let file_meta = fs::metadata(&args.file)
        .map_err(|e| format!("failed to stat {}: {e}", args.file.display()))?;
    if !file_meta.is_file() {
        return Err(format!("not a regular file: {}", args.file.display()));
    }

    let file_display = args.file.display().to_string();
    let Some(lang) = guard_supported_language(&args.file) else {
        let report = GuardReport {
            schema_version: GUARD_SCHEMA_VERSION,
            mode: "guard",
            file: file_display,
            elapsed_ms: elapsed_millis(started),
            duplicate_count: 0,
            weaker_drift_count: 0,
            suppressed_count: 0,
            findings: Vec::new(),
        };
        emit_guard_report(&report, args.json)?;
        return Ok(());
    };

    let source = fs::read_to_string(&args.file)
        .map_err(|e| format!("failed to read {}: {e}", args.file.display()))?;

    let decisions = load_guard_mneme_decisions(args.mneme_decisions.as_deref())?;
    let fleet_index = load_guard_fleet_index(args.fleet_index.as_deref())?;

    let (repo_root, repo_name, rel_path) =
        resolve_guard_repo_context(&args.file, args.repo.as_deref())?;

    let mut findings = Vec::new();
    let mut suppressed_count = 0usize;

    // 1. Fast duplicate-primitive check against FleetLeafIndex.
    if let Some(index) = &fleet_index {
        let (dup_findings, dup_suppressed) =
            check_guard_duplicates(&repo_name, &rel_path, &source, index, decisions.as_ref());
        findings.extend(dup_findings);
        suppressed_count += dup_suppressed;
    }

    // 2. Fast weaker semantic-drift check for Rust files against enclosing repo.
    if lang == SourceLanguage::Rust {
        let (drift_findings, drift_suppressed) = check_guard_weaker_drift(
            &repo_root,
            &repo_name,
            &rel_path,
            &source,
            args.verify_lean,
            decisions.as_ref(),
        )?;
        findings.extend(drift_findings);
        suppressed_count += drift_suppressed;
    }

    let duplicate_count = findings
        .iter()
        .filter(|f| f.kind == "duplicate-primitive")
        .count();
    let weaker_drift_count = findings.iter().filter(|f| f.kind == "weaker-drift").count();

    let report = GuardReport {
        schema_version: GUARD_SCHEMA_VERSION,
        mode: "guard",
        file: file_display,
        elapsed_ms: elapsed_millis(started),
        duplicate_count,
        weaker_drift_count,
        suppressed_count,
        findings,
    };

    emit_guard_report(&report, args.json)?;

    let mut failures = Vec::new();
    if args.fail_on_duplicates && report.duplicate_count > 0 {
        failures.push(format!(
            "{} duplicate fleet primitive(s)",
            report.duplicate_count
        ));
    }
    if args.fail_on_weaker_drift && report.weaker_drift_count > 0 {
        failures.push(format!(
            "{} weaker semantic drift finding(s)",
            report.weaker_drift_count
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

fn elapsed_millis(started: Instant) -> u64 {
    u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX)
}

fn guard_supported_language(path: &Path) -> Option<SourceLanguage> {
    let ext = path.extension()?.to_str()?;
    if ext.eq_ignore_ascii_case("rs") {
        Some(SourceLanguage::Rust)
    } else if ext.eq_ignore_ascii_case("ncl") {
        Some(SourceLanguage::Nickel)
    } else {
        None
    }
}

fn load_guard_mneme_decisions(path: Option<&Path>) -> Result<Option<MnemeDecisionFilter>, String> {
    let Some(path) = path else {
        return Ok(None);
    };
    let text = fs::read_to_string(path)
        .map_err(|e| format!("failed to read Mneme decisions {}: {e}", path.display()))?;
    parse_mneme_decisions_json(&text)
        .map(Some)
        .map_err(|e| format!("invalid Mneme decisions {}: {e}", path.display()))
}

fn load_guard_fleet_index(explicit: Option<&Path>) -> Result<Option<FleetLeafIndex>, String> {
    if let Some(path) = explicit {
        let raw = fs::read(path)
            .map_err(|e| format!("failed to read fleet index {}: {e}", path.display()))?;
        let index = FleetLeafIndex::from_json_bytes(&raw)
            .map_err(|e| format!("invalid fleet index {}: {e}", path.display()))?;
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

fn resolve_guard_repo_context(
    file: &Path,
    explicit_repo: Option<&Path>,
) -> Result<(PathBuf, String, String), String> {
    let file_canon = canonical_or_self(file);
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

fn check_guard_duplicates(
    repo_name: &str,
    rel_path: &str,
    source: &str,
    index: &FleetLeafIndex,
    decisions: Option<&MnemeDecisionFilter>,
) -> (Vec<GuardFinding>, usize) {
    let check_cfg = OctetSeamCheckConfig {
        analysis: AnalysisConfig {
            test_policy: TestPolicy::ExcludeTests,
            ..AnalysisConfig::default()
        },
        include_type_shapes: true,
        ..OctetSeamCheckConfig::default()
    };
    let sources = vec![(repo_name.to_owned(), rel_path.to_owned(), source.to_owned())];
    let diagnostics = check_sources_against_fleet_index(&sources, index, &check_cfg);

    let mut fn_lookup: BTreeMap<(&str, &str), &FleetLeafEntry> = BTreeMap::new();
    for entry in &index.entries {
        fn_lookup
            .entry((entry.package_name.as_str(), entry.qualified_path.as_str()))
            .or_insert(entry);
    }
    let mut type_lookup: BTreeMap<(&str, &str), &FleetTypeEntry> = BTreeMap::new();
    for entry in &index.type_entries {
        type_lookup
            .entry((entry.package_name.as_str(), entry.qualified_path.as_str()))
            .or_insert(entry);
    }

    let mut findings = Vec::new();
    let mut suppressed = 0usize;

    for diag in diagnostics {
        let (crate_name, canonical_import, kamacite_addr) =
            resolve_fleet_entry_metadata(&diag, &fn_lookup, &type_lookup);

        if let Some(filter) = decisions
            && is_duplicate_suppressed(filter, &diag, kamacite_addr.as_deref())
        {
            suppressed += 1;
            continue;
        }

        findings.push(GuardFinding {
            kind: "duplicate-primitive".to_owned(),
            symbol: diag.symbol,
            line: diag.start_line,
            end_line: Some(diag.end_line),
            message: diag.message,
            canonical_import: Some(canonical_import),
            crate_name: Some(crate_name),
            package_name: Some(diag.counterpart_repo),
            canonical_symbol: Some(diag.counterpart_symbol),
            canonical_path: Some(diag.counterpart_path),
            kamacite_function_address: kamacite_addr,
            jaccard: Some(diag.jaccard),
            counterexample: None,
            full_input_witness: None,
            repair_kind: None,
            suggested_repair: None,
            lean_verified: None,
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

fn check_guard_weaker_drift(
    repo_root: &Path,
    repo_name: &str,
    rel_path: &str,
    source: &str,
    verify_lean: bool,
    decisions: Option<&MnemeDecisionFilter>,
) -> Result<(Vec<GuardFinding>, usize), String> {
    // Fast-path: index the edited file first; if it has no pure indexable functions,
    // skip walking the repository entirely.
    let edited_entries =
        index_algo_functions_in_file(repo_name, rel_path, source, GUARD_DRIFT_MIN_NODES);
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
    let walked = walk_source_files(repo_root, &walk_opts, &rust_only)?;

    let mut sources: Vec<(String, String, String)> = Vec::with_capacity(walked.len() + 1);
    let mut saw_edited = false;
    for (file, _) in walked {
        if file.rel_path == rel_path {
            sources.push((repo_name.to_owned(), rel_path.to_owned(), source.to_owned()));
            saw_edited = true;
        } else {
            sources.push((repo_name.to_owned(), file.rel_path, file.source));
        }
    }
    if !saw_edited {
        sources.push((repo_name.to_owned(), rel_path.to_owned(), source.to_owned()));
    }
    if sources.len() < 2 {
        return Ok((Vec::new(), 0));
    }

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
        .filter_map(|cand| orient_candidate_for_edited_file(cand, repo_name, rel_path))
        .collect();

    if oriented_candidates.is_empty() {
        return Ok((Vec::new(), 0));
    }

    let lean_bin = if verify_lean {
        Some(crate::resolve_lean_binary()?)
    } else {
        None
    };

    let mut drift_findings: Vec<(SemanticDriftFinding, Option<bool>)> = Vec::new();
    for cand in &oriented_candidates {
        if is_length_constant_only_diff(&cand.canonical_ir, &cand.drift_ir) {
            continue;
        }
        if !has_domain_name_affinity(&cand.canonical_sites, &cand.drift_sites, &cand.shared_names) {
            continue;
        }

        let Some(eval) = evaluate_guard_drift_candidate(cand, lean_bin.as_deref()) else {
            continue;
        };

        if eval.relation != DriftRelation::StrictlyWeaker {
            continue;
        }

        let effective_witness = eval
            .counterexample
            .as_deref()
            .or(eval.full_input_witness.as_deref());
        let high_confidence = is_high_confidence_drift_with_affinity(&DriftConfidenceInput {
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

    let mut out = Vec::new();
    let mut suppressed = 0usize;
    let mut seen_sites: BTreeSet<(String, String, usize, String)> = BTreeSet::new();

    for (finding, lean_verified) in &drift_findings {
        let Some(canonical) = finding.canonical_sites.first() else {
            continue;
        };
        for site in &finding.drift_sites {
            if site.repo != repo_name || site.path != rel_path {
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

            if let Some(filter) = decisions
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
            });
        }
    }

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
) -> Option<GuardDriftEval> {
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
            "vein guard [{}]: {} finding(s) ({} duplicate, {} weaker-drift, {}ms)",
            report.file,
            report.findings.len(),
            report.duplicate_count,
            report.weaker_drift_count,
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
