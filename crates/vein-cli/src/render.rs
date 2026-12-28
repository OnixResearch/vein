//! Human and JSON report formatters. All output goes through a `Write` sink so broken
//! pipes and serialization failures surface as errors instead of panics.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Component, Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use vein_core::cairn::CairnProposal;
use vein_core::cluster::SeamCategory;
use vein_core::diff_explain::{DivergenceKind, explain_divergence};
use vein_core::extract::{ExtractionActionKind, ExtractionPlan, ManualPlanReason, SourceKey};
use vein_core::extract_dag::ExtractDagPlan;
use vein_core::index::AnalysisReport;
use vein_core::ratchet::{
    BaselineSnapshot, LineIntegrityReport, RatchetDiff, SubtractiveScorecard,
};
use vein_core::store_promotions::StorePromotionManifest;
use vein_core::unit_graph::{
    ResolvedExternalDep, SharedLibBundle, UnitId, UnitPlacementRecommendation,
};
use vein_core::workspace::SharedCrateRecommendation;
use vein_core::{CrossRepoPolicy, ExactMatchKind, SourceLanguage};

use crate::cli::{CliArgs, ExtractMode};
use crate::fixpoint::FixpointSummary;
use crate::runner::{ActionOutcome, ActionStatus};

fn io_err(e: std::io::Error) -> String {
    format!("failed to write output: {e}")
}

fn write_json(out: &mut impl Write, text: serde_json::Result<String>) -> Result<(), String> {
    let text = text.map_err(|e| format!("failed to serialize JSON output: {e}"))?;
    writeln!(out, "{text}").map_err(io_err)
}

fn map_json_err(res: serde_json::Result<serde_json::Value>) -> Result<serde_json::Value, String> {
    res.map_err(|e| format!("failed to serialize JSON output: {e}"))
}

fn insert_optional_json(
    payload: &mut serde_json::Map<String, serde_json::Value>,
    key: &str,
    value: Option<serde_json::Result<serde_json::Value>>,
) -> Result<(), String> {
    if let Some(res) = value {
        payload.insert(key.to_owned(), map_json_err(res)?);
    }
    Ok(())
}

/// Pretty JSON for a plain scan report, optionally attaching `shared_lib_bundles` when
/// `--plan-shared-libs` was requested (when `None`, output is byte-for-byte identical to
/// `AnalysisReport`).
pub fn report_json(
    out: &mut impl Write,
    report: &AnalysisReport,
    shared_lib_bundles: Option<&[SharedLibBundle]>,
) -> Result<(), String> {
    let Some(bundles) = shared_lib_bundles else {
        return write_json(out, serde_json::to_string_pretty(report));
    };
    let mut value = map_json_err(serde_json::to_value(report))?;
    if let Some(obj) = value.as_object_mut() {
        insert_optional_json(
            obj,
            "shared_lib_bundles",
            Some(serde_json::to_value(bundles)),
        )?;
    }
    write_json(out, serde_json::to_string_pretty(&value))
}

/// SARIF 2.1.0 JSON for a scan report.
pub fn sarif_json(out: &mut impl Write, report: &AnalysisReport) -> Result<(), String> {
    let text = vein_core::sarif::render_sarif(report)?;
    writeln!(out, "{text}").map_err(io_err)
}

/// JSON payload for baseline ratchet comparison runs.
pub fn ratchet_json(
    out: &mut impl Write,
    report: &AnalysisReport,
    diff: &RatchetDiff,
    shared_lib_bundles: Option<&[SharedLibBundle]>,
) -> Result<(), String> {
    let mut payload = serde_json::Map::new();
    payload.insert(
        "report".to_owned(),
        map_json_err(serde_json::to_value(report))?,
    );
    payload.insert(
        "ratchet".to_owned(),
        map_json_err(serde_json::to_value(diff))?,
    );
    insert_optional_json(
        &mut payload,
        "shared_lib_bundles",
        shared_lib_bundles.map(serde_json::to_value),
    )?;
    write_json(out, serde_json::to_string_pretty(&payload))
}

/// Human summary for a baseline ratchet comparison.
pub fn human_ratchet(out: &mut impl Write, diff: &RatchetDiff) -> Result<(), String> {
    let status = if diff.passed { "PASS" } else { "FAIL" };
    writeln!(out, "\n=== BASELINE RATCHET ({status}) ===").map_err(io_err)?;
    writeln!(out, "  {}", diff.summary).map_err(io_err)?;
    for m in diff.new_matches.iter().take(20) {
        writeln!(
            out,
            "  [NEW-SEAM] {}/{}::{} <-> {}/{}::{}",
            m.left.repo, m.left.path, m.left.symbol, m.right.repo, m.right.path, m.right.symbol
        )
        .map_err(io_err)?;
    }
    for g in diff.grown_clusters.iter().take(20) {
        writeln!(
            out,
            "  [GROWN-CLUSTER] {} ({} -> {} members)",
            g.representative, g.baseline_members, g.current_members
        )
        .map_err(io_err)?;
    }
    Ok(())
}

/// Human summary for anti-line-packing and non-whitespace byte ceilings.
pub fn human_line_integrity(
    out: &mut impl Write,
    integrity: &LineIntegrityReport,
) -> Result<(), String> {
    let status = if integrity.passed { "PASS" } else { "FAIL" };
    writeln!(out, "\n=== LINE INTEGRITY RATCHET ({status}) ===").map_err(io_err)?;
    writeln!(out, "  {}", integrity.summary).map_err(io_err)?;
    for v in integrity.violations.iter().take(20) {
        writeln!(
            out,
            "  [{}] {} (observed={} limit={}): {}",
            v.code.as_str(),
            v.location(),
            v.observed,
            v.limit,
            v.detail,
        )
        .map_err(io_err)?;
    }
    Ok(())
}

/// Concise JSON output for `--scorecard`.
pub fn scorecard_json(
    out: &mut impl Write,
    scorecard: &SubtractiveScorecard,
) -> Result<(), String> {
    write_json(out, serde_json::to_string_pretty(scorecard))
}

/// Concise JSON output for `--next-target`.
pub fn next_target_json(
    out: &mut impl Write,
    scorecard: &SubtractiveScorecard,
) -> Result<(), String> {
    write_json(out, serde_json::to_string_pretty(&scorecard.next_target))
}

/// Pretty JSON output for `--emit-store-promotions`.
pub fn store_promotions_json(
    out: &mut impl Write,
    manifest: &StorePromotionManifest,
) -> Result<(), String> {
    write_json(out, serde_json::to_string_pretty(manifest))
}

/// Concise human output for `--scorecard`.
pub fn human_scorecard(
    out: &mut impl Write,
    scorecard: &SubtractiveScorecard,
) -> Result<(), String> {
    writeln!(out, "=== VEIN SUBTRACTIVE SCORECARD ===").map_err(io_err)?;
    writeln!(
        out,
        "  matches={} clusters={} type_clusters={}",
        scorecard.total_matches, scorecard.total_clusters, scorecard.total_type_clusters
    )
    .map_err(io_err)?;
    writeln!(
        out,
        "  non_ws_bytes={} max_code_line_length_observed={} line_packing_violations={}",
        scorecard.non_ws_bytes,
        scorecard.max_code_line_length_observed,
        scorecard.line_packing_violations,
    )
    .map_err(io_err)?;
    for v in scorecard.line_integrity_violations.iter().take(20) {
        writeln!(
            out,
            "  [{}] {} (observed={} limit={}): {}",
            v.code.as_str(),
            v.location(),
            v.observed,
            v.limit,
            v.detail,
        )
        .map_err(io_err)?;
    }
    if let Some(passed) = scorecard.ratchet_passed {
        writeln!(
            out,
            "  ratchet={} resolved_matches={} resolved_clusters={} shrunk_clusters={} resolved_type_clusters={} unclaimed_headroom={}",
            if passed { "PASS" } else { "FAIL" },
            scorecard.resolved_matches,
            scorecard.resolved_clusters,
            scorecard.shrunk_clusters,
            scorecard.resolved_type_clusters,
            scorecard.unclaimed_headroom
        )
        .map_err(io_err)?;
    }
    human_next_target(out, scorecard)
}

/// Single-line machine-friendly human output for `--next-target`.
pub fn human_next_target(
    out: &mut impl Write,
    scorecard: &SubtractiveScorecard,
) -> Result<(), String> {
    match &scorecard.next_target {
        Some(t) => writeln!(
            out,
            "NEXT_TARGET {} members={} repos={} est_removable_lines={} rep={}",
            t.cluster_id,
            t.member_count,
            t.repo_count,
            t.estimated_removable_lines,
            t.representative
        )
        .map_err(io_err),
        None => writeln!(out, "NEXT_TARGET none (0 duplication clusters)").map_err(io_err),
    }
}

fn reject_symlink(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => Err(format!(
            "refusing to write through symlink: {}",
            path.display()
        )),
        Ok(_) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("failed to inspect {}: {e}", path.display())),
    }
}

/// Walk every existing ancestor and target component of `path` from the root (or relative
/// prefix) downward, rejecting any symlink component before any directory creation or write.
fn reject_symlink_path(path: &Path) -> Result<(), String> {
    let mut current = PathBuf::new();
    for component in path.components() {
        current.push(component);
        if matches!(component, Component::Prefix(_) | Component::RootDir) {
            continue;
        }
        reject_symlink(&current)?;
    }
    Ok(())
}

fn write_atomic_no_symlink(path: &Path, content: &str) -> Result<(), String> {
    reject_symlink_path(path)?;
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|e| {
            format!(
                "failed to create parent directory {}: {e}",
                parent.display()
            )
        })?;
        reject_symlink_path(parent)?;
    }
    let file_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| format!("invalid output file path: {}", path.display()))?;
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    let pid = std::process::id();
    let mut temp_path: Option<PathBuf> = None;
    let mut file = None;
    for attempt in 0u32..32 {
        let candidate = parent.join(format!(".{file_name}.tmp.{pid}.{attempt}"));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(f) => {
                temp_path = Some(candidate);
                file = Some(f);
                break;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(format!(
                    "failed to create temp file for {}: {e}",
                    path.display()
                ));
            }
        }
    }
    let (Some(tmp), Some(mut f)) = (temp_path, file) else {
        return Err(format!(
            "failed to allocate temp file for {}",
            path.display()
        ));
    };
    if let Err(e) = f.write_all(content.as_bytes()).and_then(|()| f.flush()) {
        let _ = fs::remove_file(&tmp);
        return Err(format!("failed to write {}: {e}", path.display()));
    }
    drop(f);
    if let Err(e) = reject_symlink_path(path) {
        let _ = fs::remove_file(&tmp);
        return Err(e);
    }
    if let Err(e) = fs::rename(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err(format!("failed to rename into {}: {e}", path.display()));
    }
    Ok(())
}

/// Atomically persist a baseline snapshot JSON file.
pub fn save_baseline(path: &Path, snapshot: &BaselineSnapshot) -> Result<(), String> {
    let json = snapshot.to_json_pretty()?;
    write_atomic_no_symlink(path, &format!("{json}\n"))
}

fn is_safe_slug(slug: &str) -> bool {
    if slug.is_empty() || slug.len() > 80 {
        return false;
    }
    let mut comps = Path::new(slug).components();
    matches!(comps.next(), Some(Component::Normal(_)))
        && comps.next().is_none()
        && slug
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
}

/// Write Cairn proposals under `dir/<slug>/{proposal.md,tasks.md}`.
pub fn emit_cairn_dir(dir: &Path, proposals: &[CairnProposal]) -> Result<(), String> {
    reject_symlink_path(dir)?;
    fs::create_dir_all(dir)
        .map_err(|e| format!("failed to create Cairn output dir {}: {e}", dir.display()))?;
    reject_symlink_path(dir)?;
    for p in proposals {
        if !is_safe_slug(&p.slug) {
            return Err(format!("unsafe Cairn proposal slug `{}`", p.slug));
        }
        let change_dir = dir.join(&p.slug);
        reject_symlink_path(&change_dir)?;
        fs::create_dir_all(&change_dir)
            .map_err(|e| format!("failed to create {}: {e}", change_dir.display()))?;
        reject_symlink_path(&change_dir)?;
        write_atomic_no_symlink(&change_dir.join("proposal.md"), &p.proposal_markdown)?;
        write_atomic_no_symlink(&change_dir.join("tasks.md"), &p.tasks_markdown)?;
    }
    Ok(())
}

/// Strictly validate that an extract-DAG relative file path consists ONLY of
/// `Component::Normal` segments (rejecting empty paths, `.`, `..`, leading/trailing `/`,
/// empty segments, backslashes, NUL bytes, and prefixes).
fn validate_extract_dag_rel_path(rel: &str) -> Result<PathBuf, String> {
    if rel.is_empty()
        || rel.contains('\0')
        || rel.contains('\\')
        || rel.starts_with('/')
        || rel.ends_with('/')
    {
        return Err(format!("unsafe extract DAG output path `{rel}`"));
    }
    let mut out = PathBuf::new();
    let mut segment_count = 0usize;
    for seg in rel.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return Err(format!("unsafe extract DAG output path `{rel}`"));
        }
        let mut comps = Path::new(seg).components();
        match (comps.next(), comps.next()) {
            (Some(Component::Normal(part)), None) => {
                out.push(part);
                segment_count += 1;
            }
            _ => return Err(format!("unsafe extract DAG output path `{rel}`")),
        }
    }
    let mut normal_count = 0usize;
    for comp in Path::new(rel).components() {
        match comp {
            Component::Normal(_) => normal_count += 1,
            _ => return Err(format!("unsafe extract DAG output path `{rel}`")),
        }
    }
    if segment_count == 0 || normal_count != segment_count {
        return Err(format!("unsafe extract DAG output path `{rel}`"));
    }
    Ok(out)
}

/// Write synthesized shared-library crates, consumer patches, `manifest.json`, and
/// `extract-plan.ncl` under `dir`, refusing path traversal and symlinked paths.
pub fn emit_extract_dag_dir(dir: &Path, plan: &ExtractDagPlan) -> Result<(), String> {
    // Validate every relative path key before creating directories or writing any file.
    let validated: Vec<(PathBuf, &str)> = plan
        .files
        .iter()
        .map(|(rel, content)| {
            let clean = validate_extract_dag_rel_path(rel)?;
            Ok((clean, content.as_str()))
        })
        .collect::<Result<Vec<_>, String>>()?;

    reject_symlink_path(dir)?;
    fs::create_dir_all(dir).map_err(|e| {
        format!(
            "failed to create extract DAG output dir {}: {e}",
            dir.display()
        )
    })?;
    reject_symlink_path(dir)?;

    for (rel, content) in validated {
        let target = dir.join(&rel);
        write_atomic_no_symlink(&target, content)?;
    }
    Ok(())
}

/// Inputs for rendering a `--fixpoint --json` extraction payload.
pub struct FixpointJsonInput<'a> {
    pub mode: ExtractMode,
    pub fixpoint: &'a FixpointSummary,
    pub report: &'a AnalysisReport,
    pub plan: &'a ExtractionPlan,
    pub outcomes: &'a [ActionOutcome],
    pub ratchet: Option<&'a RatchetDiff>,
    pub shared_lib_bundles: Option<&'a [SharedLibBundle]>,
}

/// JSON payload for iterative `--fixpoint` extraction runs.
pub fn extraction_fixpoint_json(
    out: &mut impl Write,
    input: &FixpointJsonInput<'_>,
) -> Result<(), String> {
    let mut payload = serde_json::Map::new();
    payload.insert("mode".to_owned(), input.mode.as_str().into());
    payload.extend(input.fixpoint.to_json_fields());
    payload.insert(
        "report".to_owned(),
        map_json_err(serde_json::to_value(input.report))?,
    );
    payload.insert(
        "plan".to_owned(),
        map_json_err(serde_json::to_value(input.plan))?,
    );
    payload.insert(
        "outcomes".to_owned(),
        input.outcomes.iter().map(ActionOutcome::to_json).collect(),
    );
    insert_optional_json(
        &mut payload,
        "ratchet",
        input.ratchet.map(serde_json::to_value),
    )?;
    insert_optional_json(
        &mut payload,
        "shared_lib_bundles",
        input.shared_lib_bundles.map(serde_json::to_value),
    )?;
    write_json(out, serde_json::to_string_pretty(&payload))
}

/// Human summary for an iterative `--fixpoint` extraction run.
pub fn human_fixpoint(out: &mut impl Write, summary: &FixpointSummary) -> Result<(), String> {
    writeln!(out, "\n=== FIXPOINT EXTRACTION SUMMARY ===").map_err(io_err)?;
    writeln!(
        out,
        "  status: {} | passes: {} | applied: {} | rolled-back: {} | files-modified: {}",
        summary.fixpoint_status.as_str(),
        summary.passes_executed,
        summary.total_plans_applied,
        summary.total_plans_rolled_back,
        summary.total_files_modified,
    )
    .map_err(io_err)?;
    writeln!(
        out,
        "  clusters: {} -> {} | non_ws_bytes: {} -> {}",
        summary.initial_clusters,
        summary.final_clusters,
        summary.initial_non_ws_bytes,
        summary.final_non_ws_bytes,
    )
    .map_err(io_err)?;
    for p in &summary.passes {
        writeln!(
            out,
            "  pass {}: planned={} applied={} rolled_back={} blocked_skipped={}",
            p.pass, p.planned, p.applied, p.rolled_back, p.blocked_skipped,
        )
        .map_err(io_err)?;
    }
    Ok(())
}

/// JSON payload for extraction runs.
pub fn extraction_json(
    out: &mut impl Write,
    mode: ExtractMode,
    report: &AnalysisReport,
    plan: &ExtractionPlan,
    outcomes: &[ActionOutcome],
    ratchet: Option<&RatchetDiff>,
    shared_lib_bundles: Option<&[SharedLibBundle]>,
) -> Result<(), String> {
    let mut payload = serde_json::Map::new();
    payload.insert("mode".to_owned(), mode.as_str().into());
    payload.insert(
        "report".to_owned(),
        map_json_err(serde_json::to_value(report))?,
    );
    payload.insert("plan".to_owned(), map_json_err(serde_json::to_value(plan))?);
    payload.insert(
        "outcomes".to_owned(),
        outcomes.iter().map(ActionOutcome::to_json).collect(),
    );
    insert_optional_json(&mut payload, "ratchet", ratchet.map(serde_json::to_value))?;
    insert_optional_json(
        &mut payload,
        "shared_lib_bundles",
        shared_lib_bundles.map(serde_json::to_value),
    )?;
    write_json(out, serde_json::to_string_pretty(&payload))
}

/// Inputs for writing an epistemic v3 Mneme `workspace-command` JSON document.
#[derive(Default)]
pub struct EpistemicEmitPayload<'a> {
    pub algo_matches: &'a [vein_core::algo_equiv::AlgoEquivalenceMatch],
    pub semantic_drift: &'a [vein_core::semantic_drift::SemanticDriftFinding],
    pub rust_nickel_drift: &'a [vein_core::nickel_rust_equiv::RustNickelDriftFinding],
    pub fleet_index: Option<&'a vein_core::fleet_index::FleetLeafIndex>,
    pub consolidation_outcomes: &'a [vein_core::mneme::MnemeConsolidationOutcome],
    pub lean_verified: bool,
    pub lean_version: Option<&'a str>,
    pub kamacite_receipt_blake3: Option<&'a str>,
    pub compiler_lab_audit_blake3: Option<&'a str>,
}

fn mneme_scope_and_now(cli: &CliArgs) -> (&str, &str, u64) {
    let (scope_class, scope_local) = cli
        .scope
        .split_once(':')
        .unwrap_or(("project", "onix-engineering"));
    let now_ns = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX))
        .unwrap_or(0);
    (scope_class, scope_local, now_ns)
}

/// Write a lifecycle-aware Mneme v2 `workspace-command` JSON record for `report` to
/// `out_path`. When `--mneme-prev-state <PATH>` is set, loads previous active unit and
/// relation IDs (emitting `resolved` tombstones for vanished seams) and atomically persists
/// the updated active state back to that path.
pub fn emit_mneme(cli: &CliArgs, report: &AnalysisReport, out_path: &Path) -> Result<(), String> {
    let (scope_class, scope_local, now_ns) = mneme_scope_and_now(cli);
    let prev_state = if let Some(state_path) = &cli.mneme_prev_state {
        match fs::read_to_string(state_path) {
            Ok(raw) => serde_json::from_str::<vein_core::mneme::MnemeLifecycleState>(&raw)
                .map_err(|e| {
                    format!("invalid Mneme previous state {}: {e}", state_path.display())
                })?,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                vein_core::mneme::MnemeLifecycleState::default()
            }
            Err(e) => {
                return Err(format!(
                    "failed to read Mneme previous state {}: {e}",
                    state_path.display()
                ));
            }
        }
    } else {
        vein_core::mneme::MnemeLifecycleState::default()
    };

    let out =
        vein_core::mneme::build_workspace_command_v2(&vein_core::mneme::MnemeLifecycleInput {
            report,
            previous_unit_ext_ids: &prev_state.unit_ext_ids,
            previous_relation_ids: &prev_state.relation_ids,
            base_revision: &cli.base_rev,
            scope_class,
            scope_local,
            idempotency_key: &cli.idempotency_key,
            recorded_at_ns: now_ns,
            recorded_order: 1,
        });
    let text = serde_json::to_string_pretty(&out.command)
        .map_err(|e| format!("failed to serialize Mneme command: {e}"))?;
    write_atomic_no_symlink(out_path, &text)?;

    if let Some(state_path) = &cli.mneme_prev_state {
        let next_state = vein_core::mneme::MnemeLifecycleState {
            unit_ext_ids: out.current_unit_ext_ids,
            relation_ids: out.current_relation_ids,
        };
        let state_text = serde_json::to_string_pretty(&next_state)
            .map_err(|e| format!("failed to serialize Mneme lifecycle state: {e}"))?;
        write_atomic_no_symlink(state_path, &format!("{state_text}\n"))?;
    }
    Ok(())
}

/// Write an epistemic v3 Mneme `workspace-command` JSON document to `out_path`.
pub fn emit_mneme_epistemic(
    cli: &CliArgs,
    payload: &EpistemicEmitPayload<'_>,
    out_path: &Path,
) -> Result<(), String> {
    let (scope_class, scope_local, now_ns) = mneme_scope_and_now(cli);
    let cmd = vein_core::mneme::build_epistemic_workspace_command(
        &vein_core::mneme::MnemeEpistemicInput {
            algo_matches: payload.algo_matches,
            semantic_drift: payload.semantic_drift,
            rust_nickel_drift: payload.rust_nickel_drift,
            fleet_index: payload.fleet_index,
            consolidation_outcomes: payload.consolidation_outcomes,
            lean_verified: payload.lean_verified,
            lean_version: payload.lean_version,
            kamacite_receipt_blake3: payload.kamacite_receipt_blake3,
            compiler_lab_audit_blake3: payload.compiler_lab_audit_blake3,
            base_revision: &cli.base_rev,
            scope_class,
            scope_local,
            idempotency_key: &cli.idempotency_key,
            recorded_at_ns: now_ns,
            recorded_order: 1,
        },
    );
    let text = serde_json::to_string_pretty(&cmd)
        .map_err(|e| format!("failed to serialize Mneme epistemic command: {e}"))?;
    write_atomic_no_symlink(out_path, &text)
}

/// Write a native `mneme.miner-proposal.v1` JSON document for a default-scan
/// [`AnalysisReport`] atomically to `out_path`.
pub fn emit_mneme_miner_report(
    cli: &CliArgs,
    report: &AnalysisReport,
    out_path: &Path,
) -> Result<(), String> {
    let (scope_class, scope_local, now_ns) = mneme_scope_and_now(cli);
    let proposal = vein_core::mneme::build_report_miner_proposal_v1(
        &vein_core::mneme::MnemeReportMinerInput {
            report,
            base_revision: &cli.base_rev,
            scope_class,
            scope_local,
            recorded_at_ns: now_ns,
            recorded_order: 1,
        },
    );
    let text = serde_json::to_string_pretty(&proposal)
        .map_err(|e| format!("failed to serialize Mneme miner proposal: {e}"))?;
    write_atomic_no_symlink(out_path, &text)
}

/// Write a native `mneme.miner-proposal.v1` JSON document for epistemic findings
/// atomically to `out_path`.
pub fn emit_mneme_miner_epistemic(
    cli: &CliArgs,
    payload: &EpistemicEmitPayload<'_>,
    out_path: &Path,
) -> Result<(), String> {
    let (scope_class, scope_local, now_ns) = mneme_scope_and_now(cli);
    let proposal =
        vein_core::mneme::build_miner_proposal_v1(&vein_core::mneme::MnemeEpistemicInput {
            algo_matches: payload.algo_matches,
            semantic_drift: payload.semantic_drift,
            rust_nickel_drift: payload.rust_nickel_drift,
            fleet_index: payload.fleet_index,
            consolidation_outcomes: payload.consolidation_outcomes,
            lean_verified: payload.lean_verified,
            lean_version: payload.lean_version,
            kamacite_receipt_blake3: payload.kamacite_receipt_blake3,
            compiler_lab_audit_blake3: payload.compiler_lab_audit_blake3,
            base_revision: &cli.base_rev,
            scope_class,
            scope_local,
            idempotency_key: &cli.idempotency_key,
            recorded_at_ns: now_ns,
            recorded_order: 1,
        });
    let text = serde_json::to_string_pretty(&proposal)
        .map_err(|e| format!("failed to serialize Mneme epistemic miner proposal: {e}"))?;
    write_atomic_no_symlink(out_path, &text)
}

/// Emit `--emit-mneme` and/or `--emit-mneme-miner` epistemic outputs when configured.
pub fn emit_mneme_epistemic_outputs(
    cli: &CliArgs,
    payload: &EpistemicEmitPayload<'_>,
) -> Result<(), String> {
    if let Some(out_path) = &cli.emit_mneme {
        emit_mneme_epistemic(cli, payload, out_path)?;
    }
    if let Some(miner_out) = &cli.emit_mneme_miner {
        emit_mneme_miner_epistemic(cli, payload, miner_out)?;
    }
    Ok(())
}

/// Maximum algorithmic-equivalence rows shown in human stdout before emitting a truncation footer.
pub const ALGO_EQUIV_HUMAN_LIMIT: usize = 25;

/// Human summary for `--find-algo-equiv`, displaying up to [`ALGO_EQUIV_HUMAN_LIMIT`] items
/// and an explicit truncation footer when more equivalences exist.
pub fn human_algo_equiv(
    out: &mut impl Write,
    matches: &[vein_core::algo_equiv::AlgoEquivalenceMatch],
    non_syntactic: usize,
) -> Result<(), String> {
    writeln!(
        out,
        "algo-equiv: {} algorithmic equivalence(s) ({} non-syntactic AST rewrites)",
        matches.len(),
        non_syntactic
    )
    .map_err(io_err)?;
    for m in matches.iter().take(ALGO_EQUIV_HUMAN_LIMIT) {
        let tag = if m.syntactic_match {
            "syntactic"
        } else {
            "egraph-rewrite"
        };
        writeln!(
            out,
            "  [{tag}] {}/{}:{} {} ≡ {}/{}:{} {} (proof_test={}, lean_proof={})",
            m.left_repo,
            m.left_path,
            m.left_line,
            m.left_symbol,
            m.right_repo,
            m.right_path,
            m.right_line,
            m.right_symbol,
            m.proof_test.is_some(),
            m.lean_proof.is_some()
        )
        .map_err(io_err)?;
    }
    if matches.len() > ALGO_EQUIV_HUMAN_LIMIT {
        let omitted = matches.len() - ALGO_EQUIV_HUMAN_LIMIT;
        writeln!(
            out,
            "  ... ({omitted} more algorithmic equivalences omitted; pass --json for all {})",
            matches.len()
        )
        .map_err(io_err)?;
    }
    Ok(())
}

pub fn human_scan(
    out: &mut impl Write,
    report: &AnalysisReport,
    cross_repo: CrossRepoPolicy,
) -> Result<(), String> {
    let (seam_kind, section_heading) = match cross_repo {
        CrossRepoPolicy::CrossRepoOnly => (
            "cross-repo seams",
            "=== TOP CROSS-REPO STRUCTURAL SEAMS ===",
        ),
        CrossRepoPolicy::IncludeSameRepo => ("structural seams", "=== TOP STRUCTURAL SEAMS ==="),
    };
    writeln!(
        out,
        "vein: indexed {} files ({} parse-skipped), {} units -> {} {seam_kind} ({} clusters), {} structural type clusters, {} repeated domain types",
        report.files_indexed,
        report.files_skipped_parse_error,
        report.units_indexed,
        report.matches.len(),
        report.clusters.len(),
        report.structural_type_clusters.len(),
        report.repeated_types.len(),
    )
    .map_err(io_err)?;
    if !report.clusters.is_empty() {
        writeln!(out, "\n=== TOP SEAM CLUSTERS (ROI RANKED) ===").map_err(io_err)?;
        for c in report.clusters.iter().take(15) {
            let tag = match c.exact_kind {
                ExactMatchKind::ExactNormalizedAst => "EXACT",
                ExactMatchKind::LiteralParameterized => "LIT  ",
                ExactMatchKind::NearClone => "NEAR ",
            };
            let cat = match c.category {
                SeamCategory::Logic => "",
                SeamCategory::TraitBoilerplate => " boilerplate",
                SeamCategory::SyncedMirror => " mirror",
                SeamCategory::DependencyReuse => " dep-reuse",
            };
            let lead = c
                .members
                .first()
                .map(|m| format!("{}/{}::{}", m.repo, m.path, m.symbol))
                .unwrap_or_default();
            writeln!(
                out,
                "  [{} {tag}{cat} ROI={:.1} copies={} repos={} crates={} dup_loc={}] {lead}",
                c.id, c.roi_score, c.member_count, c.repo_count, c.crate_count, c.duplicated_lines,
            )
            .map_err(io_err)?;
        }
    }
    writeln!(out, "\n{section_heading}").map_err(io_err)?;
    for m in &report.matches {
        let tag = match m.exact_ast_match {
            ExactMatchKind::ExactNormalizedAst => "EXACT",
            ExactMatchKind::LiteralParameterized => "LIT  ",
            ExactMatchKind::NearClone => "NEAR ",
        };
        writeln!(
            out,
            "  [{tag} J={:.2} C={:.2} {:?}] {}/{}::{} (L{}-L{})  <->  {}/{}::{} (L{}-L{})",
            m.jaccard,
            m.containment,
            m.kind,
            m.left.repo,
            m.left.path,
            m.left.symbol,
            m.left.start_line,
            m.left.end_line,
            m.right.repo,
            m.right.path,
            m.right.symbol,
            m.right.start_line,
            m.right.end_line,
        )
        .map_err(io_err)?;
    }
    if !report.structural_type_clusters.is_empty() {
        writeln!(out, "\n=== STRUCTURAL TYPE CLUSTERS ===").map_err(io_err)?;
        for tc in report.structural_type_clusters.iter().take(20) {
            let names: Vec<String> = tc
                .members
                .iter()
                .map(|m| format!("{}/{}::{}", m.repo, m.path, m.name))
                .collect();
            let lang = tc.language.map(|l| format!("{l} ")).unwrap_or_default();
            writeln!(
                out,
                "  [{lang}{:?} copies={} repos={}] {}",
                tc.kind,
                tc.member_count,
                tc.repo_count,
                names.join(" | "),
            )
            .map_err(io_err)?;
        }
    }
    if !report.repeated_types.is_empty() {
        writeln!(out, "\n=== REPEATED DOMAIN TYPES ===").map_err(io_err)?;
        for t in report.repeated_types.iter().take(20) {
            writeln!(
                out,
                "  {:2} repos | {:26} | {}",
                t.repo_count,
                t.name,
                t.repos.join(", ")
            )
            .map_err(io_err)?;
        }
    }
    Ok(())
}

/// Files indexed per source language.
pub type LanguageCounts = BTreeMap<SourceLanguage, usize>;

/// One line naming how many files of each selected `--lang` were indexed (including
/// languages with no files, so a typo'd extension is visible).
pub fn human_language_summary(
    out: &mut impl Write,
    languages: &BTreeSet<SourceLanguage>,
    counts: &LanguageCounts,
) -> Result<(), String> {
    let parts: Vec<String> = languages
        .iter()
        .map(|lang| format!("{lang}={}", counts.get(lang).copied().unwrap_or(0)))
        .collect();
    writeln!(out, "vein: languages: {}", parts.join(" ")).map_err(io_err)
}

/// Diverging-hunk explanations for non-exact matches (`--explain-diffs`).
pub fn human_diff_explanations(
    out: &mut impl Write,
    report: &AnalysisReport,
    sources: &BTreeMap<SourceKey, String>,
) -> Result<(), String> {
    let mut printed_heading = false;
    for m in &report.matches {
        if m.exact_ast_match == ExactMatchKind::ExactNormalizedAst {
            continue;
        }
        let left_key = (m.left.repo.clone(), m.left.path.clone());
        let right_key = (m.right.repo.clone(), m.right.path.clone());
        let (Some(left_src), Some(right_src)) = (sources.get(&left_key), sources.get(&right_key))
        else {
            continue;
        };
        let Some(diff) = explain_divergence(left_src, &m.left, right_src, &m.right) else {
            continue;
        };
        if diff.differing_hunks.is_empty() {
            continue;
        }
        if !printed_heading {
            writeln!(out, "\n=== NEAR-CLONE DIVERGENCE EXPLANATIONS ===").map_err(io_err)?;
            printed_heading = true;
        }
        writeln!(
            out,
            "  {}/{}::{} <-> {}/{}::{}: {}",
            m.left.repo,
            m.left.path,
            m.left.symbol,
            m.right.repo,
            m.right.path,
            m.right.symbol,
            diff.summary,
        )
        .map_err(io_err)?;
        for hunk in &diff.differing_hunks {
            let kind = match hunk.kind {
                DivergenceKind::LiteralDiff => "literal",
                DivergenceKind::IdentifierOrCallDiff => "call/ident",
                DivergenceKind::ControlFlowDiff => "control-flow",
                DivergenceKind::InsertedOrDeleted => "insert/delete",
            };
            writeln!(
                out,
                "    [{kind}] L{}: `{}`  vs  L{}: `{}`",
                hunk.left_line,
                hunk.left_snippet.replace('\n', " \\n "),
                hunk.right_line,
                hunk.right_snippet.replace('\n', " \\n "),
            )
            .map_err(io_err)?;
        }
    }
    Ok(())
}

/// Same-repo crate pairs `(repo, crate, crate)` sharing clones, with where to extract.
pub type CratePlacements = BTreeMap<(String, String, String), SharedCrateRecommendation>;

/// Shared-crate placement advice for clones spanning two crates of one repository;
/// prints nothing when there are none.
pub fn human_workspace_placement(
    out: &mut impl Write,
    placements: &CratePlacements,
) -> Result<(), String> {
    if placements.is_empty() {
        return Ok(());
    }
    writeln!(out, "\n=== SHARED-CRATE PLACEMENT ===").map_err(io_err)?;
    for ((repo, left, right), rec) in placements {
        let advice = match rec {
            SharedCrateRecommendation::ExistingCommonDependency {
                target_crate,
                target_root,
            } => format!("extract into common dependency `{target_crate}` ({target_root})"),
            SharedCrateRecommendation::SafeDependencyAddition {
                target_crate,
                target_root,
                crates_needing_dep,
            } if crates_needing_dep.is_empty() => {
                format!("extract into existing dependency `{target_crate}` ({target_root})")
            }
            SharedCrateRecommendation::SafeDependencyAddition {
                target_crate,
                target_root,
                crates_needing_dep,
            } => format!(
                "extract into `{target_crate}` ({target_root}); add it as a dependency of {}",
                crates_needing_dep.join(", ")
            ),
            SharedCrateRecommendation::NewSharedCrateNeeded {
                suggested_name,
                reason,
            } => format!("create new shared crate `{suggested_name}`: {reason}"),
        };
        writeln!(out, "  {repo}: {left} <-> {right} -> {advice}").map_err(io_err)?;
    }
    Ok(())
}

fn join_unit_ids(ids: &[UnitId]) -> String {
    ids.iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ")
}

fn join_ext_deps(deps: &[ResolvedExternalDep]) -> String {
    deps.iter()
        .map(|d| format!("{}@{}", d.name, d.version_req))
        .collect::<Vec<_>>()
        .join(", ")
}

fn append_labeled_items<T>(out: &mut String, label: &str, items: &[T], join: fn(&[T]) -> String) {
    if !items.is_empty() {
        out.push_str(&format!(" ({label}: {})", join(items)));
    }
}

/// Human summary of unit-graph [`SharedLibBundle`] plans (`--plan-shared-libs`).
pub fn human_shared_lib_bundles(
    out: &mut impl Write,
    bundles: &[SharedLibBundle],
) -> Result<(), String> {
    writeln!(out, "\n=== SHARED-LIBRARY BUNDLE PLANS ===").map_err(io_err)?;
    if bundles.is_empty() {
        writeln!(out, "  (none)").map_err(io_err)?;
        return Ok(());
    }
    for b in bundles {
        let (tag, detail) = match &b.placement {
            UnitPlacementRecommendation::ReuseExistingDependency {
                dep,
                dep_version,
                already_direct_in,
                needs_dep_in,
            } => {
                let ver = dep_version
                    .as_deref()
                    .map(|v| format!("@{v}"))
                    .unwrap_or_default();
                let mut extra = format!("reuse `{}{ver}`", dep.unit);
                append_labeled_items(&mut extra, "direct in", already_direct_in, join_unit_ids);
                append_labeled_items(&mut extra, "add dep in", needs_dep_in, join_unit_ids);
                ("REUSE-DEP", extra)
            }
            UnitPlacementRecommendation::ExtractToExistingUnit {
                target,
                units_needing_dep,
                external_deps_to_add,
            } => {
                let mut extra = format!("extract into `{target}`");
                append_labeled_items(&mut extra, "add dep in", units_needing_dep, join_unit_ids);
                append_labeled_items(
                    &mut extra,
                    "add external deps",
                    external_deps_to_add,
                    join_ext_deps,
                );
                ("EXTRACT-TO-UNIT", extra)
            }
            UnitPlacementRecommendation::SynthesizeNewSharedLib {
                suggested_name,
                reason,
                ..
            } => (
                "NEW-SHARED-LIB",
                format!("new crate `{suggested_name}`: {reason}"),
            ),
        };
        writeln!(
            out,
            "  [{} {tag} ROI={:.1} dup_loc={} seams={} types={}] {} -> {detail}",
            b.id,
            b.total_roi_score,
            b.total_duplicated_lines,
            b.seam_cluster_ids.len(),
            b.type_cluster_hashes.len(),
            b.suggested_name,
        )
        .map_err(io_err)?;
        writeln!(out, "    consumers: {}", join_unit_ids(&b.consumers)).map_err(io_err)?;
        if b.minimal_external_deps.is_empty() {
            writeln!(out, "    external deps: (std only)").map_err(io_err)?;
        } else {
            writeln!(
                out,
                "    external deps: {}",
                join_ext_deps(&b.minimal_external_deps)
            )
            .map_err(io_err)?;
        }
        if !b.symbols.is_empty() {
            writeln!(out, "    symbols: {}", b.symbols.join(", ")).map_err(io_err)?;
        }
    }
    Ok(())
}

fn status_tag(status: &ActionStatus) -> &'static str {
    match status {
        ActionStatus::DryRun => "DRY-RUN",
        ActionStatus::AppliedUnverified => "APPLIED",
        ActionStatus::AppliedVerified => "APPLIED+VERIFIED",
        ActionStatus::RolledBack(_) => "ROLLED-BACK",
        ActionStatus::Failed(_) => "FAILED",
        ActionStatus::RollbackFailed { .. } => "ROLLBACK-FAILED",
    }
}

fn reason_label(reason: &ManualPlanReason) -> &'static str {
    match reason {
        ManualPlanReason::LiteralDivergence { .. } => "LITERAL-DIVERGENCE",
        ManualPlanReason::CrossFileNeedsTargetModule { .. } => "CROSS-FILE-EXACT",
        ManualPlanReason::CrossCrateOrCrossRepo => "CROSS-CRATE/REPO",
        ManualPlanReason::NearCloneDivergence => "NEAR-CLONE",
        ManualPlanReason::MethodWithReceiver => "METHOD",
        ManualPlanReason::WholeFileMatch => "WHOLE-FILE",
        ManualPlanReason::ReplaceWithDependency { .. } => "REPLACE-WITH-DEP",
        ManualPlanReason::NotAutoExtractable { .. } => "MANUAL",
    }
}

pub fn human_extraction(
    out: &mut impl Write,
    plan: &ExtractionPlan,
    outcomes: &[ActionOutcome],
    mode: ExtractMode,
) -> Result<(), String> {
    let count =
        |pred: fn(&ActionStatus) -> bool| outcomes.iter().filter(|o| pred(&o.status)).count();
    let applied = count(|s| {
        matches!(
            s,
            ActionStatus::AppliedUnverified | ActionStatus::AppliedVerified
        )
    });
    let rolled_back = count(|s| matches!(s, ActionStatus::RolledBack(_)));
    let failed = count(|s| matches!(s, ActionStatus::Failed(_)));
    let rollback_failed = count(|s| matches!(s, ActionStatus::RollbackFailed { .. }));

    let (summary, heading) = match mode {
        ExtractMode::Off => return Ok(()),
        ExtractMode::DryRun => (
            format!(
                "  mode: dry-run | auto-applicable: {} | manual plans: {}",
                plan.actions.len(),
                plan.manual_plans.len()
            ),
            "=== AUTO-APPLICABLE EXTRACTIONS (DRY-RUN) ===",
        ),
        ExtractMode::Apply => (
            format!(
                "  mode: apply | applied: {applied} | rolled-back: {rolled_back} | failed: {failed} | rollback-failed: {rollback_failed} | manual plans: {}",
                plan.manual_plans.len()
            ),
            "=== AUTO-EXTRACTION RESULTS ===",
        ),
    };
    writeln!(out, "\n=== EXTRACTION SUMMARY ===\n{summary}").map_err(io_err)?;

    if !plan.actions.is_empty() {
        writeln!(out, "\n{heading}").map_err(io_err)?;
        for (action, outcome) in plan.actions.iter().zip(outcomes) {
            writeln!(
                out,
                "  [{}] {}: {}",
                status_tag(&outcome.status),
                action.id,
                action.summary
            )
            .map_err(io_err)?;
            if action.kind == ExtractionActionKind::DelegateToDependency {
                let dep_pkg = action
                    .canonical
                    .package_name
                    .as_deref()
                    .unwrap_or(&action.canonical.repo);
                writeln!(
                    out,
                    "    [delegate-to-dep] dependency `{dep_pkg}` ({}) left read-only",
                    action.canonical.repo
                )
                .map_err(io_err)?;
            }
            match &outcome.status {
                ActionStatus::DryRun => writeln!(out, "{}", action.preview_diff).map_err(io_err)?,
                ActionStatus::RolledBack(err) | ActionStatus::Failed(err) => {
                    for line in err.lines() {
                        writeln!(out, "    ! {line}").map_err(io_err)?;
                    }
                }
                ActionStatus::RollbackFailed {
                    error,
                    unrestored_paths,
                } => {
                    for line in error.lines() {
                        writeln!(out, "    ! {line}").map_err(io_err)?;
                    }
                    for path in unrestored_paths {
                        writeln!(out, "    ! unrestored: {path}").map_err(io_err)?;
                    }
                }
                ActionStatus::AppliedUnverified | ActionStatus::AppliedVerified => {}
            }
        }
        if mode == ExtractMode::DryRun {
            writeln!(
                out,
                "Tip: re-run with `--apply` (and `--verify` for cargo check rollback) to write these edits."
            )
            .map_err(io_err)?;
            if plan
                .actions
                .iter()
                .any(|a| a.kind == ExtractionActionKind::NickelContractExtract)
            {
                writeln!(
                    out,
                    "Tip: verify Nickel rewrites with `--verify-cmd`, e.g. `nickel typecheck <file>.ncl` or `lattice import --check <workflow>.ncl`."
                )
                .map_err(io_err)?;
            }
            if plan
                .actions
                .iter()
                .any(|a| a.kind == ExtractionActionKind::LeanSharedExtract)
            {
                writeln!(
                    out,
                    "Tip: kernel-verify Lean rewrites with `--apply --verify-lake` (or `--verify-auto` / `--verify-cmd \"lake build\"`)."
                )
                .map_err(io_err)?;
            }
        }
    }

    if !plan.manual_plans.is_empty() {
        writeln!(out, "\n=== MANUAL EXTRACTION PLANS ===").map_err(io_err)?;
        for (idx, p) in plan.manual_plans.iter().enumerate() {
            writeln!(
                out,
                "  [plan-{} {} J={:.2} C={:.2}] {}/{}::{} (L{}-L{}) <-> {}/{}::{} (L{}-L{})",
                idx + 1,
                reason_label(&p.reason),
                p.jaccard,
                p.containment,
                p.left.repo,
                p.left.path,
                p.left.symbol,
                p.left.start_line,
                p.left.end_line,
                p.right.repo,
                p.right.path,
                p.right.symbol,
                p.right.start_line,
                p.right.end_line,
            )
            .map_err(io_err)?;
            if let ManualPlanReason::ReplaceWithDependency {
                package,
                version,
                symbol,
                already_direct_dep,
                detail,
            } = &p.reason
            {
                let ver = version
                    .as_deref()
                    .map(|v| format!("@{v}"))
                    .unwrap_or_default();
                let dep_status = if *already_direct_dep {
                    "already direct dep"
                } else {
                    "add direct dep"
                };
                writeln!(
                    out,
                    "    dependency: `{package}{ver}` symbol `{symbol}` ({dep_status})"
                )
                .map_err(io_err)?;
                if !detail.is_empty() && detail != &p.guidance {
                    writeln!(out, "    detail: {detail}").map_err(io_err)?;
                }
            }
            if let Some(sig) = &p.suggested_signature {
                writeln!(out, "    scaffold: {sig}").map_err(io_err)?;
            }
            writeln!(out, "    guidance: {}", p.guidance).map_err(io_err)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};
    use vein_core::extract::ExtractionAction;
    use vein_core::index::CodeUnitRef;
    use vein_core::{SourceRole, UnitKind};

    static RENDER_TEST_NONCE: AtomicU64 = AtomicU64::new(0);

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Self {
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let seq = RENDER_TEST_NONCE.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "vein-render-{label}-{}-{nanos}-{seq}",
                std::process::id()
            ));
            fs::create_dir_all(&path).unwrap();
            Self(path)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn emit_extract_dag_dir_writes_nested_files_atomically() {
        let tmp = TempDir::new("dag-ok");
        let out_dir = tmp.0.join("dag-out");
        let plan = ExtractDagPlan {
            bundles: Vec::new(),
            files: BTreeMap::from([
                (
                    "extract-plan.ncl".to_owned(),
                    "{ name = \"ok\" }\n".to_owned(),
                ),
                ("manifest.json".to_owned(), "{}\n".to_owned()),
                (
                    "libs/shared-util/Cargo.toml".to_owned(),
                    "[package]\nname = \"shared-util\"\n".to_owned(),
                ),
                (
                    "libs/shared-util/src/lib.rs".to_owned(),
                    "pub fn f() -> u32 { 1 }\n".to_owned(),
                ),
            ]),
        };

        emit_extract_dag_dir(&out_dir, &plan).expect("valid DAG plan must write cleanly");
        for (rel, expected) in &plan.files {
            let actual = fs::read_to_string(out_dir.join(rel)).unwrap();
            assert_eq!(&actual, expected);
        }
    }

    #[test]
    fn emit_extract_dag_dir_rejects_traversal_and_unsafe_keys_without_partial_writes() {
        for bad_key in [
            "",
            ".",
            "./manifest.json",
            "libs/./a.rs",
            "../escape.txt",
            "libs/../../escape.txt",
            "/etc/passwd",
            "libs//a.rs",
            "libs/",
            "libs\\a.rs",
            "a\0b.rs",
        ] {
            let tmp = TempDir::new("dag-bad-key");
            let out_dir = tmp.0.join("out");
            let plan = ExtractDagPlan {
                bundles: Vec::new(),
                files: BTreeMap::from([
                    ("extract-plan.ncl".to_owned(), "ok".to_owned()),
                    (bad_key.to_owned(), "bad".to_owned()),
                ]),
            };
            let err = emit_extract_dag_dir(&out_dir, &plan)
                .expect_err(&format!("unsafe key {bad_key:?} must be rejected"));
            assert!(
                err.contains("unsafe extract DAG output path"),
                "unexpected error for {bad_key:?}: {err}"
            );
            assert!(
                !out_dir.exists(),
                "output dir must not be created when key {bad_key:?} is rejected"
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn emit_extract_dag_dir_refuses_symlinked_target_dir_and_subdir() {
        use std::os::unix::fs::symlink;

        let tmp = TempDir::new("dag-symlink");
        let real_dir = tmp.0.join("real");
        fs::create_dir_all(&real_dir).unwrap();
        let linked_dir = tmp.0.join("linked-out");
        symlink(&real_dir, &linked_dir).unwrap();

        let plan = ExtractDagPlan {
            bundles: Vec::new(),
            files: BTreeMap::from([("manifest.json".to_owned(), "{}\n".to_owned())]),
        };
        let err = emit_extract_dag_dir(&linked_dir, &plan)
            .expect_err("symlinked target directory must be refused");
        assert!(err.contains("symlink"), "{err}");
        assert!(!real_dir.join("manifest.json").exists());

        // Also refuse a symlinked intermediate directory inside an otherwise normal root.
        let root_dir = tmp.0.join("normal-out");
        fs::create_dir_all(&root_dir).unwrap();
        symlink(&real_dir, root_dir.join("libs")).unwrap();
        let nested_plan = ExtractDagPlan {
            bundles: Vec::new(),
            files: BTreeMap::from([(
                "libs/shared/Cargo.toml".to_owned(),
                "[package]\n".to_owned(),
            )]),
        };
        let err = emit_extract_dag_dir(&root_dir, &nested_plan)
            .expect_err("symlinked intermediate directory must be refused");
        assert!(err.contains("symlink"), "{err}");
        assert!(!real_dir.join("shared").exists());
    }

    #[test]
    fn human_extraction_renders_delegate_to_dependency_action() {
        let make_unit = |repo: &str, role: SourceRole, pkg: Option<&str>| CodeUnitRef {
            repo: repo.to_owned(),
            path: "src/lib.rs".to_owned(),
            kind: UnitKind::Function,
            symbol: "helper".to_owned(),
            start_line: 1,
            end_line: 5,
            line_count: 5,
            token_count: 25,
            blake3: String::new(),
            strict_blake3: String::new(),
            literal_blake3: String::new(),
            is_test: false,
            role,
            visibility: Default::default(),
            package_name: pkg.map(str::to_owned),
        };
        let plan = ExtractionPlan {
            actions: vec![ExtractionAction {
                id: "extract-1".to_owned(),
                kind: ExtractionActionKind::DelegateToDependency,
                canonical: make_unit(
                    "dep:cargo:dep-util@0.1.0",
                    SourceRole::DirectDependency,
                    Some("dep-util"),
                ),
                duplicate: make_unit("app", SourceRole::FirstParty, None),
                edits: Vec::new(),
                summary: "Delegate app/src/lib.rs::helper -> ::dep_util::helper".to_owned(),
                preview_diff: "--- a/src/lib.rs\n+++ b/src/lib.rs\n".to_owned(),
            }],
            manual_plans: Vec::new(),
        };
        let outcomes = vec![ActionOutcome {
            id: "extract-1".to_owned(),
            summary: plan.actions[0].summary.clone(),
            status: ActionStatus::AppliedVerified,
        }];
        let mut buf = Vec::new();
        human_extraction(&mut buf, &plan, &outcomes, ExtractMode::Apply).unwrap();
        let text = String::from_utf8(buf).unwrap();
        assert!(
            text.contains(
                "[APPLIED+VERIFIED] extract-1: Delegate app/src/lib.rs::helper -> ::dep_util::helper"
            ),
            "{text}"
        );
        assert!(
            text.contains(
                "[delegate-to-dep] dependency `dep-util` (dep:cargo:dep-util@0.1.0) left read-only"
            ),
            "{text}"
        );
    }

    #[test]
    fn scorecard_renders_line_integrity_metrics_in_human_and_json() {
        use vein_core::ratchet::{
            E_VEIN_MULTI_ITEM_LINE, LineIntegrityViolation, LineIntegrityViolationCode,
        };

        let card = SubtractiveScorecard {
            total_matches: 0,
            total_clusters: 0,
            total_type_clusters: 0,
            resolved_matches: 0,
            resolved_clusters: 0,
            shrunk_clusters: 0,
            resolved_type_clusters: 0,
            unclaimed_headroom: false,
            ratchet_passed: Some(false),
            non_ws_bytes: 420,
            max_code_line_length_observed: 88,
            line_packing_violations: 1,
            line_integrity_violations: vec![LineIntegrityViolation {
                code: LineIntegrityViolationCode::MultiItemLine,
                repo: "demo".to_owned(),
                path: "src/lib.rs".to_owned(),
                line: 3,
                observed: 2,
                limit: 1,
                detail: "2 top-level item declarations on one line exceeds max_items_per_line 1"
                    .to_owned(),
            }],
            next_target: None,
        };

        let mut text_buf = Vec::new();
        human_scorecard(&mut text_buf, &card).unwrap();
        let text = String::from_utf8(text_buf).unwrap();
        assert!(
            text.contains(
                "non_ws_bytes=420 max_code_line_length_observed=88 line_packing_violations=1"
            ),
            "{text}"
        );
        assert!(text.contains(E_VEIN_MULTI_ITEM_LINE), "{text}");
        assert!(text.contains("ratchet=FAIL"), "{text}");

        let mut json_buf = Vec::new();
        scorecard_json(&mut json_buf, &card).unwrap();
        let val: serde_json::Value = serde_json::from_slice(&json_buf).unwrap();
        assert_eq!(val["non_ws_bytes"], 420);
        assert_eq!(val["max_code_line_length_observed"], 88);
        assert_eq!(val["line_packing_violations"], 1);
        assert_eq!(val["ratchet_passed"], false);
        assert_eq!(
            val["line_integrity_violations"][0]["code"],
            E_VEIN_MULTI_ITEM_LINE
        );
    }

    #[test]
    fn fixpoint_renders_human_and_json_summary() {
        use crate::fixpoint::{FixpointPassSummary, FixpointStatus};

        let summary = FixpointSummary {
            fixpoint_status: FixpointStatus::Converged,
            passes_executed: 3,
            total_plans_applied: 2,
            total_plans_rolled_back: 0,
            total_files_modified: 1,
            initial_clusters: 2,
            final_clusters: 0,
            initial_non_ws_bytes: 512,
            final_non_ws_bytes: 340,
            passes: vec![
                FixpointPassSummary {
                    pass: 1,
                    planned: 1,
                    applied: 1,
                    rolled_back: 0,
                    blocked_skipped: 0,
                },
                FixpointPassSummary {
                    pass: 2,
                    planned: 1,
                    applied: 1,
                    rolled_back: 0,
                    blocked_skipped: 0,
                },
                FixpointPassSummary {
                    pass: 3,
                    planned: 0,
                    applied: 0,
                    rolled_back: 0,
                    blocked_skipped: 0,
                },
            ],
        };

        let mut text_buf = Vec::new();
        human_fixpoint(&mut text_buf, &summary).unwrap();
        let text = String::from_utf8(text_buf).unwrap();
        assert!(
            text.contains("=== FIXPOINT EXTRACTION SUMMARY ==="),
            "{text}"
        );
        assert!(
            text.contains(
                "status: converged | passes: 3 | applied: 2 | rolled-back: 0 | files-modified: 1"
            ),
            "{text}"
        );
        assert!(
            text.contains("clusters: 2 -> 0 | non_ws_bytes: 512 -> 340"),
            "{text}"
        );
        assert!(
            text.contains("pass 3: planned=0 applied=0 rolled_back=0 blocked_skipped=0"),
            "{text}"
        );

        let report = vein_core::Analyzer::new(vein_core::index::AnalysisConfig::default()).finish();
        let plan = ExtractionPlan {
            actions: Vec::new(),
            manual_plans: Vec::new(),
        };
        let mut json_buf = Vec::new();
        extraction_fixpoint_json(
            &mut json_buf,
            &FixpointJsonInput {
                mode: ExtractMode::Apply,
                fixpoint: &summary,
                report: &report,
                plan: &plan,
                outcomes: &[],
                ratchet: None,
                shared_lib_bundles: None,
            },
        )
        .unwrap();
        let val: serde_json::Value = serde_json::from_slice(&json_buf).unwrap();
        assert_eq!(val["mode"], "apply");
        assert_eq!(val["fixpoint_status"], "converged");
        assert_eq!(val["passes_executed"], 3);
        assert_eq!(val["total_plans_applied"], 2);
        assert_eq!(val["total_plans_rolled_back"], 0);
        assert_eq!(val["total_files_modified"], 1);
        assert_eq!(val["initial_clusters"], 2);
        assert_eq!(val["final_clusters"], 0);
        assert_eq!(val["initial_non_ws_bytes"], 512);
        assert_eq!(val["final_non_ws_bytes"], 340);
        assert_eq!(val["passes"].as_array().unwrap().len(), 3);
        assert_eq!(val["passes"][1]["pass"], 2);
        assert_eq!(val["passes"][1]["applied"], 1);
    }

    #[test]
    fn human_algo_equiv_prints_truncation_footer_only_when_exceeding_limit() {
        let make_match = |i: usize| vein_core::algo_equiv::AlgoEquivalenceMatch {
            left_repo: "repo".to_owned(),
            left_path: "src/a.rs".to_owned(),
            left_symbol: format!("fn_a_{i}"),
            left_line: i + 1,
            right_repo: "repo".to_owned(),
            right_path: "src/b.rs".to_owned(),
            right_symbol: format!("fn_b_{i}"),
            right_line: i + 101,
            canonical_ir: "(+ x 1)".to_owned(),
            syntactic_match: i.is_multiple_of(2),
            proof_test: None,
            vermilion_proof: None,
            lean_proof: None,
        };

        // Exactly at the limit: no truncation footer.
        let exact: Vec<_> = (0..ALGO_EQUIV_HUMAN_LIMIT).map(make_match).collect();
        let mut exact_buf = Vec::new();
        human_algo_equiv(&mut exact_buf, &exact, 12).unwrap();
        let exact_text = String::from_utf8(exact_buf).unwrap();
        assert!(
            exact_text.contains("algo-equiv: 25 algorithmic equivalence(s)"),
            "{exact_text}"
        );
        assert!(!exact_text.contains("omitted; pass --json"), "{exact_text}");

        // Over the limit (30 > 25): prints 25 items and a 5-omitted footer.
        let many: Vec<_> = (0..30).map(make_match).collect();
        let mut many_buf = Vec::new();
        human_algo_equiv(&mut many_buf, &many, 15).unwrap();
        let many_text = String::from_utf8(many_buf).unwrap();
        assert!(
            many_text.contains("algo-equiv: 30 algorithmic equivalence(s)"),
            "{many_text}"
        );
        assert!(many_text.contains("fn_a_24"), "{many_text}");
        assert!(!many_text.contains("fn_a_25"), "{many_text}");
        assert!(
            many_text.contains(
                "  ... (5 more algorithmic equivalences omitted; pass --json for all 30)"
            ),
            "{many_text}"
        );
    }
}
