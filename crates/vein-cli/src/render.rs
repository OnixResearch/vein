//! Human and JSON report formatters. All output goes through a `Write` sink so broken
//! pipes and serialization failures surface as errors instead of panics.

use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

use vein_core::diff_explain::{DivergenceKind, explain_divergence};
use vein_core::extract::{ExtractionPlan, ManualPlanReason, SourceKey};
use vein_core::index::AnalysisReport;
use vein_core::workspace::SharedCrateRecommendation;
use vein_core::{CrossRepoPolicy, ExactMatchKind};

use crate::cli::{CliArgs, ExtractMode};
use crate::runner::{ActionOutcome, ActionStatus};

fn io_err(e: std::io::Error) -> String {
    format!("failed to write output: {e}")
}

fn write_json(out: &mut impl Write, text: serde_json::Result<String>) -> Result<(), String> {
    let text = text.map_err(|e| format!("failed to serialize JSON output: {e}"))?;
    writeln!(out, "{text}").map_err(io_err)
}

/// Pretty JSON for a plain scan report.
pub fn report_json(out: &mut impl Write, report: &AnalysisReport) -> Result<(), String> {
    write_json(out, serde_json::to_string_pretty(report))
}

/// JSON payload for extraction runs.
pub fn extraction_json(
    out: &mut impl Write,
    mode: ExtractMode,
    report: &AnalysisReport,
    plan: &ExtractionPlan,
    outcomes: &[ActionOutcome],
) -> Result<(), String> {
    let to_value = |v: serde_json::Result<serde_json::Value>| {
        v.map_err(|e| format!("failed to serialize JSON output: {e}"))
    };
    let mut payload = serde_json::Map::new();
    payload.insert("mode".to_owned(), mode.as_str().into());
    payload.insert("report".to_owned(), to_value(serde_json::to_value(report))?);
    payload.insert("plan".to_owned(), to_value(serde_json::to_value(plan))?);
    payload.insert(
        "outcomes".to_owned(),
        outcomes.iter().map(ActionOutcome::to_json).collect(),
    );
    write_json(out, serde_json::to_string_pretty(&payload))
}

/// Write a Mneme `workspace-command` JSON record for `report` to `out_path`.
pub fn emit_mneme(cli: &CliArgs, report: &AnalysisReport, out_path: &Path) -> Result<(), String> {
    let (scope_class, scope_local) = cli
        .scope
        .split_once(':')
        .unwrap_or(("project", "onix-engineering"));
    let now_ns = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX))
        .unwrap_or(0);
    let cmd = vein_core::mneme::build_workspace_command(
        report,
        &cli.base_rev,
        scope_class,
        scope_local,
        &cli.idempotency_key,
        now_ns,
        1,
    );
    let text = serde_json::to_string_pretty(&cmd)
        .map_err(|e| format!("failed to serialize Mneme command: {e}"))?;
    fs::write(out_path, text).map_err(|e| {
        format!(
            "failed to write Mneme command to {}: {e}",
            out_path.display()
        )
    })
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
            let lead = c
                .members
                .first()
                .map(|m| format!("{}/{}::{}", m.repo, m.path, m.symbol))
                .unwrap_or_default();
            writeln!(
                out,
                "  [{} {tag} ROI={:.1} copies={} repos={} crates={} dup_loc={}] {lead}",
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
            writeln!(
                out,
                "  [{:?} copies={} repos={}] {}",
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
            if let Some(sig) = &p.suggested_signature {
                writeln!(out, "    scaffold: {sig}").map_err(io_err)?;
            }
            writeln!(out, "    guidance: {}", p.guidance).map_err(io_err)?;
        }
    }
    Ok(())
}
