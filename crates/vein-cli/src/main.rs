//! Thin CLI adapter for `vein-core`.
//!
//! Usage:
//!   vein [--json] [--include-same-repo | --cross-repo-only] [--extract | --fix] [--apply] [--verify] [--verify-cmd CMD] [--extract-to REL_PATH] [--min-jaccard 0.30] [--max-matches 40] [--emit-mneme OUT.json --base-rev HEX --scope project:onix-engineering] <REPO_DIR>...

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{SystemTime, UNIX_EPOCH};

use vein_core::extract::{
    ExtractConfig, ExtractionAction, ExtractionPlan, FileEdit, ManualPlanReason, SourceKey,
    apply_file_edits, plan_extractions,
};
use vein_core::index::{AnalysisConfig, AnalysisReport};
use vein_core::{Analyzer, CrossRepoPolicy, ExactMatchKind};

const SKIP_DIRS: &[&str] = &[
    ".git",
    ".direnv",
    ".pi",
    ".agent",
    ".worktrees",
    ".claude",
    ".hegel",
    ".onix",
    ".cargo",
    ".cairn",
    "target",
    "vendor",
    "vendor-cargo-deps",
    "fixtures",
    "tests",
    "benches",
    "examples",
    "node_modules",
    "result",
];

fn should_skip_dir(name: &str) -> bool {
    SKIP_DIRS.contains(&name)
        || name.starts_with('.')
        || name.starts_with("vendor")
        || name.starts_with("result-")
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OutputFormat {
    Human,
    Json,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExtractMode {
    Off,
    DryRun,
    Apply,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum VerifyMode {
    Off,
    CargoCheck,
    CustomCommand(String),
}

struct CliArgs {
    repos: Vec<PathBuf>,
    format: OutputFormat,
    cross_repo: Option<CrossRepoPolicy>,
    extract_mode: ExtractMode,
    verify_mode: VerifyMode,
    extract_to: Option<String>,
    min_jaccard: f64,
    min_containment: f64,
    max_matches: usize,
    emit_mneme: Option<PathBuf>,
    base_rev: String,
    scope: String,
    idempotency_key: String,
}

impl CliArgs {
    fn resolved_cross_repo_policy(&self) -> CrossRepoPolicy {
        let default_policy = if self.repos.len() == 1 {
            CrossRepoPolicy::IncludeSameRepo
        } else {
            CrossRepoPolicy::CrossRepoOnly
        };
        self.cross_repo.unwrap_or(default_policy)
    }
}

fn parse_args_from<I>(args: I) -> Result<CliArgs, String>
where
    I: IntoIterator<Item = String>,
{
    let mut args = args.into_iter();
    let mut cli = CliArgs {
        repos: Vec::new(),
        format: OutputFormat::Human,
        cross_repo: None,
        extract_mode: ExtractMode::Off,
        verify_mode: VerifyMode::Off,
        extract_to: None,
        min_jaccard: 0.30,
        min_containment: 0.55,
        max_matches: 40,
        emit_mneme: None,
        base_rev: String::new(),
        scope: "project:onix-engineering".to_owned(),
        idempotency_key: "vein-scan-1".to_owned(),
    };

    while let Some(arg) = args.next() {
        match arg.as_str() {
            "-h" | "--help" => {
                return Err(
                    "Usage: vein [--json] [--include-same-repo | --cross-repo-only] [--extract | --fix] [--apply] [--verify] [--verify-cmd CMD] [--extract-to REL_PATH] [--min-jaccard F] [--min-containment F] [--max-matches N] [--emit-mneme PATH --base-rev HEX --scope CLASS:LOCAL --idempotency-key KEY] <REPO_DIR>..."
                        .to_owned(),
                );
            }
            "--json" => cli.format = OutputFormat::Json,
            "--include-same-repo" => cli.cross_repo = Some(CrossRepoPolicy::IncludeSameRepo),
            "--cross-repo-only" => cli.cross_repo = Some(CrossRepoPolicy::CrossRepoOnly),
            "--extract" | "--fix" => {
                if cli.extract_mode == ExtractMode::Off {
                    cli.extract_mode = ExtractMode::DryRun;
                }
            }
            "--apply" => cli.extract_mode = ExtractMode::Apply,
            "--verify" => {
                if cli.verify_mode == VerifyMode::Off {
                    cli.verify_mode = VerifyMode::CargoCheck;
                }
            }
            "--verify-cmd" => {
                let cmd = args.next().ok_or("--verify-cmd requires a shell command")?;
                cli.verify_mode = VerifyMode::CustomCommand(cmd);
            }
            "--extract-to" => {
                let path = args
                    .next()
                    .ok_or("--extract-to requires a crate-relative module path")?;
                cli.extract_to = Some(path);
                if cli.extract_mode == ExtractMode::Off {
                    cli.extract_mode = ExtractMode::DryRun;
                }
            }
            "--min-jaccard" => {
                let v = args.next().ok_or("--min-jaccard requires a float")?;
                cli.min_jaccard = v.parse().map_err(|_| format!("invalid float: {v}"))?;
            }
            "--min-containment" => {
                let v = args.next().ok_or("--min-containment requires a float")?;
                cli.min_containment = v.parse().map_err(|_| format!("invalid float: {v}"))?;
            }
            "--max-matches" => {
                let v = args.next().ok_or("--max-matches requires an integer")?;
                cli.max_matches = v.parse().map_err(|_| format!("invalid usize: {v}"))?;
            }
            "--emit-mneme" => {
                cli.emit_mneme = Some(PathBuf::from(
                    args.next().ok_or("--emit-mneme requires a path")?,
                ));
            }
            "--base-rev" => {
                cli.base_rev = args.next().ok_or("--base-rev requires a revision hex")?;
            }
            "--scope" => {
                cli.scope = args.next().ok_or("--scope requires CLASS:LOCAL")?;
            }
            "--idempotency-key" => {
                cli.idempotency_key = args.next().ok_or("--idempotency-key requires a value")?;
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown flag: {other}"));
            }
            path => cli.repos.push(PathBuf::from(path)),
        }
    }
    if cli.repos.is_empty() {
        return Err("provide at least one repository directory".to_owned());
    }
    Ok(cli)
}

fn parse_args() -> Result<CliArgs, String> {
    parse_args_from(std::env::args().skip(1))
}

fn resolve_repo_name(repo_dir: &Path) -> String {
    if let Some(name) = repo_dir.file_name().and_then(|n| n.to_str()) {
        return name.to_owned();
    }
    if let Ok(canonical) = fs::canonicalize(repo_dir)
        && let Some(name) = canonical.file_name().and_then(|n| n.to_str())
    {
        return name.to_owned();
    }
    "repo".to_owned()
}

fn walk_rs_files(
    repo_name: &str,
    root: &Path,
    dir: &Path,
    analyzer: &mut Analyzer,
    mut capture: Option<&mut BTreeMap<SourceKey, String>>,
) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
    paths.sort();

    for path in paths {
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if should_skip_dir(name) {
                continue;
            }
            walk_rs_files(repo_name, root, &path, analyzer, capture.as_deref_mut());
        } else if meta.is_file() && path.extension().and_then(|e| e.to_str()) == Some("rs") {
            let Ok(source) = fs::read_to_string(&path) else {
                continue;
            };
            let rel = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            analyzer.ingest_source(repo_name, &rel, &source);
            if let Some(map) = capture.as_deref_mut() {
                map.insert((repo_name.to_owned(), rel), source);
            }
        }
    }
}

#[derive(Debug, Clone)]
enum ActionStatus {
    DryRun,
    AppliedUnverified,
    AppliedVerified,
    RolledBack(String),
    Failed(String),
}

struct ActionOutcome {
    id: String,
    summary: String,
    status: ActionStatus,
}

impl ActionOutcome {
    fn to_json(&self) -> serde_json::Value {
        match &self.status {
            ActionStatus::DryRun => serde_json::json!({
                "id": self.id,
                "summary": self.summary,
                "status": "dry-run",
            }),
            ActionStatus::AppliedUnverified => serde_json::json!({
                "id": self.id,
                "summary": self.summary,
                "status": "applied",
                "verified": false,
            }),
            ActionStatus::AppliedVerified => serde_json::json!({
                "id": self.id,
                "summary": self.summary,
                "status": "applied",
                "verified": true,
            }),
            ActionStatus::RolledBack(err) => serde_json::json!({
                "id": self.id,
                "summary": self.summary,
                "status": "rolled-back",
                "error": err,
            }),
            ActionStatus::Failed(err) => serde_json::json!({
                "id": self.id,
                "summary": self.summary,
                "status": "failed",
                "error": err,
            }),
        }
    }
}

fn execute_plan(
    plan: &ExtractionPlan,
    mode: ExtractMode,
    verify_mode: &VerifyMode,
    repo_roots: &BTreeMap<String, PathBuf>,
    original_sources: &BTreeMap<SourceKey, String>,
) -> Vec<ActionOutcome> {
    if mode != ExtractMode::Apply {
        return plan
            .actions
            .iter()
            .map(|a| ActionOutcome {
                id: a.id.clone(),
                summary: a.summary.clone(),
                status: ActionStatus::DryRun,
            })
            .collect();
    }

    let mut accepted_edits: BTreeMap<SourceKey, Vec<FileEdit>> = BTreeMap::new();
    let mut outcomes = Vec::with_capacity(plan.actions.len());

    for action in &plan.actions {
        let outcome = apply_single_action(
            action,
            verify_mode,
            repo_roots,
            original_sources,
            &mut accepted_edits,
        );
        outcomes.push(outcome);
    }
    outcomes
}

fn apply_single_action(
    action: &ExtractionAction,
    verify_mode: &VerifyMode,
    repo_roots: &BTreeMap<String, PathBuf>,
    original_sources: &BTreeMap<SourceKey, String>,
    accepted_edits: &mut BTreeMap<SourceKey, Vec<FileEdit>>,
) -> ActionOutcome {
    let mut grouped: BTreeMap<SourceKey, Vec<&FileEdit>> = BTreeMap::new();
    for edit in &action.edits {
        grouped
            .entry((edit.repo.clone(), edit.path.clone()))
            .or_default()
            .push(edit);
    }

    // Render all candidate file contents first before touching disk.
    let mut rendered: Vec<(SourceKey, PathBuf, String)> = Vec::new();
    for (key, new_edits) in &grouped {
        let Some(root) = repo_roots.get(&key.0) else {
            return ActionOutcome {
                id: action.id.clone(),
                summary: action.summary.clone(),
                status: ActionStatus::Failed(format!("unknown repository root for `{}`", key.0)),
            };
        };
        let mut combined: Vec<&FileEdit> = accepted_edits
            .get(key)
            .map(|v| v.iter().collect())
            .unwrap_or_default();
        combined.extend(new_edits.iter().copied());

        let original = original_sources.get(key).map(String::as_str);
        match apply_file_edits(original, &combined) {
            Ok(content) => rendered.push((key.clone(), root.join(&key.1), content)),
            Err(err) => {
                return ActionOutcome {
                    id: action.id.clone(),
                    summary: action.summary.clone(),
                    status: ActionStatus::Failed(err),
                };
            }
        }
    }

    // Write candidate files to disk.
    for (_, abs_path, content) in &rendered {
        if let Some(parent) = abs_path.parent()
            && let Err(err) = fs::create_dir_all(parent)
        {
            rollback_files(&rendered, original_sources, accepted_edits);
            return ActionOutcome {
                id: action.id.clone(),
                summary: action.summary.clone(),
                status: ActionStatus::RolledBack(format!(
                    "failed to create parent dir for {}: {err}",
                    abs_path.display()
                )),
            };
        }
        if let Err(err) = fs::write(abs_path, content) {
            rollback_files(&rendered, original_sources, accepted_edits);
            return ActionOutcome {
                id: action.id.clone(),
                summary: action.summary.clone(),
                status: ActionStatus::RolledBack(format!(
                    "failed to write {}: {err}",
                    abs_path.display()
                )),
            };
        }
    }

    // Verify if requested; roll back on verification failure.
    if *verify_mode != VerifyMode::Off {
        let verify_dir = repo_roots
            .get(&action.canonical.repo)
            .map(PathBuf::as_path)
            .unwrap_or_else(|| Path::new("."));
        if let Err(err) = run_verification(verify_mode, verify_dir) {
            rollback_files(&rendered, original_sources, accepted_edits);
            return ActionOutcome {
                id: action.id.clone(),
                summary: action.summary.clone(),
                status: ActionStatus::RolledBack(err),
            };
        }
    }

    for (key, new_edits) in grouped {
        accepted_edits
            .entry(key)
            .or_default()
            .extend(new_edits.into_iter().cloned());
    }

    ActionOutcome {
        id: action.id.clone(),
        summary: action.summary.clone(),
        status: if *verify_mode == VerifyMode::Off {
            ActionStatus::AppliedUnverified
        } else {
            ActionStatus::AppliedVerified
        },
    }
}

fn rollback_files(
    touched: &[(SourceKey, PathBuf, String)],
    original_sources: &BTreeMap<SourceKey, String>,
    accepted_edits: &BTreeMap<SourceKey, Vec<FileEdit>>,
) {
    for (key, abs_path, _) in touched {
        let original = original_sources.get(key).map(String::as_str);
        let prior: Vec<&FileEdit> = accepted_edits
            .get(key)
            .map(|v| v.iter().collect())
            .unwrap_or_default();
        if original.is_none() && prior.is_empty() {
            let _ = fs::remove_file(abs_path);
        } else if let Ok(restored) = apply_file_edits(original, &prior) {
            let _ = fs::write(abs_path, restored);
        }
    }
}

fn run_verification(verify_mode: &VerifyMode, working_dir: &Path) -> Result<(), String> {
    let output = match verify_mode {
        VerifyMode::Off => return Ok(()),
        VerifyMode::CargoCheck => Command::new("cargo")
            .args(["check", "--all-targets"])
            .current_dir(working_dir)
            .output()
            .map_err(|e| format!("failed to spawn `cargo check --all-targets`: {e}"))?,
        VerifyMode::CustomCommand(cmd) => Command::new("sh")
            .args(["-c", cmd])
            .current_dir(working_dir)
            .output()
            .map_err(|e| format!("failed to spawn verify command `{cmd}`: {e}"))?,
    };

    if output.status.success() {
        Ok(())
    } else {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let snippet: String = stderr.lines().take(8).collect::<Vec<_>>().join("\n");
        Err(format!(
            "verification exited with {}:\n{snippet}",
            output.status
        ))
    }
}

fn print_human_scan(report: &AnalysisReport, cross_repo: CrossRepoPolicy) {
    let (seam_kind, section_heading) = match cross_repo {
        CrossRepoPolicy::CrossRepoOnly => {
            ("cross-repo seams", "=== TOP CROSS-REPO STRUCTURAL SEAMS ===")
        }
        CrossRepoPolicy::IncludeSameRepo => ("structural seams", "=== TOP STRUCTURAL SEAMS ==="),
    };
    println!(
        "vein: indexed {} files ({} parse-skipped), {} units -> {} {seam_kind}, {} repeated domain types",
        report.files_indexed,
        report.files_skipped_parse_error,
        report.units_indexed,
        report.matches.len(),
        report.repeated_types.len(),
    );
    println!("\n{section_heading}");
    for m in &report.matches {
        let tag = match m.exact_ast_match {
            ExactMatchKind::ExactNormalizedAst => "EXACT",
            ExactMatchKind::NearClone => "NEAR ",
        };
        println!(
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
        );
    }
    if !report.repeated_types.is_empty() {
        println!("\n=== REPEATED DOMAIN TYPES ===");
        for t in report.repeated_types.iter().take(20) {
            println!(
                "  {:2} repos | {:26} | {}",
                t.repo_count,
                t.name,
                t.repos.join(", ")
            );
        }
    }
}

fn print_human_extraction(
    plan: &ExtractionPlan,
    outcomes: &[ActionOutcome],
    mode: ExtractMode,
) {
    let applied = outcomes
        .iter()
        .filter(|o| {
            matches!(
                o.status,
                ActionStatus::AppliedUnverified | ActionStatus::AppliedVerified
            )
        })
        .count();
    let rolled_back = outcomes
        .iter()
        .filter(|o| matches!(o.status, ActionStatus::RolledBack(_)))
        .count();
    let failed = outcomes
        .iter()
        .filter(|o| matches!(o.status, ActionStatus::Failed(_)))
        .count();

    println!("\n=== EXTRACTION SUMMARY ===");
    match mode {
        ExtractMode::DryRun => {
            println!(
                "  mode: dry-run | auto-applicable: {} | manual plans: {}",
                plan.actions.len(),
                plan.manual_plans.len()
            );
        }
        ExtractMode::Apply => {
            println!(
                "  mode: apply | applied: {applied} | rolled-back: {rolled_back} | failed: {failed} | manual plans: {}",
                plan.manual_plans.len()
            );
        }
        ExtractMode::Off => return,
    }

    if !plan.actions.is_empty() {
        let heading = match mode {
            ExtractMode::DryRun => "=== AUTO-APPLICABLE EXTRACTIONS (DRY-RUN) ===",
            ExtractMode::Apply => "=== AUTO-EXTRACTION RESULTS ===",
            ExtractMode::Off => "",
        };
        println!("\n{heading}");
        for (action, outcome) in plan.actions.iter().zip(outcomes) {
            let status_tag = match &outcome.status {
                ActionStatus::DryRun => "DRY-RUN",
                ActionStatus::AppliedUnverified => "APPLIED",
                ActionStatus::AppliedVerified => "APPLIED+VERIFIED",
                ActionStatus::RolledBack(_) => "ROLLED-BACK",
                ActionStatus::Failed(_) => "FAILED",
            };
            println!("  [{}] {}: {}", status_tag, action.id, action.summary);
            match &outcome.status {
                ActionStatus::DryRun => {
                    println!("{}", action.preview_diff);
                }
                ActionStatus::RolledBack(err) | ActionStatus::Failed(err) => {
                    for line in err.lines() {
                        println!("    ! {line}");
                    }
                }
                ActionStatus::AppliedUnverified | ActionStatus::AppliedVerified => {}
            }
        }
        if mode == ExtractMode::DryRun {
            println!("Tip: re-run with `--apply` (and `--verify` for cargo check rollback) to write these edits.");
        }
    }

    if !plan.manual_plans.is_empty() {
        println!("\n=== MANUAL EXTRACTION PLANS ===");
        for (idx, p) in plan.manual_plans.iter().enumerate() {
            let label = match &p.reason {
                ManualPlanReason::LiteralDivergence { .. } => "LITERAL-DIVERGENCE",
                ManualPlanReason::CrossFileNeedsTargetModule { .. } => "CROSS-FILE-EXACT",
                ManualPlanReason::CrossCrateOrCrossRepo => "CROSS-CRATE/REPO",
                ManualPlanReason::NearCloneDivergence => "NEAR-CLONE",
                ManualPlanReason::MethodWithReceiver => "METHOD",
                ManualPlanReason::WholeFileMatch => "WHOLE-FILE",
                ManualPlanReason::NotAutoExtractable { .. } => "MANUAL",
            };
            println!(
                "  [plan-{} {label} J={:.2} C={:.2}] {}/{}::{} (L{}-L{}) <-> {}/{}::{} (L{}-L{})",
                idx + 1,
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
            );
            if let Some(sig) = &p.suggested_signature {
                println!("    scaffold: {sig}");
            }
            println!("    guidance: {}", p.guidance);
        }
    }
}

fn main() -> ExitCode {
    let cli = match parse_args() {
        Ok(c) => c,
        Err(msg) => {
            eprintln!("{msg}");
            return ExitCode::from(2);
        }
    };

    let cross_repo = cli.resolved_cross_repo_policy();
    let cfg = AnalysisConfig {
        cross_repo,
        min_jaccard: cli.min_jaccard,
        min_containment: cli.min_containment,
        max_matches: cli.max_matches,
        ..Default::default()
    };

    let mut analyzer = Analyzer::new(cfg);
    let mut repo_roots: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut captured_sources: BTreeMap<SourceKey, String> = BTreeMap::new();
    let capture_enabled = cli.extract_mode != ExtractMode::Off;

    for repo_dir in &cli.repos {
        let repo_name = resolve_repo_name(repo_dir);
        repo_roots
            .entry(repo_name.clone())
            .or_insert_with(|| repo_dir.clone());
        walk_rs_files(
            &repo_name,
            repo_dir,
            repo_dir,
            &mut analyzer,
            if capture_enabled {
                Some(&mut captured_sources)
            } else {
                None
            },
        );
    }

    let report = analyzer.finish();

    if let Some(out_path) = &cli.emit_mneme {
        let (scope_class, scope_local) = cli
            .scope
            .split_once(':')
            .unwrap_or(("project", "onix-engineering"));
        let now_ns = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos() as u64)
            .unwrap_or(0);
        let cmd = vein_core::mneme::build_workspace_command(
            &report,
            &cli.base_rev,
            scope_class,
            scope_local,
            &cli.idempotency_key,
            now_ns,
            1,
        );
        if let Err(err) = fs::write(out_path, serde_json::to_string_pretty(&cmd).unwrap()) {
            eprintln!(
                "failed to write Mneme command to {}: {err}",
                out_path.display()
            );
            return ExitCode::FAILURE;
        }
    }

    if cli.extract_mode != ExtractMode::Off {
        let extract_cfg = ExtractConfig {
            extract_to: cli.extract_to.clone(),
        };
        let plan = plan_extractions(&report, &captured_sources, &extract_cfg);
        let outcomes = execute_plan(
            &plan,
            cli.extract_mode,
            &cli.verify_mode,
            &repo_roots,
            &captured_sources,
        );

        match cli.format {
            OutputFormat::Json => {
                let mode_str = match cli.extract_mode {
                    ExtractMode::DryRun => "dry-run",
                    ExtractMode::Apply => "apply",
                    ExtractMode::Off => "off",
                };
                let payload = serde_json::json!({
                    "mode": mode_str,
                    "report": report,
                    "plan": plan,
                    "outcomes": outcomes.iter().map(ActionOutcome::to_json).collect::<Vec<_>>(),
                });
                println!("{}", serde_json::to_string_pretty(&payload).unwrap());
            }
            OutputFormat::Human => {
                print_human_scan(&report, cross_repo);
                print_human_extraction(&plan, &outcomes, cli.extract_mode);
            }
        }
        return ExitCode::SUCCESS;
    }

    match cli.format {
        OutputFormat::Json => {
            println!("{}", serde_json::to_string_pretty(&report).unwrap());
        }
        OutputFormat::Human => {
            print_human_scan(&report, cross_repo);
        }
    }
    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(args: &[&str]) -> CliArgs {
        parse_args_from(args.iter().map(|s| (*s).to_owned())).expect("valid CLI args")
    }

    #[test]
    fn single_repo_defaults_to_include_same_repo() {
        let cli = parse(&["/tmp/repo-a"]);
        assert_eq!(
            cli.resolved_cross_repo_policy(),
            CrossRepoPolicy::IncludeSameRepo
        );
    }

    #[test]
    fn multi_repo_defaults_to_cross_repo_only() {
        let cli = parse(&["/tmp/repo-a", "/tmp/repo-b"]);
        assert_eq!(
            cli.resolved_cross_repo_policy(),
            CrossRepoPolicy::CrossRepoOnly
        );
    }

    #[test]
    fn explicit_flags_override_auto_policy() {
        let single_cross = parse(&["--cross-repo-only", "/tmp/repo-a"]);
        assert_eq!(
            single_cross.resolved_cross_repo_policy(),
            CrossRepoPolicy::CrossRepoOnly
        );

        let multi_same = parse(&["--include-same-repo", "/tmp/repo-a", "/tmp/repo-b"]);
        assert_eq!(
            multi_same.resolved_cross_repo_policy(),
            CrossRepoPolicy::IncludeSameRepo
        );
    }

    #[test]
    fn extract_and_fix_flags_default_to_dry_run_and_support_apply_verify() {
        let dry = parse(&["--extract", "/tmp/repo-a"]);
        assert_eq!(dry.extract_mode, ExtractMode::DryRun);
        assert_eq!(dry.verify_mode, VerifyMode::Off);

        let fix_alias = parse(&["--fix", "/tmp/repo-a"]);
        assert_eq!(fix_alias.extract_mode, ExtractMode::DryRun);

        let applied = parse(&[
            "--extract",
            "--apply",
            "--verify",
            "--extract-to",
            "src/vein_shared.rs",
            "/tmp/repo-a",
        ]);
        assert_eq!(applied.extract_mode, ExtractMode::Apply);
        assert_eq!(applied.verify_mode, VerifyMode::CargoCheck);
        assert_eq!(applied.extract_to.as_deref(), Some("src/vein_shared.rs"));

        let custom = parse(&["--apply", "--verify-cmd", "cargo test", "/tmp/repo-a"]);
        assert_eq!(custom.extract_mode, ExtractMode::Apply);
        assert_eq!(
            custom.verify_mode,
            VerifyMode::CustomCommand("cargo test".to_owned())
        );
    }

    #[test]
    fn walk_rs_files_skips_hidden_worktrees_direnv_result_and_symlinks() {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root = std::env::temp_dir().join(format!("vein-walk-skip-test-{nonce}"));
        let src_dir = root.join("src");
        let direnv_dir = root.join(".direnv/flake-inputs/abc-source/src");
        let pi_dir = root.join(".pi/worktrees/feat/src");
        let result_dir = root.join("result-check/src");
        let external_dir = std::env::temp_dir().join(format!("vein-walk-ext-{nonce}"));

        fs::create_dir_all(&src_dir).unwrap();
        fs::create_dir_all(&direnv_dir).unwrap();
        fs::create_dir_all(&pi_dir).unwrap();
        fs::create_dir_all(&result_dir).unwrap();
        fs::create_dir_all(&external_dir).unwrap();

        let sample = "pub fn compute(x: usize) -> usize { let a = x + 1; let b = a * 2; b + a }\n";
        fs::write(src_dir.join("lib.rs"), sample).unwrap();
        fs::write(direnv_dir.join("lib.rs"), sample).unwrap();
        fs::write(pi_dir.join("lib.rs"), sample).unwrap();
        fs::write(result_dir.join("lib.rs"), sample).unwrap();
        fs::write(external_dir.join("lib.rs"), sample).unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink(&external_dir, root.join("linked_dep")).unwrap();

        let mut analyzer = Analyzer::new(AnalysisConfig::default());
        walk_rs_files("demo", &root, &root, &mut analyzer, None);
        let report = analyzer.finish();

        let _ = fs::remove_dir_all(&root);
        let _ = fs::remove_dir_all(&external_dir);

        assert_eq!(report.files_indexed, 1);
        assert!(report.matches.is_empty());
    }
}
