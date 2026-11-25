//! Thin CLI adapter for `vein-core`.
//!
//! Usage:
//!   vein [--json] [--include-same-repo | --cross-repo-only] [--min-jaccard 0.30] [--max-matches 40] [--emit-mneme OUT.json --base-rev HEX --scope project:onix-engineering] <REPO_DIR>...

use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{SystemTime, UNIX_EPOCH};

use vein_core::index::AnalysisConfig;
use vein_core::{Analyzer, CrossRepoPolicy, ExactMatchKind};

const SKIP_DIRS: &[&str] = &[
    ".git",
    "target",
    "vendor",
    "vendor-cargo-deps",
    "fixtures",
    "tests",
    "benches",
    "examples",
    "node_modules",
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum OutputFormat {
    Human,
    Json,
}

struct CliArgs {
    repos: Vec<PathBuf>,
    format: OutputFormat,
    cross_repo: Option<CrossRepoPolicy>,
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
                    "Usage: vein [--json] [--include-same-repo | --cross-repo-only] [--min-jaccard F] [--min-containment F] [--max-matches N] [--emit-mneme PATH --base-rev HEX --scope CLASS:LOCAL --idempotency-key KEY] <REPO_DIR>..."
                        .to_owned(),
                );
            }
            "--json" => cli.format = OutputFormat::Json,
            "--include-same-repo" => cli.cross_repo = Some(CrossRepoPolicy::IncludeSameRepo),
            "--cross-repo-only" => cli.cross_repo = Some(CrossRepoPolicy::CrossRepoOnly),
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
                cli.emit_mneme = Some(PathBuf::from(args.next().ok_or("--emit-mneme requires a path")?));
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

fn walk_rs_files(repo_name: &str, root: &Path, dir: &Path, analyzer: &mut Analyzer) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
    paths.sort();

    for path in paths {
        if path.is_dir() {
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if SKIP_DIRS.contains(&name) || name.starts_with("vendor") {
                continue;
            }
            walk_rs_files(repo_name, root, &path, analyzer);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            let Ok(source) = fs::read_to_string(&path) else {
                continue;
            };
            let rel = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            analyzer.ingest_source(repo_name, &rel, &source);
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
    for repo_dir in &cli.repos {
        let repo_name = resolve_repo_name(repo_dir);
        walk_rs_files(&repo_name, repo_dir, repo_dir, &mut analyzer);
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
            eprintln!("failed to write Mneme command to {}: {err}", out_path.display());
            return ExitCode::FAILURE;
        }
    }

    match cli.format {
        OutputFormat::Json => {
            println!("{}", serde_json::to_string_pretty(&report).unwrap());
        }
        OutputFormat::Human => {
            let (seam_kind, section_heading) = match cross_repo {
                CrossRepoPolicy::CrossRepoOnly => {
                    ("cross-repo seams", "=== TOP CROSS-REPO STRUCTURAL SEAMS ===")
                }
                CrossRepoPolicy::IncludeSameRepo => {
                    ("structural seams", "=== TOP STRUCTURAL SEAMS ===")
                }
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
                    println!("  {:2} repos | {:26} | {}", t.repo_count, t.name, t.repos.join(", "));
                }
            }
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
        assert_eq!(cli.resolved_cross_repo_policy(), CrossRepoPolicy::IncludeSameRepo);
    }

    #[test]
    fn multi_repo_defaults_to_cross_repo_only() {
        let cli = parse(&["/tmp/repo-a", "/tmp/repo-b"]);
        assert_eq!(cli.resolved_cross_repo_policy(), CrossRepoPolicy::CrossRepoOnly);
    }

    #[test]
    fn explicit_flags_override_auto_policy() {
        let single_cross = parse(&["--cross-repo-only", "/tmp/repo-a"]);
        assert_eq!(single_cross.resolved_cross_repo_policy(), CrossRepoPolicy::CrossRepoOnly);

        let multi_same = parse(&["--include-same-repo", "/tmp/repo-a", "/tmp/repo-b"]);
        assert_eq!(multi_same.resolved_cross_repo_policy(), CrossRepoPolicy::IncludeSameRepo);
    }
}
