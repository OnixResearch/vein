//! Thin CLI adapter for `seams-core`.
//!
//! Usage:
//!   seams [--json] [--min-jaccard 0.30] [--max-matches 40] [--emit-mneme OUT.json --base-rev HEX --scope project:onix-engineering] <REPO_DIR>...

use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{SystemTime, UNIX_EPOCH};

use seams_core::index::AnalysisConfig;
use seams_core::{Analyzer, ExactMatchKind};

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
    min_jaccard: f64,
    min_containment: f64,
    max_matches: usize,
    emit_mneme: Option<PathBuf>,
    base_rev: String,
    scope: String,
    idempotency_key: String,
}

fn parse_args() -> Result<CliArgs, String> {
    let mut args = std::env::args().skip(1);
    let mut cli = CliArgs {
        repos: Vec::new(),
        format: OutputFormat::Human,
        min_jaccard: 0.30,
        min_containment: 0.55,
        max_matches: 40,
        emit_mneme: None,
        base_rev: String::new(),
        scope: "project:onix-engineering".to_owned(),
        idempotency_key: "seams-scan-1".to_owned(),
    };

    while let Some(arg) = args.next() {
        match arg.as_str() {
            "-h" | "--help" => {
                return Err(
                    "Usage: seams [--json] [--min-jaccard F] [--min-containment F] [--max-matches N] [--emit-mneme PATH --base-rev HEX --scope CLASS:LOCAL --idempotency-key KEY] <REPO_DIR>..."
                        .to_owned(),
                );
            }
            "--json" => cli.format = OutputFormat::Json,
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

    let mut cfg = AnalysisConfig::default();
    cfg.min_jaccard = cli.min_jaccard;
    cfg.min_containment = cli.min_containment;
    cfg.max_matches = cli.max_matches;

    let mut analyzer = Analyzer::new(cfg);
    for repo_dir in &cli.repos {
        let repo_name = repo_dir
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("repo")
            .to_owned();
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
        let cmd = seams_core::mneme::build_workspace_command(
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
            println!(
                "seams: indexed {} files ({} parse-skipped), {} units -> {} cross-repo seams, {} repeated domain types",
                report.files_indexed,
                report.files_skipped_parse_error,
                report.units_indexed,
                report.matches.len(),
                report.repeated_types.len(),
            );
            println!("\n=== TOP CROSS-REPO STRUCTURAL SEAMS ===");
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
