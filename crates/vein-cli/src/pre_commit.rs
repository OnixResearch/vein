//! Fast staged-file pre-commit gate (`vein pre-commit`).
//!
//! Inspects ONLY the exact staged blob contents (`git diff --cached` + `git show :<path>`)
//! for supported source files (`.rs`, `.ncl`, `.nssa`) so unstaged working-tree edits never
//! leak into commit validation. Reuses the in-memory `vein guard` engine (and optional
//! resident `vein daemon` Unix socket) once across the entire staged batch.
//!
//! Also supports `vein pre-commit --install` to install an idempotent, portable, zero-`/home/`
//! hook block honoring `core.hooksPath` (or `.git/hooks/pre-commit`).

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use clap::Parser;
use vein_core::fleet_index::FleetLeafIndex;

use crate::guard::{
    GuardEvalInput, GuardReport, evaluate_guard_in_memory, guard_supported_language,
    load_guard_fleet_index, load_guard_mneme_decisions, load_optional_valence_cache,
};

/// Wire schema identifier for `vein pre-commit --json`.
pub const PRE_COMMIT_SCHEMA: &str = "vein.pre-commit.v1";

const HOOK_BEGIN_MARKER: &str = "# BEGIN VEIN-PRE-COMMIT-HOOK";
const HOOK_END_MARKER: &str = "# END VEIN-PRE-COMMIT-HOOK";

/// Command-line arguments for `vein pre-commit`.
#[derive(Debug, Clone, Parser)]
#[command(
    name = "vein pre-commit",
    about = "Fast staged-file pre-commit guard for weaker semantic drift, pure-core effect leaks, and fleet duplicates"
)]
pub struct PreCommitArgs {
    /// Repository directory (defaults to enclosing git worktree root or `.`).
    #[arg(long, value_name = "DIR")]
    pub repo: Option<PathBuf>,

    /// Pre-built fleet leaf-crate index JSON (`vein --build-fleet-index`).
    /// Falls back to `$VEIN_FLEET_INDEX` or `~/.cache/vein/onixresearch-fleet-index.json` if present.
    #[arg(long, value_name = "PATH")]
    pub fleet_index: Option<PathBuf>,

    /// Disable automatic ambient fleet index discovery (`~/.cache/vein/onixresearch-fleet-index.json`).
    #[arg(long)]
    pub no_fleet_index: bool,

    /// Optional Mneme human-decisions JSON file to suppress rejected seams/drifts.
    #[arg(long, value_name = "PATH")]
    pub mneme_decisions: Option<PathBuf>,

    /// Optional Valence proof-cache JSON (`valence.verification-cache.v1`).
    #[arg(long, value_name = "PATH")]
    pub valence_cache: Option<PathBuf>,

    /// Path prefix or glob treated as a pure/core scope for `[effect-leak]` checks (repeatable).
    #[arg(long, value_name = "GLOB_OR_PREFIX")]
    pub pure_scope: Vec<String>,

    /// Optional Unix socket path of a resident `vein daemon` (falls back to `$VEIN_DAEMON_SOCKET` or in-process).
    #[arg(long, value_name = "PATH")]
    pub daemon_socket: Option<PathBuf>,

    /// Exit non-zero if any `duplicate-primitive` finding is reported (advisory by default).
    #[arg(long)]
    pub fail_on_duplicates: bool,

    /// Do not block commits on `weaker-drift` findings (blocking by default).
    #[arg(long)]
    pub no_fail_on_weaker_drift: bool,

    /// Do not block commits on `effect-leak` findings (blocking by default).
    #[arg(long)]
    pub no_fail_on_effect_leaks: bool,

    /// Verify weaker-drift findings in Lean 4 via `lean --stdin`.
    #[arg(long)]
    pub verify_lean: bool,

    /// Install an idempotent, portable `vein pre-commit` hook block into the repository's active
    /// git hooks directory (`core.hooksPath` if configured, otherwise `.git/hooks/pre-commit`).
    #[arg(long)]
    pub install: bool,

    /// Emit structured JSON output (`vein.pre-commit.v1`).
    #[arg(long)]
    pub json: bool,
}

/// Parse `vein pre-commit ...` arguments and execute.
pub fn run_pre_commit_from_args(args: Vec<OsString>) -> Result<(), String> {
    let parsed = PreCommitArgs::parse_from(args);
    run_pre_commit(&parsed)
}

fn resolve_repo_root(explicit: Option<&Path>) -> Result<PathBuf, String> {
    let base = match explicit {
        Some(p) => p.to_path_buf(),
        None => std::env::current_dir()
            .map_err(|e| format!("failed to resolve current directory: {e}"))?,
    };
    let output = Command::new("git")
        .arg("-C")
        .arg(&base)
        .args(["rev-parse", "--show-toplevel"])
        .output()
        .map_err(|e| format!("failed to invoke git: {e}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "not a git repository at {}: {}",
            base.display(),
            stderr.trim()
        ));
    }
    let root_str = String::from_utf8(output.stdout)
        .map_err(|e| format!("git rev-parse output is not valid UTF-8: {e}"))?;
    let trimmed = root_str.trim();
    if trimmed.is_empty() {
        return Err(format!(
            "git rev-parse returned empty root for {}",
            base.display()
        ));
    }
    Ok(PathBuf::from(trimmed))
}

fn resolve_hook_path(repo_root: &Path) -> Result<PathBuf, String> {
    let hooks_path_out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["config", "--get", "core.hooksPath"])
        .output()
        .map_err(|e| format!("failed to query git core.hooksPath: {e}"))?;
    if hooks_path_out.status.success() {
        let configured = String::from_utf8_lossy(&hooks_path_out.stdout)
            .trim()
            .to_owned();
        if !configured.is_empty() {
            let dir = PathBuf::from(&configured);
            let abs_dir = if dir.is_absolute() {
                dir
            } else {
                repo_root.join(dir)
            };
            return Ok(abs_dir.join("pre-commit"));
        }
    }
    let git_path_out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["rev-parse", "--git-path", "hooks/pre-commit"])
        .output()
        .map_err(|e| format!("failed to resolve git hooks path: {e}"))?;
    if !git_path_out.status.success() {
        return Err(format!(
            "git rev-parse --git-path hooks/pre-commit failed: {}",
            String::from_utf8_lossy(&git_path_out.stderr).trim()
        ));
    }
    let rel = String::from_utf8_lossy(&git_path_out.stdout)
        .trim()
        .to_owned();
    let p = PathBuf::from(rel);
    Ok(if p.is_absolute() {
        p
    } else {
        repo_root.join(p)
    })
}

fn hook_block(args: &PreCommitArgs) -> String {
    let mut flags = Vec::new();
    if args.fail_on_duplicates {
        flags.push("--fail-on-duplicates");
    }
    if args.no_fail_on_weaker_drift {
        flags.push("--no-fail-on-weaker-drift");
    }
    if args.no_fail_on_effect_leaks {
        flags.push("--no-fail-on-effect-leaks");
    }
    if args.verify_lean {
        flags.push("--verify-lean");
    }
    let cmd = if flags.is_empty() {
        "vein pre-commit".to_owned()
    } else {
        format!("vein pre-commit {}", flags.join(" "))
    };
    format!(
        "{HOOK_BEGIN_MARKER}\nif command -v vein >/dev/null 2>&1; then\n  {cmd} || exit $?\nfi\n{HOOK_END_MARKER}"
    )
}

/// Merge `block` idempotently into `existing` shell script content, placing it before any
/// early-terminating `exec` block or trailing `exit 0` so the hook always executes.
pub(crate) fn merge_hook_content(existing: Option<&str>, block: &str) -> String {
    let Some(content) = existing else {
        return format!("#!/bin/sh\nset -eu\n\n{block}\n");
    };
    if content.trim().is_empty() {
        return format!("#!/bin/sh\nset -eu\n\n{block}\n");
    }

    // Idempotent in-place replacement if markers already exist.
    if let (Some(start), Some(end_marker_start)) = (
        content.find(HOOK_BEGIN_MARKER),
        content.find(HOOK_END_MARKER),
    ) && end_marker_start >= start
    {
        let end = end_marker_start + HOOK_END_MARKER.len();
        let mut out = String::with_capacity(content.len() + block.len());
        out.push_str(&content[..start]);
        out.push_str(block);
        out.push_str(&content[end..]);
        if !out.ends_with('\n') {
            out.push('\n');
        }
        return out;
    }

    let lines: Vec<&str> = content.lines().collect();
    // Locate earliest top-level `if` block containing `exec `, or earliest top-level `exec `,
    // or trailing `exit 0`.
    let mut insert_idx: Option<usize> = None;
    let mut i = 0usize;
    while i < lines.len() {
        let trimmed = lines[i].trim_start();
        if trimmed.starts_with('#') {
            i += 1;
            continue;
        }
        if trimmed.starts_with("exec ") {
            insert_idx = Some(i);
            break;
        }
        if trimmed.starts_with("if ") {
            let block_start = i;
            let mut depth = 1usize;
            let mut has_exec = false;
            i += 1;
            while i < lines.len() && depth > 0 {
                let inner = lines[i].trim_start();
                if !inner.starts_with('#') {
                    if inner.starts_with("if ") {
                        depth += 1;
                    } else if inner == "fi" || inner.starts_with("fi ") || inner.starts_with("fi;")
                    {
                        depth -= 1;
                    } else if inner.starts_with("exec ") {
                        has_exec = true;
                    }
                }
                i += 1;
            }
            if has_exec {
                insert_idx = Some(block_start);
                break;
            }
            continue;
        }
        i += 1;
    }

    if insert_idx.is_none() {
        // Check for a trailing `exit 0` line.
        for idx in (0..lines.len()).rev() {
            let trimmed = lines[idx].trim();
            if trimmed.is_empty() || trimmed.starts_with('#') {
                continue;
            }
            if trimmed == "exit 0" {
                insert_idx = Some(idx);
            }
            break;
        }
    }

    let mut out = String::with_capacity(content.len() + block.len() + 4);
    match insert_idx {
        Some(idx) => {
            for line in &lines[..idx] {
                out.push_str(line);
                out.push('\n');
            }
            if idx > 0 && !lines[idx - 1].trim().is_empty() {
                out.push('\n');
            }
            out.push_str(block);
            out.push_str("\n\n");
            for line in &lines[idx..] {
                out.push_str(line);
                out.push('\n');
            }
        }
        None => {
            out.push_str(content);
            if !out.ends_with('\n') {
                out.push('\n');
            }
            out.push('\n');
            out.push_str(block);
            out.push('\n');
        }
    }
    out
}

fn install_hook(repo_root: &Path, args: &PreCommitArgs) -> Result<(), String> {
    let hook_path = resolve_hook_path(repo_root)?;
    if let Some(parent) = hook_path.parent() {
        fs::create_dir_all(parent).map_err(|e| {
            format!(
                "failed to create hooks directory {}: {e}",
                parent.display()
            )
        })?;
    }
    let existing = if hook_path.exists() {
        Some(
            fs::read_to_string(&hook_path)
                .map_err(|e| format!("failed to read {}: {e}", hook_path.display()))?,
        )
    } else {
        None
    };
    let merged = merge_hook_content(existing.as_deref(), &hook_block(args));
    fs::write(&hook_path, merged.as_bytes())
        .map_err(|e| format!("failed to write {}: {e}", hook_path.display()))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mut perms = fs::metadata(&hook_path)
            .map_err(|e| format!("failed to stat {}: {e}", hook_path.display()))?
            .permissions();
        perms.set_mode(perms.mode() | 0o111);
        fs::set_permissions(&hook_path, perms)
            .map_err(|e| format!("failed to chmod +x {}: {e}", hook_path.display()))?;
    }
    if args.json {
        let payload = serde_json::json!({
            "schema": PRE_COMMIT_SCHEMA,
            "mode": "install",
            "hook_path": hook_path.display().to_string(),
            "installed": true,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload)
                .map_err(|e| format!("JSON serialization failed: {e}"))?
        );
    } else {
        println!("vein pre-commit: installed hook at {}", hook_path.display());
    }
    Ok(())
}

fn list_staged_files(repo_root: &Path) -> Result<Vec<String>, String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["diff", "--cached", "--name-only", "--diff-filter=ACM", "-z"])
        .output()
        .map_err(|e| format!("failed to list staged files: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "git diff --cached failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    let mut paths = Vec::new();
    for raw in output.stdout.split(|&b| b == 0) {
        if raw.is_empty() {
            continue;
        }
        let Ok(rel) = std::str::from_utf8(raw) else {
            continue;
        };
        paths.push(rel.to_owned());
    }
    Ok(paths)
}

fn read_staged_blob(repo_root: &Path, rel_path: &str) -> Result<Option<String>, String> {
    let spec = format!(":{rel_path}");
    let output = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["show", &spec])
        .output()
        .map_err(|e| format!("failed to read staged blob {rel_path}: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "git show {spec} failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(String::from_utf8(output.stdout).ok())
}

fn load_pre_commit_fleet_index(args: &PreCommitArgs) -> Result<Option<FleetLeafIndex>, String> {
    if args.no_fleet_index {
        return Ok(None);
    }
    if let Some(index) = load_guard_fleet_index(args.fleet_index.as_deref())? {
        return Ok(Some(index));
    }
    if let Some(home) = std::env::var_os("HOME").filter(|h| !h.is_empty()) {
        let ambient = PathBuf::from(home).join(".cache/vein/onixresearch-fleet-index.json");
        if ambient.is_file()
            && let Ok(raw) = fs::read(&ambient)
            && let Ok(index) = FleetLeafIndex::from_json_bytes(&raw)
        {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

fn resolve_daemon_socket(explicit: Option<&Path>) -> Option<PathBuf> {
    if let Some(path) = explicit {
        return Some(path.to_path_buf());
    }
    std::env::var_os("VEIN_DAEMON_SOCKET")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .filter(|p| p.exists())
}

fn try_query_daemon_for_staged(
    sock_path: &Path,
    abs_file: &Path,
    repo_root: &Path,
    source: &str,
    args: &PreCommitArgs,
) -> Option<GuardReport> {
    let mut req = serde_json::Map::new();
    req.insert("op".to_owned(), serde_json::json!("guard"));
    req.insert(
        "path".to_owned(),
        serde_json::json!(abs_file.to_string_lossy().into_owned()),
    );
    req.insert("source".to_owned(), serde_json::json!(source));
    req.insert(
        "repo".to_owned(),
        serde_json::json!(repo_root.to_string_lossy().into_owned()),
    );
    if !args.pure_scope.is_empty() {
        req.insert("pure_scope".to_owned(), serde_json::json!(args.pure_scope));
    }
    if args.verify_lean {
        req.insert("verify_lean".to_owned(), serde_json::json!(true));
    }
    crate::daemon::query_daemon_guard(sock_path, &serde_json::Value::Object(req))
        .and_then(|val| GuardReport::from_json(&val))
        .ok()
}

/// Execute `vein pre-commit`.
pub fn run_pre_commit(args: &PreCommitArgs) -> Result<(), String> {
    let started = Instant::now();
    let repo_root = resolve_repo_root(args.repo.as_deref())?;

    if args.install {
        return install_hook(&repo_root, args);
    }

    let staged_paths = list_staged_files(&repo_root)?;
    let supported_paths: Vec<String> = staged_paths
        .into_iter()
        .filter(|rel| guard_supported_language(Path::new(rel)).is_some())
        .collect();

    if supported_paths.is_empty() {
        let elapsed_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
        if args.json {
            let payload = serde_json::json!({
                "schema": PRE_COMMIT_SCHEMA,
                "mode": "pre-commit",
                "repo": repo_root.display().to_string(),
                "status": "pass",
                "files_checked": 0,
                "elapsed_ms": elapsed_ms,
                "duplicate_count": 0,
                "weaker_drift_count": 0,
                "effect_leak_count": 0,
                "suppressed_count": 0,
                "blocking_count": 0,
                "files": [],
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&payload)
                    .map_err(|e| format!("JSON serialization failed: {e}"))?
            );
        } else {
            println!("vein pre-commit: PASS (0 staged supported files, {elapsed_ms}ms)");
        }
        return Ok(());
    }

    let daemon_socket = resolve_daemon_socket(args.daemon_socket.as_deref());
    let mut daemon_alive = daemon_socket.is_some();

    // Lazily load in-memory indices ONLY if needed (no daemon or daemon unreachable).
    let mut loaded_local = false;
    let mut decisions = None;
    let mut fleet_index: Option<FleetLeafIndex> = None;
    let mut valence_cache = None;
    let external_effects: Option<BTreeMap<String, (u32, Option<String>)>> = None;

    let mut file_reports: Vec<(String, GuardReport)> = Vec::with_capacity(supported_paths.len());
    for rel_path in &supported_paths {
        let Some(staged_source) = read_staged_blob(&repo_root, rel_path)? else {
            continue;
        };
        let abs_file = repo_root.join(rel_path);

        let remote_report = if daemon_alive
            && let Some(sock) = daemon_socket.as_deref()
        {
            match try_query_daemon_for_staged(sock, &abs_file, &repo_root, &staged_source, args) {
                Some(r) => Some(r),
                None => {
                    daemon_alive = false;
                    None
                }
            }
        } else {
            None
        };

        let report = match remote_report {
            Some(r) => r,
            None => {
                if !loaded_local {
                    decisions = load_guard_mneme_decisions(args.mneme_decisions.as_deref())?;
                    fleet_index = load_pre_commit_fleet_index(args)?;
                    valence_cache = load_optional_valence_cache(args.valence_cache.as_deref())?
                        .map(|(_, c)| c);
                    loaded_local = true;
                }
                let eval_input = GuardEvalInput {
                    file: &abs_file,
                    repo: Some(&repo_root),
                    source: Some(&staged_source),
                    pure_scope: &args.pure_scope,
                    verify_lean: args.verify_lean,
                    fleet_index: fleet_index.as_ref(),
                    external_effects: external_effects.as_ref(),
                    valence_cache: valence_cache.as_ref(),
                    drift_probes: None,
                    decisions: decisions.as_ref(),
                };
                evaluate_guard_in_memory(&eval_input)?
            }
        };

        file_reports.push((rel_path.clone(), report));
    }

    let mut total_duplicates = 0usize;
    let mut total_weaker_drift = 0usize;
    let mut total_effect_leaks = 0usize;
    let mut total_suppressed = 0usize;
    for (_, rep) in &file_reports {
        total_duplicates += rep.duplicate_count;
        total_weaker_drift += rep.weaker_drift_count;
        total_effect_leaks += rep.effect_leak_count;
        total_suppressed += rep.suppressed_count;
    }

    let blocking_drift = if args.no_fail_on_weaker_drift {
        0
    } else {
        total_weaker_drift
    };
    let blocking_effects = if args.no_fail_on_effect_leaks {
        0
    } else {
        total_effect_leaks
    };
    let blocking_dups = if args.fail_on_duplicates {
        total_duplicates
    } else {
        0
    };
    let blocking_count = blocking_drift + blocking_effects + blocking_dups;
    let elapsed_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);

    if args.json {
        let files_json: Vec<serde_json::Value> = file_reports
            .iter()
            .map(|(rel, rep)| {
                let mut v = rep.to_json();
                if let Some(obj) = v.as_object_mut() {
                    obj.insert("rel_path".to_owned(), serde_json::json!(rel));
                }
                v
            })
            .collect();
        let payload = serde_json::json!({
            "schema": PRE_COMMIT_SCHEMA,
            "mode": "pre-commit",
            "repo": repo_root.display().to_string(),
            "status": if blocking_count > 0 { "fail" } else { "pass" },
            "files_checked": file_reports.len(),
            "elapsed_ms": elapsed_ms,
            "duplicate_count": total_duplicates,
            "weaker_drift_count": total_weaker_drift,
            "effect_leak_count": total_effect_leaks,
            "suppressed_count": total_suppressed,
            "blocking_count": blocking_count,
            "files": files_json,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload)
                .map_err(|e| format!("JSON serialization failed: {e}"))?
        );
    } else {
        for (rel, rep) in &file_reports {
            for finding in &rep.findings {
                let is_blocking = (finding.kind == "weaker-drift" && !args.no_fail_on_weaker_drift)
                    || (finding.kind == "effect-leak" && !args.no_fail_on_effect_leaks)
                    || (finding.kind == "duplicate-primitive" && args.fail_on_duplicates);
                let level = if is_blocking { "BLOCK" } else { "WARN" };
                eprintln!(
                    "vein pre-commit [{level}] {rel}:{} [{}] `{}` — {}",
                    finding.line, finding.kind, finding.symbol, finding.message
                );
                if let Some(witness) = &finding.full_input_witness {
                    eprintln!("  witness: {witness}");
                }
                if let Some(import) = &finding.canonical_import {
                    eprintln!("  reuse:   {import}");
                }
                if finding.suggested_repair.is_some() {
                    eprintln!("  fix:     vein guard --fix {rel}");
                }
            }
        }
        if blocking_count == 0 {
            let advisory = if total_duplicates > 0 {
                format!(", {total_duplicates} advisory duplicate(s)")
            } else {
                String::new()
            };
            println!(
                "vein pre-commit: PASS ({} staged file(s){advisory}, {elapsed_ms}ms)",
                file_reports.len()
            );
        }
    }

    if blocking_count > 0 {
        return Err(format!(
            "blocked commit with {blocking_count} finding(s) across {} staged file(s) (weaker_drift={total_weaker_drift}, effect_leaks={total_effect_leaks}, duplicates={total_duplicates})",
            file_reports.len()
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn merge_hook_content_inserts_before_exec_and_is_idempotent() {
        let existing = "\
#!/bin/sh
set -eu

REPO_ROOT=\"$(git rev-parse --show-toplevel)\"
cd \"$REPO_ROOT\"

if [ -x \"$REPO_ROOT/target/debug/xtask\" ]; then
  exec \"$REPO_ROOT/target/debug/xtask\" pre-commit
fi

exec \"$REPO_ROOT/scripts/cargo-serial.sh\" xtask pre-commit
";
        let block = "\
# BEGIN VEIN-PRE-COMMIT-HOOK
if command -v vein >/dev/null 2>&1; then
  vein pre-commit || exit $?
fi
# END VEIN-PRE-COMMIT-HOOK";
        let first = merge_hook_content(Some(existing), block);
        let hook_pos = first.find(HOOK_BEGIN_MARKER).expect("marker inserted");
        let exec_if_pos = first
            .find("if [ -x \"$REPO_ROOT/target/debug/xtask\" ]")
            .expect("xtask block preserved");
        assert!(
            hook_pos < exec_if_pos,
            "vein pre-commit must run before exec branch:\n{first}"
        );
        let second = merge_hook_content(Some(&first), block);
        assert_eq!(first, second, "second merge must be byte-for-byte idempotent");
    }

    #[test]
    fn merge_hook_content_inserts_before_trailing_exit_zero() {
        let existing = "#!/bin/sh\nset -eu\necho ok\n\nexit 0\n";
        let block = "# BEGIN VEIN-PRE-COMMIT-HOOK\nvein pre-commit || exit $?\n# END VEIN-PRE-COMMIT-HOOK";
        let merged = merge_hook_content(Some(existing), block);
        let hook_pos = merged.find(HOOK_BEGIN_MARKER).expect("marker inserted");
        let exit_pos = merged.find("exit 0").expect("exit 0 preserved");
        assert!(
            hook_pos < exit_pos,
            "vein pre-commit must run before trailing exit 0:\n{merged}"
        );
        assert_eq!(merged, merge_hook_content(Some(&merged), block));
    }
}
