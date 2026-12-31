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
use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use clap::Parser;
use vein_core::fleet_index::FleetLeafIndex;
use vein_core::mneme::MnemeDecisionFilter;
use vein_core::mneme_guards::CompiledMnemeGuardPack;
use vein_core::valence_cache::ValenceProofCache;

use crate::guard::{
    GuardEvalInput, GuardFinding, GuardReport, apply_guard_fixes, evaluate_guard_in_memory,
    guard_supported_language, load_guard_fleet_index, load_guard_mneme_decisions,
    load_guard_mneme_guards_with_env, load_optional_valence_cache,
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

    /// Optional Mneme compiled guards JSON (`mneme-compiled-guards.v1`).
    /// Falls back to `$VEIN_MNEME_GUARDS` or `~/.cache/vein/mneme-compiled-guards.json` if present.
    #[arg(long, value_name = "PATH")]
    pub mneme_guards: Option<PathBuf>,

    /// Disable automatic ambient Mneme compiled guards discovery (`~/.cache/vein/mneme-compiled-guards.json`).
    #[arg(long)]
    pub no_mneme_guards: bool,

    /// Optional Valence proof-cache JSON (`valence.verification-cache.v1`).
    #[arg(long, value_name = "PATH")]
    pub valence_cache: Option<PathBuf>,

    /// Path prefix or glob treated as a pure/core scope for `[effect-leak]` checks (repeatable).
    #[arg(long, value_name = "GLOB_OR_PREFIX")]
    pub pure_scope: Vec<String>,

    /// Optional Unix socket path of a resident `vein daemon` (auto-discovers
    /// `$VEIN_DAEMON_SOCKET`, `$XDG_RUNTIME_DIR/vein-guardd.sock`, or
    /// `$HOME/.cache/vein/daemon.sock` when omitted; falls back to in-process evaluation).
    #[arg(long, value_name = "PATH")]
    pub daemon_socket: Option<PathBuf>,

    /// Safely auto-heal blocking `weaker-drift` findings that have verified `suggested_repair`
    /// spans when the file has no unstaged working-tree diff, re-stage, and re-evaluate.
    /// Also honored via `LATTICE_PRE_COMMIT_FIX=1` (or opted out via `LATTICE_PRE_COMMIT_FIX=0`).
    #[arg(long)]
    pub fix: bool,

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
    if args.fix {
        flags.push("--fix");
    }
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
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create hooks directory {}: {e}", parent.display()))?;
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

fn parse_raw_staged_diff_z(stdout: &[u8]) -> Result<Vec<String>, String> {
    let mut paths = Vec::new();
    let mut parts = stdout.split(|&b| b == 0);
    while let Some(meta_bytes) = parts.next() {
        if meta_bytes.is_empty() {
            continue;
        }
        let meta = std::str::from_utf8(meta_bytes).map_err(|_| {
            format!(
                "git diff --cached --raw header is not valid UTF-8: {:?}",
                String::from_utf8_lossy(meta_bytes)
            )
        })?;
        let mut fields = meta.split_ascii_whitespace();
        let _old_mode = fields.next();
        let new_mode = fields.next().unwrap_or_default();
        let _old_oid = fields.next();
        let _new_oid = fields.next();
        let status = fields.next().unwrap_or_default();

        let raw_path = parts.next().ok_or_else(|| {
            format!("git diff --cached --raw truncated before path for header `{meta}`")
        })?;
        // Defensively handle two-path status codes (R/C) even though --no-renames is passed.
        let target_raw = if status.starts_with('R') || status.starts_with('C') {
            parts.next().ok_or_else(|| {
                format!(
                    "git diff --cached --raw truncated before destination path for header `{meta}`"
                )
            })?
        } else {
            raw_path
        };

        // Filter out gitlink submodules (mode 160000), which are commits rather than file blobs.
        if new_mode == "160000" {
            continue;
        }
        if target_raw.is_empty() {
            continue;
        }
        let rel = std::str::from_utf8(target_raw).map_err(|_| {
            format!(
                "staged file path is not valid UTF-8: {:?}",
                String::from_utf8_lossy(target_raw)
            )
        })?;
        paths.push(rel.to_owned());
    }
    Ok(paths)
}

fn list_staged_files(repo_root: &Path) -> Result<Vec<String>, String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args([
            "diff",
            "--cached",
            "--raw",
            "--no-renames",
            "--diff-filter=ACMT",
            "-z",
        ])
        .output()
        .map_err(|e| format!("failed to list staged files: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "git diff --cached failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    parse_raw_staged_diff_z(&output.stdout)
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

fn load_pre_commit_mneme_guards_with_env(
    args: &PreCommitArgs,
    env_mneme_guards: Option<&OsStr>,
    home: Option<&OsStr>,
) -> Result<Option<CompiledMnemeGuardPack>, String> {
    load_guard_mneme_guards_with_env(
        args.mneme_guards.as_deref(),
        args.no_mneme_guards,
        env_mneme_guards,
        home,
    )
}

fn load_pre_commit_mneme_guards(
    args: &PreCommitArgs,
) -> Result<Option<CompiledMnemeGuardPack>, String> {
    let env_val = std::env::var_os("VEIN_MNEME_GUARDS");
    let home = std::env::var_os("HOME");
    load_pre_commit_mneme_guards_with_env(args, env_val.as_deref(), home.as_deref())
}

fn has_unstaged_diff(repo_root: &Path, rel_path: &str) -> Result<bool, String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["diff", "--quiet", "--", rel_path])
        .output()
        .map_err(|e| format!("failed to run git diff --quiet for {rel_path}: {e}"))?;
    match output.status.code() {
        Some(0) => Ok(false),
        Some(1) => Ok(true),
        _ => Err(format!(
            "git diff --quiet -- {rel_path} failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        )),
    }
}

fn stage_file(repo_root: &Path, rel_path: &str) -> Result<(), String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["add", "--", rel_path])
        .output()
        .map_err(|e| format!("failed to stage repaired file {rel_path}: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "git add -- {rel_path} failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(())
}

fn active_cache_override_flags(args: &PreCommitArgs) -> Vec<&'static str> {
    let mut flags = Vec::new();
    if args.no_fleet_index {
        flags.push("--no-fleet-index");
    }
    if args.fleet_index.is_some() {
        flags.push("--fleet-index");
    }
    if args.mneme_decisions.is_some() {
        flags.push("--mneme-decisions");
    }
    if args.no_mneme_guards {
        flags.push("--no-mneme-guards");
    }
    if args.mneme_guards.is_some() {
        flags.push("--mneme-guards");
    }
    if args.valence_cache.is_some() {
        flags.push("--valence-cache");
    }
    flags
}

fn validate_daemon_flag_compatibility_with_env(
    args: &PreCommitArgs,
    env_mneme_guards: Option<&OsStr>,
) -> Result<(), String> {
    let mut overrides = active_cache_override_flags(args);
    if env_mneme_guards.is_some_and(|v| !v.is_empty()) {
        overrides.push("VEIN_MNEME_GUARDS");
    }
    if args.daemon_socket.is_some() && !overrides.is_empty() {
        return Err(format!(
            "vein pre-commit: --daemon-socket cannot be combined with {} (the resident daemon uses its own pre-loaded caches; omit --daemon-socket to evaluate locally with explicit overrides)",
            overrides.join(", ")
        ));
    }
    Ok(())
}

fn validate_daemon_flag_compatibility(args: &PreCommitArgs) -> Result<(), String> {
    let env_mneme_guards = std::env::var_os("VEIN_MNEME_GUARDS");
    validate_daemon_flag_compatibility_with_env(args, env_mneme_guards.as_deref())
}

fn resolve_fix_enabled_with_env(cli_fix: bool, env_val: Option<&OsStr>) -> bool {
    if let Some(raw) = env_val.and_then(OsStr::to_str) {
        let trimmed = raw.trim();
        if trimmed == "0"
            || trimmed.eq_ignore_ascii_case("false")
            || trimmed.eq_ignore_ascii_case("no")
        {
            return false;
        }
        if trimmed == "1"
            || trimmed.eq_ignore_ascii_case("true")
            || trimmed.eq_ignore_ascii_case("yes")
        {
            return true;
        }
    }
    cli_fix
}

fn resolve_fix_enabled(cli_fix: bool) -> bool {
    let env_val = std::env::var_os("LATTICE_PRE_COMMIT_FIX");
    resolve_fix_enabled_with_env(cli_fix, env_val.as_deref())
}

fn is_unix_socket(path: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::FileTypeExt;
        fs::metadata(path)
            .map(|m| m.file_type().is_socket())
            .unwrap_or(false)
    }
    #[cfg(not(unix))]
    {
        path.exists()
    }
}

fn resolve_daemon_socket_candidates_with_env(
    explicit: Option<&Path>,
    env_socket: Option<&OsStr>,
    xdg_runtime_dir: Option<&OsStr>,
    home: Option<&OsStr>,
) -> Vec<PathBuf> {
    if let Some(path) = explicit {
        return if is_unix_socket(path) {
            vec![path.to_path_buf()]
        } else {
            Vec::new()
        };
    }
    let mut candidates = Vec::new();
    let mut push_if_socket = |p: PathBuf| {
        if is_unix_socket(&p) && !candidates.contains(&p) {
            candidates.push(p);
        }
    };
    if let Some(p) = env_socket.filter(|s| !s.is_empty()).map(PathBuf::from) {
        push_if_socket(p);
    }
    if let Some(p) = xdg_runtime_dir
        .filter(|s| !s.is_empty())
        .map(|dir| PathBuf::from(dir).join("vein-guardd.sock"))
    {
        push_if_socket(p);
    }
    if let Some(p) = home
        .filter(|s| !s.is_empty())
        .map(|dir| PathBuf::from(dir).join(".cache/vein/daemon.sock"))
    {
        push_if_socket(p);
    }
    candidates
}

fn resolve_daemon_socket_candidates(explicit: Option<&Path>) -> Vec<PathBuf> {
    let env_socket = std::env::var_os("VEIN_DAEMON_SOCKET");
    let xdg_runtime_dir = std::env::var_os("XDG_RUNTIME_DIR");
    let home = std::env::var_os("HOME");
    resolve_daemon_socket_candidates_with_env(
        explicit,
        env_socket.as_deref(),
        xdg_runtime_dir.as_deref(),
        home.as_deref(),
    )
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

struct PreCommitEvaluator<'a> {
    repo_root: &'a Path,
    args: &'a PreCommitArgs,
    daemon_candidates: Vec<PathBuf>,
    next_daemon_idx: usize,
    // Lazily loaded in-memory indices ONLY if needed (no daemon or daemon unreachable).
    loaded_local: bool,
    decisions: Option<MnemeDecisionFilter>,
    mneme_guards: Option<CompiledMnemeGuardPack>,
    fleet_index: Option<FleetLeafIndex>,
    valence_cache: Option<ValenceProofCache>,
    external_effects: Option<BTreeMap<String, (u32, Option<String>)>>,
}

impl<'a> PreCommitEvaluator<'a> {
    fn new(repo_root: &'a Path, args: &'a PreCommitArgs) -> Self {
        let has_env_mneme_guards =
            std::env::var_os("VEIN_MNEME_GUARDS").is_some_and(|v| !v.is_empty());
        let disable_ambient_daemon = args.daemon_socket.is_none()
            && (!active_cache_override_flags(args).is_empty() || has_env_mneme_guards);
        let daemon_candidates = if disable_ambient_daemon {
            Vec::new()
        } else {
            resolve_daemon_socket_candidates(args.daemon_socket.as_deref())
        };
        Self {
            repo_root,
            args,
            daemon_candidates,
            next_daemon_idx: 0,
            loaded_local: false,
            decisions: None,
            mneme_guards: None,
            fleet_index: None,
            valence_cache: None,
            external_effects: None,
        }
    }

    fn eval_staged(
        &mut self,
        abs_file: &Path,
        staged_source: &str,
    ) -> Result<(GuardReport, bool), String> {
        while self.next_daemon_idx < self.daemon_candidates.len() {
            let sock = &self.daemon_candidates[self.next_daemon_idx];
            match try_query_daemon_for_staged(
                sock,
                abs_file,
                self.repo_root,
                staged_source,
                self.args,
            ) {
                Some(report) => return Ok((report, true)),
                None => {
                    self.next_daemon_idx += 1;
                }
            }
        }

        if !self.loaded_local {
            self.decisions = load_guard_mneme_decisions(self.args.mneme_decisions.as_deref())?;
            self.mneme_guards = load_pre_commit_mneme_guards(self.args)?;
            self.fleet_index = load_pre_commit_fleet_index(self.args)?;
            self.valence_cache =
                load_optional_valence_cache(self.args.valence_cache.as_deref())?.map(|(_, c)| c);
            self.loaded_local = true;
        }
        let eval_input = GuardEvalInput {
            file: abs_file,
            repo: Some(self.repo_root),
            source: Some(staged_source),
            pure_scope: &self.args.pure_scope,
            verify_lean: self.args.verify_lean,
            fleet_index: self.fleet_index.as_ref(),
            external_effects: self.external_effects.as_ref(),
            valence_cache: self.valence_cache.as_ref(),
            drift_probes: None,
            decisions: self.decisions.as_ref(),
            mneme_guards: self.mneme_guards.as_ref(),
            include_builtin_guards: !self.args.no_mneme_guards,
        };
        Ok((evaluate_guard_in_memory(&eval_input)?, false))
    }
}

fn finding_is_blocking(finding: &GuardFinding, args: &PreCommitArgs) -> bool {
    match finding.kind.as_str() {
        "weaker-drift" => !args.no_fail_on_weaker_drift,
        "effect-leak" => !args.no_fail_on_effect_leaks,
        "duplicate-primitive" => args.fail_on_duplicates,
        "mneme-guard" => finding.mneme_severity.as_deref() != Some("warning"),
        _ => false,
    }
}

fn finding_auto_fix_command(finding: &GuardFinding) -> Option<&'static str> {
    if finding.kind == "weaker-drift" && finding.suggested_repair.is_some() {
        Some("vein pre-commit --fix")
    } else {
        None
    }
}

fn finding_remediation_action(finding: &GuardFinding) -> String {
    if finding.kind == "weaker-drift"
        && let Some(repair) = &finding.suggested_repair
    {
        return repair.description.clone();
    }
    match finding.kind.as_str() {
        "effect-leak" => finding.onix_replacement_hint.clone().unwrap_or_else(|| {
            "extract impure I/O or ambient effect out of pure-core scope".to_owned()
        }),
        "duplicate-primitive" => finding
            .canonical_import
            .as_ref()
            .map(|imp| format!("reuse canonical fleet primitive: `{imp}`"))
            .unwrap_or_else(|| "delegate to canonical fleet primitive".to_owned()),
        "mneme-guard" => finding
            .mneme_replacement_hint
            .clone()
            .unwrap_or_else(|| finding.message.clone()),
        _ => finding.message.clone(),
    }
}

fn build_remediation_hints(
    file_reports: &[(String, GuardReport)],
    args: &PreCommitArgs,
) -> Vec<serde_json::Value> {
    let mut hints = Vec::new();
    for (rel, rep) in file_reports {
        for finding in &rep.findings {
            let fix_command = finding_auto_fix_command(finding);
            let auto_fixable = fix_command.is_some();
            let mut item = serde_json::Map::new();
            item.insert("rel_path".to_owned(), serde_json::json!(rel));
            item.insert("line".to_owned(), serde_json::json!(finding.line));
            item.insert("kind".to_owned(), serde_json::json!(finding.kind));
            item.insert("symbol".to_owned(), serde_json::json!(finding.symbol));
            item.insert(
                "blocking".to_owned(),
                serde_json::json!(finding_is_blocking(finding, args)),
            );
            item.insert("auto_fixable".to_owned(), serde_json::json!(auto_fixable));
            if let Some(cmd) = fix_command {
                item.insert("fix_command".to_owned(), serde_json::json!(cmd));
            }
            item.insert(
                "action".to_owned(),
                serde_json::json!(finding_remediation_action(finding)),
            );
            if let Some(witness) = &finding.full_input_witness {
                item.insert("witness".to_owned(), serde_json::json!(witness));
            }
            hints.push(serde_json::Value::Object(item));
        }
    }
    hints
}

fn enrich_file_report_json(rel: &str, rep: &GuardReport) -> serde_json::Value {
    let mut v = rep.to_json();
    if let Some(obj) = v.as_object_mut() {
        obj.insert("rel_path".to_owned(), serde_json::json!(rel));
        if let Some(arr) = obj
            .get_mut("findings")
            .and_then(serde_json::Value::as_array_mut)
        {
            for (finding_val, finding) in arr.iter_mut().zip(&rep.findings) {
                if let Some(fobj) = finding_val.as_object_mut() {
                    let fix_command = finding_auto_fix_command(finding);
                    fobj.insert(
                        "auto_fixable".to_owned(),
                        serde_json::json!(fix_command.is_some()),
                    );
                    if let Some(cmd) = fix_command {
                        fobj.insert("fix_command".to_owned(), serde_json::json!(cmd));
                    }
                }
            }
        }
    }
    v
}

/// Execute `vein pre-commit`.
pub fn run_pre_commit(args: &PreCommitArgs) -> Result<(), String> {
    let started = Instant::now();
    let repo_root = resolve_repo_root(args.repo.as_deref())?;

    if args.install {
        return install_hook(&repo_root, args);
    }

    validate_daemon_flag_compatibility(args)?;
    let fix_enabled = resolve_fix_enabled(args.fix);

    let staged_paths = list_staged_files(&repo_root)?;
    let supported_paths: Vec<String> = staged_paths
        .into_iter()
        .filter(|rel| {
            guard_supported_language(Path::new(rel)).is_some()
                || vein_core::pqc_guard::is_cargo_manifest_path(rel)
        })
        .collect();

    if supported_paths.is_empty() {
        let elapsed_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
        if args.json {
            let payload = serde_json::json!({
                "schema": PRE_COMMIT_SCHEMA,
                "mode": "pre-commit",
                "repo": repo_root.display().to_string(),
                "status": "pass",
                "used_daemon": false,
                "daemon_files_checked": 0,
                "files_checked": 0,
                "elapsed_ms": elapsed_ms,
                "duplicate_count": 0,
                "weaker_drift_count": 0,
                "effect_leak_count": 0,
                "mneme_guard_count": 0,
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

    let mut evaluator = PreCommitEvaluator::new(&repo_root, args);
    let mut file_reports: Vec<(String, GuardReport)> = Vec::with_capacity(supported_paths.len());
    let mut daemon_files_checked = 0usize;
    let mut total_applied_fixes = 0usize;
    let mut fixed_files: Vec<String> = Vec::new();
    let mut fix_refusals: Vec<(String, String)> = Vec::new();

    for rel_path in &supported_paths {
        let Some(staged_source) = read_staged_blob(&repo_root, rel_path)? else {
            continue;
        };
        let abs_file = repo_root.join(rel_path);
        let (mut report, mut file_used_daemon) =
            evaluator.eval_staged(&abs_file, &staged_source)?;

        if fix_enabled && !args.no_fail_on_weaker_drift {
            let repairable_drifts: Vec<GuardFinding> = report
                .findings
                .iter()
                .filter(|f| f.kind == "weaker-drift" && f.suggested_repair.is_some())
                .cloned()
                .collect();
            if !repairable_drifts.is_empty() {
                if has_unstaged_diff(&repo_root, rel_path)? {
                    let msg = format!(
                        "refusing to auto-fix `{rel_path}`: working tree has unstaged edits (stage or stash working-tree changes first)"
                    );
                    eprintln!("vein pre-commit [FIX-REFUSED] {msg}");
                    fix_refusals.push((rel_path.clone(), msg));
                } else if let Some(lang) = guard_supported_language(&abs_file) {
                    let meta = fs::symlink_metadata(&abs_file).ok();
                    let disk_matches_staged =
                        meta.as_ref().is_some_and(|m| m.file_type().is_file())
                            && fs::read_to_string(&abs_file).ok().as_deref()
                                == Some(staged_source.as_str());
                    if !disk_matches_staged {
                        let msg = format!(
                            "refusing to auto-fix `{rel_path}`: working-tree file is not a regular file matching staged contents"
                        );
                        eprintln!("vein pre-commit [FIX-REFUSED] {msg}");
                        fix_refusals.push((rel_path.clone(), msg));
                    } else if !vein_core::is_generated_source(&staged_source) {
                        match apply_guard_fixes(&abs_file, lang, &staged_source, &repairable_drifts)
                        {
                            Ok(applied) if !applied.is_empty() => {
                                stage_file(&repo_root, rel_path)?;
                                let repaired_source = read_staged_blob(&repo_root, rel_path)?
                                    .ok_or_else(|| {
                                        format!(
                                            "repaired staged blob `{rel_path}` is not valid UTF-8"
                                        )
                                    })?;
                                let (mut reeval, reeval_used_daemon) =
                                    evaluator.eval_staged(&abs_file, &repaired_source)?;
                                file_used_daemon = file_used_daemon && reeval_used_daemon;
                                total_applied_fixes += applied.len();
                                fixed_files.push(rel_path.clone());
                                reeval.applied_fixes = Some(applied.len());
                                reeval.applied_fix_details = Some(applied);
                                report = reeval;
                            }
                            Ok(_) => {}
                            Err(err) => {
                                let msg = format!("failed to auto-fix `{rel_path}`: {err}");
                                eprintln!("vein pre-commit [FIX-REFUSED] {msg}");
                                fix_refusals.push((rel_path.clone(), msg));
                            }
                        }
                    }
                }
            }
        }

        if file_used_daemon {
            daemon_files_checked += 1;
        }
        file_reports.push((rel_path.clone(), report));
    }

    let used_daemon = !file_reports.is_empty() && daemon_files_checked == file_reports.len();

    let mut total_duplicates = 0usize;
    let mut total_weaker_drift = 0usize;
    let mut total_effect_leaks = 0usize;
    let mut total_mneme_guards = 0usize;
    let mut blocking_mneme_guards = 0usize;
    let mut total_suppressed = 0usize;
    for (_, rep) in &file_reports {
        total_duplicates += rep.duplicate_count;
        total_weaker_drift += rep.weaker_drift_count;
        total_effect_leaks += rep.effect_leak_count;
        total_mneme_guards += rep.mneme_guard_count;
        blocking_mneme_guards += rep
            .findings
            .iter()
            .filter(|f| f.kind == "mneme-guard" && f.mneme_severity.as_deref() != Some("warning"))
            .count();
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
    let blocking_count = blocking_drift + blocking_effects + blocking_dups + blocking_mneme_guards;
    let elapsed_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);

    if args.json {
        let files_json: Vec<serde_json::Value> = file_reports
            .iter()
            .map(|(rel, rep)| enrich_file_report_json(rel, rep))
            .collect();
        let remediation = build_remediation_hints(&file_reports, args);
        let mut payload = serde_json::json!({
            "schema": PRE_COMMIT_SCHEMA,
            "mode": "pre-commit",
            "repo": repo_root.display().to_string(),
            "status": if blocking_count > 0 { "fail" } else { "pass" },
            "used_daemon": used_daemon,
            "daemon_files_checked": daemon_files_checked,
            "files_checked": file_reports.len(),
            "elapsed_ms": elapsed_ms,
            "duplicate_count": total_duplicates,
            "weaker_drift_count": total_weaker_drift,
            "effect_leak_count": total_effect_leaks,
            "mneme_guard_count": total_mneme_guards,
            "suppressed_count": total_suppressed,
            "blocking_count": blocking_count,
            "files": files_json,
        });
        if !remediation.is_empty()
            && let Some(obj) = payload.as_object_mut()
        {
            obj.insert(
                "remediation".to_owned(),
                serde_json::Value::Array(remediation),
            );
        }
        if fix_enabled && let Some(obj) = payload.as_object_mut() {
            obj.insert(
                "applied_fixes".to_owned(),
                serde_json::json!(total_applied_fixes),
            );
            obj.insert("fixed_files".to_owned(), serde_json::json!(fixed_files));
            let refusals_json: Vec<serde_json::Value> = fix_refusals
                .iter()
                .map(|(path, reason)| {
                    serde_json::json!({
                        "rel_path": path,
                        "reason": reason,
                    })
                })
                .collect();
            obj.insert(
                "fix_refusals".to_owned(),
                serde_json::Value::Array(refusals_json),
            );
        }
        println!(
            "{}",
            serde_json::to_string_pretty(&payload)
                .map_err(|e| format!("JSON serialization failed: {e}"))?
        );
    } else {
        for (rel, rep) in &file_reports {
            for finding in &rep.findings {
                let is_blocking = finding_is_blocking(finding, args);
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
                if let Some(hint) = &finding.mneme_replacement_hint {
                    eprintln!("  hint:    {hint}");
                }
                if let Some(cmd) = finding_auto_fix_command(finding) {
                    eprintln!("  fix:     {cmd}");
                } else if finding.suggested_repair.is_some() {
                    eprintln!("  fix:     vein guard --fix {rel}");
                }
            }
        }
        if blocking_count == 0 {
            let mut advisory_parts = Vec::new();
            if total_duplicates > 0 {
                advisory_parts.push(format!("{total_duplicates} advisory duplicate(s)"));
            }
            if total_mneme_guards > 0 {
                advisory_parts.push(format!("{total_mneme_guards} advisory mneme guard(s)"));
            }
            let advisory = if advisory_parts.is_empty() {
                String::new()
            } else {
                format!(", {}", advisory_parts.join(", "))
            };
            let fixed_note = if total_applied_fixes > 0 {
                format!(", auto-fixed {total_applied_fixes} span(s)")
            } else {
                String::new()
            };
            let daemon_tag = if used_daemon {
                " (daemon)".to_owned()
            } else if daemon_files_checked > 0 {
                format!(
                    " (daemon partial: {daemon_files_checked}/{})",
                    file_reports.len()
                )
            } else {
                String::new()
            };
            println!(
                "vein pre-commit: PASS ({} staged file(s){advisory}{fixed_note}, {elapsed_ms}ms){daemon_tag}",
                file_reports.len()
            );
        }
    }

    if blocking_count > 0 {
        return Err(format!(
            "blocked commit with {blocking_count} finding(s) across {} staged file(s) (weaker_drift={total_weaker_drift}, effect_leaks={total_effect_leaks}, mneme_guards={total_mneme_guards}, duplicates={total_duplicates})",
            file_reports.len()
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    static UNIT_TEST_COUNTER: AtomicU64 = AtomicU64::new(0);

    struct UnitTempDir(PathBuf);

    impl UnitTempDir {
        fn new(label: &str) -> Self {
            let id = UNIT_TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "vein-pre-commit-unit-{label}-{}-{id}",
                std::process::id()
            ));
            let _ = fs::remove_dir_all(&path);
            fs::create_dir_all(&path).expect("create unit temp dir");
            Self(path)
        }
    }

    impl Drop for UnitTempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[cfg(unix)]
    #[test]
    fn resolve_daemon_socket_candidates_honors_precedence_and_filters_non_sockets() {
        use std::os::unix::net::UnixListener;

        let dir = UnitTempDir::new("sock-precedence");
        let explicit = dir.0.join("explicit.sock");
        let env_sock = dir.0.join("env.sock");
        let xdg_dir = dir.0.join("xdg");
        let xdg_sock = xdg_dir.join("vein-guardd.sock");
        let home_dir = dir.0.join("home");
        let home_sock = home_dir.join(".cache/vein/daemon.sock");

        fs::create_dir_all(&xdg_dir).expect("mkdir xdg");
        fs::create_dir_all(home_sock.parent().unwrap()).expect("mkdir home cache");

        // Regular files at socket locations must be ignored by `is_unix_socket`.
        fs::write(&env_sock, b"not-a-socket").expect("write regular file at env_sock");
        fs::write(&xdg_sock, b"not-a-socket").expect("write regular file at xdg_sock");
        fs::write(&home_sock, b"not-a-socket").expect("write regular file at home_sock");
        assert!(
            resolve_daemon_socket_candidates_with_env(
                None,
                Some(env_sock.as_os_str()),
                Some(xdg_dir.as_os_str()),
                Some(home_dir.as_os_str()),
            )
            .is_empty(),
            "regular files must not be treated as Unix sockets"
        );
        fs::remove_file(&env_sock).expect("rm env_sock");
        fs::remove_file(&xdg_sock).expect("rm xdg_sock");
        fs::remove_file(&home_sock).expect("rm home_sock");

        // Bind real Unix sockets in reverse precedence order and verify ordered candidate list.
        let _home_listener = UnixListener::bind(&home_sock).expect("bind home sock");
        assert_eq!(
            resolve_daemon_socket_candidates_with_env(
                None,
                Some(env_sock.as_os_str()),
                Some(xdg_dir.as_os_str()),
                Some(home_dir.as_os_str()),
            ),
            vec![home_sock.clone()]
        );

        let _xdg_listener = UnixListener::bind(&xdg_sock).expect("bind xdg sock");
        assert_eq!(
            resolve_daemon_socket_candidates_with_env(
                None,
                Some(env_sock.as_os_str()),
                Some(xdg_dir.as_os_str()),
                Some(home_dir.as_os_str()),
            ),
            vec![xdg_sock.clone(), home_sock.clone()]
        );

        let _env_listener = UnixListener::bind(&env_sock).expect("bind env sock");
        assert_eq!(
            resolve_daemon_socket_candidates_with_env(
                None,
                Some(env_sock.as_os_str()),
                Some(xdg_dir.as_os_str()),
                Some(home_dir.as_os_str()),
            ),
            vec![env_sock.clone(), xdg_sock.clone(), home_sock.clone()]
        );

        // Explicit missing socket yields empty list (does not fall through to ambient env sockets).
        assert!(
            resolve_daemon_socket_candidates_with_env(
                Some(&explicit),
                Some(env_sock.as_os_str()),
                Some(xdg_dir.as_os_str()),
                Some(home_dir.as_os_str()),
            )
            .is_empty()
        );

        // Explicit live socket yields ONLY the explicit socket.
        let _explicit_listener = UnixListener::bind(&explicit).expect("bind explicit sock");
        assert_eq!(
            resolve_daemon_socket_candidates_with_env(
                Some(&explicit),
                Some(env_sock.as_os_str()),
                Some(xdg_dir.as_os_str()),
                Some(home_dir.as_os_str()),
            ),
            vec![explicit]
        );

        // Missing everywhere -> empty.
        let empty_dir = dir.0.join("empty");
        fs::create_dir_all(&empty_dir).expect("mkdir empty");
        assert!(
            resolve_daemon_socket_candidates_with_env(
                None,
                Some(OsStr::new("")),
                Some(empty_dir.as_os_str()),
                Some(empty_dir.as_os_str()),
            )
            .is_empty()
        );
    }

    #[test]
    fn parse_raw_staged_diff_z_handles_acmt_skips_gitlinks_and_rejects_non_utf8() {
        let raw = b":000000 100644 0000000 1111111 A\0src/added.rs\0\
:100644 100755 1111111 2222222 M\0src/mod.rs\0\
:120000 100644 2222222 3333333 T\0src/typechanged.rs\0\
:000000 160000 0000000 4444444 A\0vendor/submod.rs\0";
        let paths = parse_raw_staged_diff_z(raw).expect("valid staged diff");
        assert_eq!(
            paths,
            vec![
                "src/added.rs".to_owned(),
                "src/mod.rs".to_owned(),
                "src/typechanged.rs".to_owned(),
            ]
        );

        let non_utf8 = b":000000 100644 0000000 1111111 A\0src/bad_\xff.rs\0";
        let err = parse_raw_staged_diff_z(non_utf8).expect_err("non-UTF-8 staged path must error");
        assert!(
            err.contains("not valid UTF-8"),
            "unexpected error message: {err}"
        );
    }

    #[test]
    fn daemon_flag_compatibility_rejects_explicit_socket_with_cache_overrides() {
        let base = PreCommitArgs::parse_from(["vein pre-commit"]);
        assert!(validate_daemon_flag_compatibility_with_env(&base, None).is_ok());
        assert!(
            validate_daemon_flag_compatibility_with_env(&base, Some(OsStr::new("/tmp/g.json")))
                .is_ok()
        );
        assert!(active_cache_override_flags(&base).is_empty());

        let ambient_override = PreCommitArgs::parse_from(["vein pre-commit", "--no-fleet-index"]);
        assert!(validate_daemon_flag_compatibility_with_env(&ambient_override, None).is_ok());
        assert_eq!(
            active_cache_override_flags(&ambient_override),
            vec!["--no-fleet-index"]
        );

        let socket_only =
            PreCommitArgs::parse_from(["vein pre-commit", "--daemon-socket", "/tmp/v.sock"]);
        assert!(validate_daemon_flag_compatibility_with_env(&socket_only, None).is_ok());
        assert!(
            validate_daemon_flag_compatibility_with_env(&socket_only, Some(OsStr::new(""))).is_ok()
        );
        let env_conflict = validate_daemon_flag_compatibility_with_env(
            &socket_only,
            Some(OsStr::new("/tmp/env-guards.json")),
        )
        .expect_err("explicit --daemon-socket with non-empty VEIN_MNEME_GUARDS must fail closed");
        assert!(
            env_conflict.contains("--daemon-socket") && env_conflict.contains("VEIN_MNEME_GUARDS"),
            "expected clear diagnostic naming --daemon-socket and VEIN_MNEME_GUARDS, got: {env_conflict}"
        );

        for flag_args in [
            vec![
                "vein pre-commit",
                "--daemon-socket",
                "/tmp/v.sock",
                "--no-fleet-index",
            ],
            vec![
                "vein pre-commit",
                "--daemon-socket",
                "/tmp/v.sock",
                "--fleet-index",
                "/tmp/f.json",
            ],
            vec![
                "vein pre-commit",
                "--daemon-socket",
                "/tmp/v.sock",
                "--mneme-decisions",
                "/tmp/m.json",
            ],
            vec![
                "vein pre-commit",
                "--daemon-socket",
                "/tmp/v.sock",
                "--mneme-guards",
                "/tmp/g.json",
            ],
            vec![
                "vein pre-commit",
                "--daemon-socket",
                "/tmp/v.sock",
                "--no-mneme-guards",
            ],
            vec![
                "vein pre-commit",
                "--daemon-socket",
                "/tmp/v.sock",
                "--valence-cache",
                "/tmp/vc.json",
            ],
        ] {
            let parsed = PreCommitArgs::parse_from(flag_args);
            let err = validate_daemon_flag_compatibility_with_env(&parsed, None)
                .expect_err("explicit --daemon-socket with cache override must fail closed");
            assert!(
                err.contains("--daemon-socket"),
                "expected clear diagnostic naming --daemon-socket, got: {err}"
            );
        }
    }

    #[test]
    fn load_pre_commit_mneme_guards_honors_precedence_and_no_flag() {
        let dir = UnitTempDir::new("mneme-guards");
        let home = dir.0.join("home");
        let ambient = home.join(".cache/vein/mneme-compiled-guards.json");
        fs::create_dir_all(ambient.parent().unwrap()).expect("mkdir ambient");
        let env_file = dir.0.join("env-guards.json");
        let explicit_file = dir.0.join("explicit-guards.json");

        let mk_pack = |rule_id: &str| {
            serde_json::json!({
                "schema": "mneme-compiled-guards.v1",
                "compiled_blake3": "0000",
                "source_playbook_entries": 1,
                "rules": [{
                    "rule_id": rule_id,
                    "rule_blake3": "1111",
                    "kind": "forbidden_call_pattern",
                    "match_pattern": "bad_call()",
                    "severity": "error",
                    "rationale": "test rule"
                }]
            })
            .to_string()
        };
        fs::write(&ambient, mk_pack("ambient.rule")).expect("write ambient");
        fs::write(&env_file, mk_pack("env.rule")).expect("write env");
        fs::write(&explicit_file, mk_pack("explicit.rule")).expect("write explicit");

        // 1. Ambient discovery when no explicit flag or env var.
        let base = PreCommitArgs::parse_from(["vein pre-commit"]);
        let loaded = load_pre_commit_mneme_guards_with_env(&base, None, Some(home.as_os_str()))
            .expect("load ambient")
            .expect("ambient pack");
        assert_eq!(loaded.rules[0].rule_id, "ambient.rule");

        // 2. VEIN_MNEME_GUARDS overrides ambient.
        let loaded_env = load_pre_commit_mneme_guards_with_env(
            &base,
            Some(env_file.as_os_str()),
            Some(home.as_os_str()),
        )
        .expect("load env")
        .expect("env pack");
        assert_eq!(loaded_env.rules[0].rule_id, "env.rule");

        // 3. Explicit --mneme-guards overrides both env and ambient.
        let explicit = PreCommitArgs::parse_from([
            "vein pre-commit",
            "--mneme-guards",
            explicit_file.to_str().unwrap(),
        ]);
        let loaded_explicit = load_pre_commit_mneme_guards_with_env(
            &explicit,
            Some(env_file.as_os_str()),
            Some(home.as_os_str()),
        )
        .expect("load explicit")
        .expect("explicit pack");
        assert_eq!(loaded_explicit.rules[0].rule_id, "explicit.rule");

        // 4. --no-mneme-guards disables all discovery.
        let disabled = PreCommitArgs::parse_from(["vein pre-commit", "--no-mneme-guards"]);
        assert!(
            load_pre_commit_mneme_guards_with_env(
                &disabled,
                Some(env_file.as_os_str()),
                Some(home.as_os_str()),
            )
            .expect("disabled ok")
            .is_none()
        );

        // 5. Missing explicit --mneme-guards fails closed.
        let missing = PreCommitArgs::parse_from([
            "vein pre-commit",
            "--mneme-guards",
            dir.0.join("missing.json").to_str().unwrap(),
        ]);
        assert!(
            load_pre_commit_mneme_guards_with_env(&missing, None, Some(home.as_os_str())).is_err()
        );

        // 6. Missing VEIN_MNEME_GUARDS fails closed instead of falling through to ambient pack.
        let missing_env_path = dir.0.join("missing-env.json");
        let env_err = load_pre_commit_mneme_guards_with_env(
            &base,
            Some(missing_env_path.as_os_str()),
            Some(home.as_os_str()),
        )
        .expect_err(
            "nonexistent VEIN_MNEME_GUARDS must fail closed rather than falling through to ambient",
        );
        assert!(
            env_err.contains("VEIN_MNEME_GUARDS"),
            "expected VEIN_MNEME_GUARDS in error message, got: {env_err}"
        );
    }

    #[test]
    fn build_remediation_hints_distinguishes_auto_fixable_from_manual() {
        use crate::guard::GuardRepairSpan;

        let args = PreCommitArgs::parse_from(["vein pre-commit"]);
        let fixable_finding = GuardFinding {
            kind: "weaker-drift".to_owned(),
            symbol: "is_blake3_hex".to_owned(),
            line: 2,
            end_line: None,
            message: "strictly weaker".to_owned(),
            canonical_import: None,
            crate_name: None,
            package_name: None,
            canonical_symbol: None,
            canonical_path: None,
            kamacite_function_address: None,
            mir_hash: None,
            jaccard: None,
            counterexample: None,
            full_input_witness: Some("AAAA".to_owned()),
            repair_kind: Some("tighten-hex".to_owned()),
            suggested_repair: Some(GuardRepairSpan {
                start_byte: 0,
                end_byte: 10,
                replacement: "strict".to_owned(),
                description: "tighten hex check to lowercase".to_owned(),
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
        };
        let manual_finding = GuardFinding {
            kind: "mneme-guard".to_owned(),
            symbol: "ban.raw_sh".to_owned(),
            line: 9,
            end_line: None,
            message: "no raw sh".to_owned(),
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
            mneme_rule_id: Some("ban.raw_sh".to_owned()),
            mneme_rule_kind: Some("forbidden_call_pattern".to_owned()),
            mneme_severity: Some("error".to_owned()),
            mneme_replacement_hint: Some("Use SafeExecutable".to_owned()),
        };

        let report = GuardReport {
            schema_version: 1,
            mode: "guard",
            file: "src/lib.rs".to_owned(),
            elapsed_ms: 1,
            duplicate_count: 0,
            weaker_drift_count: 1,
            effect_leak_count: 0,
            mneme_guard_count: 1,
            suppressed_count: 0,
            findings: vec![fixable_finding, manual_finding],
            applied_fixes: None,
            applied_fix_details: None,
        };
        let hints = build_remediation_hints(&[("src/lib.rs".to_owned(), report.clone())], &args);
        assert_eq!(hints.len(), 2);
        assert_eq!(hints[0]["auto_fixable"], true);
        assert_eq!(hints[0]["fix_command"], "vein pre-commit --fix");
        assert_eq!(hints[0]["blocking"], true);
        assert_eq!(hints[0]["witness"], "AAAA");
        assert_eq!(hints[1]["auto_fixable"], false);
        assert!(hints[1].get("fix_command").is_none());
        assert_eq!(hints[1]["action"], "Use SafeExecutable");

        let enriched = enrich_file_report_json("src/lib.rs", &report);
        assert_eq!(enriched["findings"][0]["auto_fixable"], true);
        assert_eq!(
            enriched["findings"][0]["fix_command"],
            "vein pre-commit --fix"
        );
        assert_eq!(enriched["findings"][1]["auto_fixable"], false);
        assert!(enriched["findings"][1].get("fix_command").is_none());
    }

    #[test]
    fn resolve_fix_enabled_honors_lattice_env_var() {
        assert!(!resolve_fix_enabled_with_env(false, None));
        assert!(resolve_fix_enabled_with_env(true, None));
        assert!(resolve_fix_enabled_with_env(false, Some(OsStr::new("1"))));
        assert!(resolve_fix_enabled_with_env(
            false,
            Some(OsStr::new("true"))
        ));
        assert!(!resolve_fix_enabled_with_env(false, Some(OsStr::new("0"))));
        assert!(!resolve_fix_enabled_with_env(true, Some(OsStr::new("0"))));
        assert!(!resolve_fix_enabled_with_env(
            true,
            Some(OsStr::new("false"))
        ));
        assert!(resolve_fix_enabled_with_env(true, Some(OsStr::new(""))));
    }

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
        assert_eq!(
            first, second,
            "second merge must be byte-for-byte idempotent"
        );
    }

    #[test]
    fn merge_hook_content_inserts_before_trailing_exit_zero() {
        let existing = "#!/bin/sh\nset -eu\necho ok\n\nexit 0\n";
        let block =
            "# BEGIN VEIN-PRE-COMMIT-HOOK\nvein pre-commit || exit $?\n# END VEIN-PRE-COMMIT-HOOK";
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
