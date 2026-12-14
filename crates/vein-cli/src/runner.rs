//! Extraction plan execution: dry-run, apply, and optimistic batch verification with
//! binary-search bisection rollback.
//!
//! With verification enabled, all `K` actions are first applied together and verified
//! once. If that batch fails, the group is split in half and each half is settled
//! recursively against the already-accepted state, so every independently valid action
//! is kept and only failing actions are rolled back byte-for-byte, in `O(f log K)`
//! verification runs for `f` failing actions (1 run when everything passes).
//!
//! Safety: before a group writes anything, every destination path is checked (relative,
//! no `..`, no symlinked component) and its on-disk bytes must equal original + accepted
//! edits (or be absent for unscanned, newly created files); otherwise the group fails
//! untouched. Rollback restores exactly the bytes snapshotted right before the write, and
//! a failed rollback halts the whole run with [`ActionStatus::RollbackFailed`].

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::ErrorKind;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use vein_core::extract::{
    ExtractionAction, ExtractionPlan, FileEdit, FileEditKind, SourceKey, apply_file_edits,
};

use crate::cli::{ExtractMode, VerifyMode};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ActionStatus {
    DryRun,
    AppliedUnverified,
    AppliedVerified,
    RolledBack(String),
    Failed(String),
    /// Restoring at least one file after a failed write/verification failed. The run was
    /// halted immediately; `unrestored_paths` may hold partially applied edits.
    RollbackFailed {
        error: String,
        unrestored_paths: Vec<String>,
    },
}

#[derive(Debug, Clone)]
pub struct ActionOutcome {
    pub id: String,
    pub summary: String,
    pub status: ActionStatus,
}

impl ActionOutcome {
    pub fn to_json(&self) -> serde_json::Value {
        let mut value = serde_json::json!({
            "id": self.id,
            "summary": self.summary,
        });
        let extra = match &self.status {
            ActionStatus::DryRun => serde_json::json!({ "status": "dry-run" }),
            ActionStatus::AppliedUnverified => {
                serde_json::json!({ "status": "applied", "verified": false })
            }
            ActionStatus::AppliedVerified => {
                serde_json::json!({ "status": "applied", "verified": true })
            }
            ActionStatus::RolledBack(err) => {
                serde_json::json!({ "status": "rolled-back", "error": err })
            }
            ActionStatus::Failed(err) => serde_json::json!({ "status": "failed", "error": err }),
            ActionStatus::RollbackFailed {
                error,
                unrestored_paths,
            } => serde_json::json!({
                "status": "rollback-failed",
                "error": error,
                "unrestored_paths": unrestored_paths,
            }),
        };
        if let (Some(obj), serde_json::Value::Object(extra)) = (value.as_object_mut(), extra) {
            obj.extend(extra);
        }
        value
    }
}

/// Runs a verification step in a repository root.
pub trait Verifier {
    fn verify(&mut self, working_dir: &Path) -> Result<(), String>;

    /// Verify `working_dir` with optional knowledge of repository-relative paths touched in
    /// the current batch (used by [`AutoEnvVerifier`] for workspace `--package` scoping).
    fn verify_touched(
        &mut self,
        working_dir: &Path,
        _touched_rel_paths: &[String],
    ) -> Result<(), String> {
        self.verify(working_dir)
    }

    /// Verify `working_dir` with both touched relative paths and the pre-write/post-write
    /// text of touched files (used by [`LakeVerifier`] and [`AutoEnvVerifier`] to enforce
    /// the Lean 4 zero-`sorry`/`admit`/`axiom` soundness guard before running `lake`/`lean`).
    fn verify_touched_with_diffs(
        &mut self,
        working_dir: &Path,
        touched_rel_paths: &[String],
        _touched_diffs: &BTreeMap<String, (Option<String>, String)>,
    ) -> Result<(), String> {
        self.verify_touched(working_dir, touched_rel_paths)
    }
}

/// Format a non-zero command failure with the first 8 lines of stderr (falling back to
/// stdout when stderr is empty, as Lean 4 prints compiler diagnostics to stdout).
fn format_verify_failure_output(
    status: std::process::ExitStatus,
    stdout: &[u8],
    stderr: &[u8],
) -> String {
    let stderr_str = String::from_utf8_lossy(stderr);
    let primary = if !stderr_str.trim().is_empty() {
        stderr_str
    } else {
        String::from_utf8_lossy(stdout)
    };
    let snippet = primary.lines().take(8).collect::<Vec<_>>().join("\n");
    format!("verification exited with {status}:\n{snippet}")
}

/// Format a non-zero command failure with the first 8 lines of stderr.
fn format_verify_failure(status: std::process::ExitStatus, stderr: &[u8]) -> String {
    format_verify_failure_output(status, &[], stderr)
}

/// Verifier backed by `cargo check --all-targets` or a custom `sh -c` command.
struct CommandVerifier<'a> {
    mode: &'a VerifyMode,
}

impl Verifier for CommandVerifier<'_> {
    fn verify(&mut self, working_dir: &Path) -> Result<(), String> {
        let output = match self.mode {
            VerifyMode::Off => return Ok(()),
            VerifyMode::CargoCheck | VerifyMode::Auto => Command::new("cargo")
                .args(["check", "--all-targets"])
                .current_dir(working_dir)
                .output()
                .map_err(|e| format!("failed to spawn `cargo check --all-targets`: {e}"))?,
            VerifyMode::LakeCheck => {
                let env = detect_repo_verify_env(working_dir);
                return run_lake_verify_with_env(working_dir, &[], &env);
            }
            VerifyMode::VermilionCheck => Command::new("vrml")
                .arg("--help")
                .current_dir(working_dir)
                .output()
                .map_err(|e| format!("failed to spawn `vrml`: {e}"))?,
            VerifyMode::CustomCommand(cmd) => Command::new("sh")
                .args(["-c", cmd])
                .current_dir(working_dir)
                .output()
                .map_err(|e| format!("failed to spawn verify command `{cmd}`: {e}"))?,
        };
        if output.status.success() {
            return Ok(());
        }
        Err(format_verify_failure_output(
            output.status,
            &output.stdout,
            &output.stderr,
        ))
    }
}

/// Nix sandbox/session variables that must never override the caller's host environment
/// when importing `nix print-dev-env --json` variables.
const NIX_ENV_SKIP_KEYS: &[&str] = &[
    "HOME",
    "USER",
    "LOGNAME",
    "TMP",
    "TMPDIR",
    "TEMP",
    "TEMPDIR",
    "NIX_BUILD_TOP",
    "PWD",
    "OLDPWD",
    "SHLVL",
    "SHELL",
    "TERM",
    "TZ",
    "NIX_LOG_FD",
    "NIX_ENFORCE_PURITY",
    "_",
    "CARGO_INCREMENTAL",
    "CARGO_TARGET_DIR",
    "RUSTUP_HOME",
    "CARGO_HOME",
];

/// Toolchain override environment variables stripped when a repository declares
/// `rust-toolchain.toml` or `rust-toolchain` so Cargo honors rustup on `PATH`.
const RUST_TOOLCHAIN_OVERRIDE_KEYS: &[&str] = &["RUSTC", "CARGO", "RUSTDOC", "RUST_SRC_PATH"];

/// Host environment snapshot used by [`detect_repo_verify_env_with_host`] so environment
/// detection can be tested deterministically without mutating process-global env vars.
#[derive(Debug, Clone)]
struct HostEnvSnapshot {
    path: String,
    home: Option<PathBuf>,
    cargo_home: Option<PathBuf>,
    verify_target_dir: Option<PathBuf>,
    os: &'static str,
    arch: &'static str,
}

impl HostEnvSnapshot {
    fn from_process() -> Self {
        Self {
            path: env::var("PATH").unwrap_or_default(),
            home: env::var_os("HOME")
                .filter(|v| !v.is_empty())
                .map(PathBuf::from),
            cargo_home: env::var_os("CARGO_HOME")
                .filter(|v| !v.is_empty())
                .map(PathBuf::from),
            verify_target_dir: env::var_os("VEIN_VERIFY_TARGET_DIR")
                .filter(|v| !v.is_empty())
                .map(PathBuf::from),
            os: env::consts::OS,
            arch: env::consts::ARCH,
        }
    }
}

/// Detected verification environment for a single repository root.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RepoVerifyEnv {
    /// Whether `flake.nix` exists at the repository root.
    pub has_flake_nix: bool,
    /// Whether `nix print-dev-env` succeeded and contributed dev-shell environment variables.
    pub nix_dev_env_loaded: bool,
    /// Whether `rust-toolchain.toml` or `rust-toolchain` exists at the repository root.
    pub has_rust_toolchain: bool,
    /// Whether `CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER=cc` was injected because
    /// `.cargo/config.toml` requests `clang` while only `cc` is available on `PATH`.
    pub linker_fallback_cc: bool,
    /// Deterministic environment variable overrides for verification commands.
    pub env_vars: BTreeMap<String, String>,
}

/// Detect the zero-touch verification environment for `working_dir` using the host environment.
pub fn detect_repo_verify_env(working_dir: &Path) -> RepoVerifyEnv {
    detect_repo_verify_env_with_host(working_dir, &HostEnvSnapshot::from_process())
}

fn detect_repo_verify_env_with_host(working_dir: &Path, host: &HostEnvSnapshot) -> RepoVerifyEnv {
    let has_flake_nix = working_dir.join("flake.nix").is_file();
    let has_rust_toolchain = working_dir.join("rust-toolchain.toml").is_file()
        || working_dir.join("rust-toolchain").is_file();

    let mut env_vars = BTreeMap::new();
    let mut nix_path: Option<String> = None;
    let mut nix_dev_env_loaded = false;

    if has_flake_nix
        && let Some(nix_bin) = find_executable_in_path("nix", &host.path)
        && let Some((nix_vars, captured_path)) = capture_nix_dev_env(working_dir, &nix_bin)
    {
        env_vars.extend(nix_vars);
        nix_path = captured_path;
        nix_dev_env_loaded = true;
    }

    if has_rust_toolchain {
        for key in RUST_TOOLCHAIN_OVERRIDE_KEYS {
            env_vars.remove(*key);
        }
    }

    let effective_path = build_effective_path(has_rust_toolchain, nix_path.as_deref(), host);
    if !effective_path.is_empty() {
        env_vars.insert("PATH".to_owned(), effective_path.clone());
    }

    // Always disable incremental compilation to prevent rustc dep-graph flakes.
    env_vars.insert("CARGO_INCREMENTAL".to_owned(), "0".to_owned());

    // Isolate target artifacts per repository so parallel workers never contend on Cargo locks.
    let target_dir = resolve_verify_target_dir(working_dir, host);
    env_vars.insert(
        "CARGO_TARGET_DIR".to_owned(),
        target_dir.to_string_lossy().into_owned(),
    );

    let mut linker_fallback_cc = false;
    if host.os == "linux"
        && host.arch == "x86_64"
        && cargo_config_requests_clang(working_dir)
        && find_executable_in_path("clang", &effective_path).is_none()
        && find_executable_in_path("cc", &effective_path).is_some()
    {
        env_vars.insert(
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER".to_owned(),
            "cc".to_owned(),
        );
        linker_fallback_cc = true;
    }

    RepoVerifyEnv {
        has_flake_nix,
        nix_dev_env_loaded,
        has_rust_toolchain,
        linker_fallback_cc,
        env_vars,
    }
}

fn capture_nix_dev_env(
    working_dir: &Path,
    nix_bin: &Path,
) -> Option<(BTreeMap<String, String>, Option<String>)> {
    let output = Command::new(nix_bin)
        .args([
            "print-dev-env",
            "--option",
            "builders",
            "",
            "--no-write-lock-file",
            "--json",
        ])
        .current_dir(working_dir)
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    parse_nix_dev_env_json(&output.stdout)
}

fn parse_nix_dev_env_json(bytes: &[u8]) -> Option<(BTreeMap<String, String>, Option<String>)> {
    let root: serde_json::Value = serde_json::from_slice(bytes).ok()?;
    let vars = root.get("variables")?.as_object()?;
    let mut exported = BTreeMap::new();
    let mut nix_path = None;
    for (key, entry) in vars {
        let Some(obj) = entry.as_object() else {
            continue;
        };
        if obj.get("type").and_then(serde_json::Value::as_str) != Some("exported") {
            continue;
        }
        let Some(val) = obj.get("value").and_then(serde_json::Value::as_str) else {
            continue;
        };
        if key == "PATH" {
            if !val.is_empty() {
                nix_path = Some(val.to_owned());
            }
            continue;
        }
        if NIX_ENV_SKIP_KEYS.contains(&key.as_str()) {
            continue;
        }
        exported.insert(key.clone(), val.to_owned());
    }
    Some((exported, nix_path))
}

fn build_effective_path(
    has_rust_toolchain: bool,
    nix_path: Option<&str>,
    host: &HostEnvSnapshot,
) -> String {
    let mut entries: Vec<PathBuf> = Vec::new();
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();
    let mut push_unique = |dir: PathBuf| {
        if !dir.as_os_str().is_empty() && seen.insert(dir.clone()) {
            entries.push(dir);
        }
    };

    if has_rust_toolchain {
        if let Some(cargo_home) = &host.cargo_home {
            let bin = cargo_home.join("bin");
            if bin.is_dir() {
                push_unique(bin);
            }
        }
        if let Some(home) = &host.home {
            let cargo_bin = home.join(".cargo").join("bin");
            let rustup_toolchains = home.join(".rustup").join("toolchains");
            if cargo_bin.is_dir() {
                push_unique(cargo_bin);
            } else if rustup_toolchains.is_dir() {
                // Even if `.cargo/bin` wasn't created yet, promote any `.cargo/bin` on PATH.
                for dir in env::split_paths(&host.path) {
                    if dir.ends_with(".cargo/bin") {
                        push_unique(dir);
                    }
                }
            }
        }
        for dir in env::split_paths(&host.path) {
            if dir.ends_with(".cargo/bin") {
                push_unique(dir);
            }
        }
    }

    if let Some(np) = nix_path {
        for dir in env::split_paths(np) {
            push_unique(dir);
        }
    }
    for dir in env::split_paths(&host.path) {
        push_unique(dir);
    }
    if let Some(home) = &host.home {
        let elan_bin = home.join(".elan").join("bin");
        if elan_bin.is_dir() {
            push_unique(elan_bin);
        }
    }

    env::join_paths(&entries)
        .map(|os| os.to_string_lossy().into_owned())
        .unwrap_or_else(|_| {
            entries
                .iter()
                .map(|p| p.to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join(":")
        })
}

fn resolve_verify_target_dir(working_dir: &Path, host: &HostEnvSnapshot) -> PathBuf {
    if let Some(override_dir) = &host.verify_target_dir {
        return override_dir.clone();
    }
    let canonical = fs::canonicalize(working_dir).unwrap_or_else(|_| working_dir.to_path_buf());
    let hash_hex = blake3::hash(canonical.to_string_lossy().as_bytes()).to_hex();
    let short_hash = &hash_hex[..16];
    let dir_name = format!("vein-verify-{short_hash}");
    if let Some(home) = &host.home
        && home.is_dir()
    {
        home.join(".cache").join(dir_name)
    } else {
        env::temp_dir().join(dir_name)
    }
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn find_executable_in_path(name: &str, path_var: &str) -> Option<PathBuf> {
    for dir in env::split_paths(path_var) {
        let candidate = dir.join(name);
        if is_executable_file(&candidate) {
            return Some(candidate);
        }
    }
    None
}

/// Strip `# ...` comments outside quoted strings on a single TOML line.
fn strip_toml_comment(line: &str) -> &str {
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for (idx, ch) in line.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        match ch {
            '\\' if in_double => escaped = true,
            '"' if !in_single => in_double = !in_double,
            '\'' if !in_double => in_single = !in_single,
            '#' if !in_double && !in_single => return &line[..idx],
            _ => {}
        }
    }
    line
}

fn unquote_toml_string(raw: &str) -> Option<&str> {
    let trimmed = raw.trim();
    if let Some(inner) = trimmed.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
        return Some(inner);
    }
    if let Some(inner) = trimmed
        .strip_prefix('\'')
        .and_then(|s| s.strip_suffix('\''))
    {
        return Some(inner);
    }
    None
}

/// Return whether a `.cargo/config.toml` section header applies to `x86_64-unknown-linux-gnu`.
fn section_applies_to_x86_64_linux(section: &str) -> bool {
    if section.is_empty() || section == "build" {
        return true;
    }
    let Some(target_spec) = section.strip_prefix("target.") else {
        return false;
    };
    let target_spec = unquote_toml_string(target_spec)
        .unwrap_or(target_spec)
        .trim();
    if target_spec == "x86_64-unknown-linux-gnu" {
        return true;
    }
    if let Some(inner) = target_spec
        .strip_prefix("cfg(")
        .and_then(|s| s.strip_suffix(')'))
    {
        return eval_cfg_for_x86_64_linux(inner);
    }
    false
}

/// Evaluate a Cargo target `cfg(...)` expression against `x86_64-unknown-linux-gnu`.
/// Fails closed (`false`) on unknown predicates so non-Linux target tables never
/// trigger the Linux `cc` linker fallback.
fn eval_cfg_for_x86_64_linux(expr: &str) -> bool {
    let trimmed = expr.trim();
    if trimmed.is_empty() {
        return false;
    }
    if let Some(inner) = trimmed
        .strip_prefix("all(")
        .and_then(|s| s.strip_suffix(')'))
    {
        let args = split_top_level_cfg_args(inner);
        return !args.is_empty() && args.into_iter().all(eval_cfg_for_x86_64_linux);
    }
    if let Some(inner) = trimmed
        .strip_prefix("any(")
        .and_then(|s| s.strip_suffix(')'))
    {
        let args = split_top_level_cfg_args(inner);
        return args.into_iter().any(eval_cfg_for_x86_64_linux);
    }
    if let Some(inner) = trimmed
        .strip_prefix("not(")
        .and_then(|s| s.strip_suffix(')'))
    {
        return !eval_cfg_for_x86_64_linux(inner);
    }
    if let Some((key, val)) = trimmed.split_once('=') {
        let key = key.trim();
        let Some(val) = unquote_toml_string(val) else {
            return false;
        };
        return match key {
            "target_os" => val == "linux",
            "target_arch" => val == "x86_64",
            "target_env" => val == "gnu",
            "target_family" => val == "unix",
            "target_vendor" => val == "unknown",
            _ => false,
        };
    }
    matches!(trimmed, "unix")
}

fn split_top_level_cfg_args(input: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    let mut start = 0usize;
    for (idx, ch) in input.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        match ch {
            '\\' if in_double => escaped = true,
            '"' if !in_single => in_double = !in_double,
            '\'' if !in_double => in_single = !in_single,
            '(' if !in_double && !in_single => depth += 1,
            ')' if !in_double && !in_single => depth = depth.saturating_sub(1),
            ',' if !in_double && !in_single && depth == 0 => {
                let piece = input[start..idx].trim();
                if !piece.is_empty() {
                    parts.push(piece);
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = input[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

/// Return whether `.cargo/config.toml` (or `.cargo/config`) configures `linker = "clang"`
/// for the x86_64-unknown-linux-gnu host target.
fn cargo_config_requests_clang(working_dir: &Path) -> bool {
    let config_path = working_dir.join(".cargo/config.toml");
    let text = fs::read_to_string(&config_path)
        .or_else(|_| fs::read_to_string(working_dir.join(".cargo/config")));
    let Ok(text) = text else {
        return false;
    };
    let mut section = String::new();
    for raw_line in text.lines() {
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if let Some(header) = line.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            section = header.trim().to_owned();
            continue;
        }
        if !section_applies_to_x86_64_linux(&section) {
            continue;
        }
        let Some((key, val)) = line.split_once('=') else {
            continue;
        };
        if key.trim() == "linker"
            && let Some(linker) = unquote_toml_string(val)
            && (linker == "clang" || linker.ends_with("/clang"))
        {
            return true;
        }
    }
    false
}

fn manifest_has_workspace_section(manifest_text: &str) -> bool {
    manifest_text.lines().any(|raw_line| {
        let line = strip_toml_comment(raw_line).trim();
        let Some(header) = line.strip_prefix('[').and_then(|s| s.strip_suffix(']')) else {
            return false;
        };
        let header = header.trim();
        header == "workspace" || header.starts_with("workspace.")
    })
}

/// Build `cargo check` arguments for `working_dir`.
///
/// Uses `cargo check --workspace --all-targets` whenever `<working_dir>/Cargo.toml`
/// defines a `[workspace]` so every downstream workspace member is verified (and
/// `[workspace] exclude` sub-crates never cause spurious `--package` lookup errors),
/// and `cargo check --all-targets` for single-crate repositories.
fn cargo_check_args(working_dir: &Path) -> Vec<String> {
    let is_workspace = fs::read_to_string(working_dir.join("Cargo.toml"))
        .ok()
        .is_some_and(|text| manifest_has_workspace_section(&text));
    if is_workspace {
        vec![
            "check".to_owned(),
            "--workspace".to_owned(),
            "--all-targets".to_owned(),
        ]
    } else {
        vec!["check".to_owned(), "--all-targets".to_owned()]
    }
}

/// Zero-touch environment-aware Cargo verifier that caches environment detection once per
/// repository root so bisection rollback runs reuse the detected dev-shell environment.
#[derive(Debug, Default)]
pub struct AutoEnvVerifier {
    cache: BTreeMap<PathBuf, RepoVerifyEnv>,
    detect_calls: usize,
}

impl AutoEnvVerifier {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn env_for(&mut self, working_dir: &Path) -> &RepoVerifyEnv {
        let key = fs::canonicalize(working_dir).unwrap_or_else(|_| working_dir.to_path_buf());
        let detect_calls = &mut self.detect_calls;
        self.cache.entry(key).or_insert_with(|| {
            *detect_calls += 1;
            detect_repo_verify_env(working_dir)
        })
    }

    #[cfg(test)]
    pub fn detect_calls(&self) -> usize {
        self.detect_calls
    }
}

fn has_lakefile(working_dir: &Path) -> bool {
    working_dir.join("lakefile.lean").is_file() || working_dir.join("lakefile.toml").is_file()
}

/// Resolve a Lean toolchain executable (`lake` or `lean`) from `path_var`, falling back to
/// `<home>/.elan/bin/<tool_name>` when Elan is not on `PATH`.
fn resolve_lean_tool_bin_with_home(
    tool_name: &str,
    path_var: Option<&str>,
    home: Option<&Path>,
) -> PathBuf {
    if let Some(path_var) = path_var
        && let Some(found) = find_executable_in_path(tool_name, path_var)
    {
        return found;
    }
    if let Some(home_dir) = home {
        let candidate = home_dir.join(".elan").join("bin").join(tool_name);
        if is_executable_file(&candidate) {
            return candidate;
        }
    }
    PathBuf::from(tool_name)
}

fn resolve_lean_tool_bin(tool_name: &str, env: &RepoVerifyEnv) -> PathBuf {
    let home = env::var_os("HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from);
    resolve_lean_tool_bin_with_home(
        tool_name,
        env.env_vars.get("PATH").map(String::as_str),
        home.as_deref(),
    )
}

/// Ensure the directory containing `tool_bin` (e.g. `$HOME/.elan/bin`) is present on `PATH`
/// so child tools spawned by `lake`/`lean` also resolve cleanly.
fn path_with_tool_parent(env: &RepoVerifyEnv, tool_bin: &Path) -> Option<String> {
    let parent = tool_bin.parent().filter(|p| !p.as_os_str().is_empty())?;
    let existing = env.env_vars.get("PATH").map(String::as_str).unwrap_or("");
    let mut entries: Vec<PathBuf> = env::split_paths(existing).collect();
    if entries.iter().any(|p| p == parent) {
        return None;
    }
    entries.push(parent.to_path_buf());
    Some(
        env::join_paths(&entries)
            .map(|os| os.to_string_lossy().into_owned())
            .unwrap_or_else(|_| {
                entries
                    .iter()
                    .map(|p| p.to_string_lossy().into_owned())
                    .collect::<Vec<_>>()
                    .join(":")
            }),
    )
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct UnsoundLeanToken {
    token: &'static str,
    line: usize,
    line_text: String,
}

fn is_lean_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}

fn is_lean_ident_continue(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'' | '?' | '!')
}

/// Scan Lean 4 source text for unsound proof tokens (`sorry`, `admit`, `axiom`) outside
/// line comments (`-- ...`), arbitrarily nested block/doc comments (`/- ... -/`), string
/// literals (`"..."` and `r#*"..."#*`), char literals (`'...'`), and guillemet-escaped
/// identifiers (`«...»`).
fn scan_lean_unsound_tokens(src: &str) -> Vec<UnsoundLeanToken> {
    let chars: Vec<char> = src.chars().collect();
    let lines: Vec<&str> = src.lines().collect();
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut block_comment_depth = 0usize;
    let mut prev_was_ident_char = false;

    while i < chars.len() {
        let c = chars[i];
        if block_comment_depth > 0 {
            if c == '/' && chars.get(i + 1) == Some(&'-') {
                block_comment_depth += 1;
                i += 2;
                continue;
            }
            if c == '-' && chars.get(i + 1) == Some(&'/') {
                block_comment_depth -= 1;
                i += 2;
                prev_was_ident_char = false;
                continue;
            }
            if c == '\n' {
                line += 1;
            }
            i += 1;
            continue;
        }

        // Line comment: `-- ...` until newline.
        if c == '-' && chars.get(i + 1) == Some(&'-') {
            i += 2;
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            prev_was_ident_char = false;
            continue;
        }

        // Block / doc comment: `/- ... -/` (nestable in Lean 4).
        if c == '/' && chars.get(i + 1) == Some(&'-') {
            block_comment_depth = 1;
            i += 2;
            prev_was_ident_char = false;
            continue;
        }

        // Raw string literal: `r"..."`, `r#"..."#`, etc.
        if c == 'r' && !prev_was_ident_char {
            let mut hashes = 0usize;
            while chars.get(i + 1 + hashes) == Some(&'#') {
                hashes += 1;
            }
            if chars.get(i + 1 + hashes) == Some(&'"') {
                i += 2 + hashes;
                while i < chars.len() {
                    if chars[i] == '"' {
                        let mut matched_hashes = 0usize;
                        while matched_hashes < hashes
                            && chars.get(i + 1 + matched_hashes) == Some(&'#')
                        {
                            matched_hashes += 1;
                        }
                        if matched_hashes == hashes {
                            i += 1 + hashes;
                            break;
                        }
                    }
                    if chars[i] == '\n' {
                        line += 1;
                    }
                    i += 1;
                }
                prev_was_ident_char = false;
                continue;
            }
        }

        // Standard string literal: `"..."` with backslash escapes.
        if c == '"' {
            i += 1;
            while i < chars.len() {
                if chars[i] == '\\' {
                    if chars.get(i + 1) == Some(&'\n') {
                        line += 1;
                    }
                    i = (i + 2).min(chars.len());
                } else if chars[i] == '"' {
                    i += 1;
                    break;
                } else {
                    if chars[i] == '\n' {
                        line += 1;
                    }
                    i += 1;
                }
            }
            prev_was_ident_char = false;
            continue;
        }

        // Guillemet-escaped identifier: `«...»`.
        if c == '«' {
            i += 1;
            while i < chars.len() {
                if chars[i] == '»' {
                    i += 1;
                    break;
                }
                if chars[i] == '\n' {
                    line += 1;
                    i += 1;
                    break;
                }
                i += 1;
            }
            prev_was_ident_char = true;
            continue;
        }

        // Character literal: `'a'` or `'\''` (only when not trailing an identifier like `x'`).
        if c == '\'' && !prev_was_ident_char {
            if chars.get(i + 1) == Some(&'\\') {
                let mut k = i + 2;
                let limit = (i + 10).min(chars.len());
                if k < limit {
                    k += 1;
                }
                while k < limit && chars[k] != '\'' && chars[k] != '\n' {
                    k += 1;
                }
                if k < limit && chars[k] == '\'' {
                    i = k + 1;
                    prev_was_ident_char = false;
                    continue;
                }
            } else if chars
                .get(i + 1)
                .is_some_and(|ch| *ch != '\'' && *ch != '\n')
                && chars.get(i + 2) == Some(&'\'')
            {
                i += 3;
                prev_was_ident_char = false;
                continue;
            }
        }

        // Identifier / keyword token.
        if is_lean_ident_start(c) {
            let preceded_by_dot = i > 0 && chars[i - 1] == '.';
            let start = i;
            i += 1;
            while i < chars.len() && is_lean_ident_continue(chars[i]) {
                i += 1;
            }
            if !preceded_by_dot {
                let ident: String = chars[start..i].iter().collect();
                let forbidden = match ident.as_str() {
                    "sorry" => Some("sorry"),
                    "admit" => Some("admit"),
                    "axiom" => Some("axiom"),
                    _ => None,
                };
                if let Some(token) = forbidden {
                    let line_text = lines
                        .get(line.saturating_sub(1))
                        .copied()
                        .unwrap_or("")
                        .to_owned();
                    out.push(UnsoundLeanToken {
                        token,
                        line,
                        line_text,
                    });
                }
            }
            prev_was_ident_char = true;
            continue;
        }

        if c == '\n' {
            line += 1;
            prev_was_ident_char = false;
        } else {
            prev_was_ident_char = is_lean_ident_continue(c);
        }
        i += 1;
    }

    out
}

/// Pure Lean 4 soundness guard: verifies that `after` introduces zero new `sorry`, `admit`,
/// or `axiom` tokens outside comments/strings compared to `before` (`None` for newly created
/// files). Rejects unsound edits even when the Lean compiler would otherwise exit 0 with
/// warnings (`sorry`/`axiom`), triggering automatic bisection rollback.
pub fn check_lean_proof_soundness(before: Option<&str>, after: &str) -> Result<(), String> {
    let after_tokens = scan_lean_unsound_tokens(after);
    if after_tokens.is_empty() {
        return Ok(());
    }

    let mut newly_introduced = Vec::new();
    match before {
        None => {
            newly_introduced.extend(after_tokens);
        }
        Some(before_src) => {
            let before_tokens = scan_lean_unsound_tokens(before_src);
            let mut budget: BTreeMap<(&'static str, String), usize> = BTreeMap::new();
            for occ in before_tokens {
                *budget
                    .entry((occ.token, occ.line_text.trim().to_owned()))
                    .or_insert(0) += 1;
            }
            for occ in after_tokens {
                let key = (occ.token, occ.line_text.trim().to_owned());
                if let Some(remaining) = budget.get_mut(&key)
                    && *remaining > 0
                {
                    *remaining -= 1;
                    continue;
                }
                newly_introduced.push(occ);
            }
        }
    }

    if newly_introduced.is_empty() {
        return Ok(());
    }

    let details: Vec<String> = newly_introduced
        .iter()
        .map(|occ| format!("`{}` at line {}", occ.token, occ.line))
        .collect();
    Err(format!(
        "Lean soundness guard rejected newly introduced unsound token(s): {}",
        details.join(", ")
    ))
}

fn check_touched_lean_soundness(
    working_dir: &Path,
    touched_rel_paths: &[String],
    touched_diffs: &BTreeMap<String, (Option<String>, String)>,
) -> Result<(), String> {
    let lean_paths: BTreeSet<&str> = touched_rel_paths
        .iter()
        .map(String::as_str)
        .filter(|p| p.ends_with(".lean"))
        .collect();
    for rel in lean_paths {
        if let Some((before, after)) = touched_diffs.get(rel) {
            check_lean_proof_soundness(before.as_deref(), after)
                .map_err(|err| format!("{rel}: {err}"))?;
        } else {
            let abs = safe_destination(working_dir, rel)?;
            let text = fs::read_to_string(&abs).map_err(|e| {
                format!(
                    "failed to read touched Lean file {} for soundness check: {e}",
                    abs.display()
                )
            })?;
            check_lean_proof_soundness(None, &text).map_err(|err| format!("{rel}: {err}"))?;
        }
    }
    Ok(())
}

/// Choose deterministic Lean 4 kernel verification commands for `working_dir` and the
/// touched relative paths:
/// - With a Lake project (`lakefile.lean`/`lakefile.toml`): run `lake env lean <file>`
///   when a single `.lean` file was edited, or `lake build` when multiple `.lean` files
///   (e.g. a newly created shared module + consumers) or no paths were supplied.
/// - Without a Lakefile: run `lean <file>` on each touched `.lean` file.
pub(crate) fn lake_verify_commands(
    working_dir: &Path,
    touched_rel_paths: &[String],
) -> Vec<(&'static str, Vec<String>)> {
    let lean_paths: Vec<&String> = touched_rel_paths
        .iter()
        .filter(|p| p.ends_with(".lean"))
        .collect();
    if has_lakefile(working_dir) {
        if lean_paths.len() == 1 {
            vec![(
                "lake",
                vec!["env".to_owned(), "lean".to_owned(), lean_paths[0].clone()],
            )]
        } else {
            vec![("lake", vec!["build".to_owned()])]
        }
    } else if !lean_paths.is_empty() {
        lean_paths
            .into_iter()
            .map(|p| ("lean", vec![p.clone()]))
            .collect()
    } else {
        vec![("lake", vec!["build".to_owned()])]
    }
}

static LEAN_OLEAN_TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempOleanDir(PathBuf);

impl TempOleanDir {
    fn new() -> Result<Self, String> {
        let seq = LEAN_OLEAN_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("vein-lean-olean-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir).map_err(|e| {
            format!(
                "failed to create temporary Lean `.olean` directory {}: {e}",
                dir.display()
            )
        })?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempOleanDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Extract top-level `import <Module>...` module names from the header of a Lean 4 file.
fn parse_lean_imports(src: &str) -> Vec<String> {
    let mut modules = Vec::new();
    let mut in_block_comment = 0usize;
    for raw_line in src.lines() {
        let mut cleaned = String::with_capacity(raw_line.len());
        let chars: Vec<char> = raw_line.chars().collect();
        let mut i = 0usize;
        while i < chars.len() {
            if in_block_comment > 0 {
                if chars[i] == '/' && chars.get(i + 1) == Some(&'-') {
                    in_block_comment += 1;
                    i += 2;
                } else if chars[i] == '-' && chars.get(i + 1) == Some(&'/') {
                    in_block_comment -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
                continue;
            }
            if chars[i] == '-' && chars.get(i + 1) == Some(&'-') {
                break;
            }
            if chars[i] == '/' && chars.get(i + 1) == Some(&'-') {
                in_block_comment = 1;
                i += 2;
                continue;
            }
            cleaned.push(chars[i]);
            i += 1;
        }
        let trimmed = cleaned.trim();
        if trimmed.is_empty() || trimmed == "prelude" || trimmed == "module" {
            continue;
        }
        let mut tokens = trimmed.split_whitespace().peekable();
        if matches!(tokens.peek().copied(), Some("public" | "private" | "meta")) {
            tokens.next();
        }
        if tokens.next() != Some("import") {
            break;
        }
        for tok in tokens {
            if matches!(tok, "all" | "meta" | "private" | "public") {
                continue;
            }
            if !tok.is_empty()
                && tok
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-'))
            {
                modules.push(tok.to_owned());
            }
        }
    }
    modules
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct LocalLeanModule {
    root_dir: PathBuf,
    rel_lean_under_root: PathBuf,
    abs_path: PathBuf,
}

/// Resolve a Lean module name (e.g. `Shared` or `Vermilion.Shared`) to an existing local
/// `.lean` file under `<working_dir>/lean`, `<working_dir>/src`, or `<working_dir>`.
fn resolve_local_lean_module(working_dir: &Path, mod_name: &str) -> Option<LocalLeanModule> {
    let mut rel_lean = PathBuf::new();
    let parts: Vec<&str> = mod_name.split('.').collect();
    if parts.is_empty()
        || parts
            .iter()
            .any(|p| p.is_empty() || *p == "." || *p == "..")
    {
        return None;
    }
    for (idx, part) in parts.iter().enumerate() {
        if idx + 1 == parts.len() {
            rel_lean.push(format!("{part}.lean"));
        } else {
            rel_lean.push(part);
        }
    }
    for root in [
        working_dir.join("lean"),
        working_dir.join("src"),
        working_dir.to_path_buf(),
    ] {
        let candidate = root.join(&rel_lean);
        if candidate.is_file() {
            return Some(LocalLeanModule {
                root_dir: root,
                rel_lean_under_root: rel_lean,
                abs_path: candidate,
            });
        }
    }
    None
}

fn canonical_or_self(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

fn collect_local_lean_deps_topo(
    working_dir: &Path,
    lean_paths: &[&String],
) -> Vec<LocalLeanModule> {
    fn visit(
        working_dir: &Path,
        module: &LocalLeanModule,
        visiting: &mut BTreeSet<PathBuf>,
        visited: &mut BTreeSet<PathBuf>,
        ordered: &mut Vec<LocalLeanModule>,
    ) {
        let key = canonical_or_self(&module.abs_path);
        if visited.contains(&key) || !visiting.insert(key.clone()) {
            return;
        }
        if let Ok(src) = fs::read_to_string(&module.abs_path) {
            for imp in parse_lean_imports(&src) {
                if let Some(dep) = resolve_local_lean_module(working_dir, &imp) {
                    visit(working_dir, &dep, visiting, visited, ordered);
                }
            }
        }
        visiting.remove(&key);
        visited.insert(key);
        ordered.push(module.clone());
    }

    let mut visiting = BTreeSet::new();
    let mut visited = BTreeSet::new();
    let mut ordered = Vec::new();
    let sorted_roots: BTreeSet<&str> = lean_paths.iter().map(|s| s.as_str()).collect();
    for rel in sorted_roots {
        let abs = working_dir.join(rel);
        let Ok(src) = fs::read_to_string(&abs) else {
            continue;
        };
        for imp in parse_lean_imports(&src) {
            if let Some(dep) = resolve_local_lean_module(working_dir, &imp) {
                visit(working_dir, &dep, &mut visiting, &mut visited, &mut ordered);
            }
        }
    }
    ordered
}

fn build_standalone_lean_path(
    working_dir: &Path,
    olean_dir: Option<&Path>,
    env: &RepoVerifyEnv,
) -> String {
    let mut entries: Vec<PathBuf> = Vec::new();
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();
    let mut push_unique = |p: PathBuf| {
        if !p.as_os_str().is_empty() && seen.insert(p.clone()) {
            entries.push(p);
        }
    };
    if let Some(dir) = olean_dir {
        push_unique(dir.to_path_buf());
    }
    let lean_subdir = working_dir.join("lean");
    if lean_subdir.is_dir() {
        push_unique(lean_subdir);
    }
    let src_subdir = working_dir.join("src");
    if src_subdir.is_dir() {
        push_unique(src_subdir);
    }
    push_unique(working_dir.to_path_buf());
    if let Some(existing) = env
        .env_vars
        .get("LEAN_PATH")
        .cloned()
        .or_else(|| env::var("LEAN_PATH").ok())
    {
        for dir in env::split_paths(&existing) {
            push_unique(dir);
        }
    }
    env::join_paths(&entries)
        .map(|os| os.to_string_lossy().into_owned())
        .unwrap_or_else(|_| {
            entries
                .iter()
                .map(|p| p.to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join(":")
        })
}

/// Verify touched `.lean` files in a lightweight repository without `lakefile.lean`/
/// `lakefile.toml` by compiling any imported local `.lean` modules to a temporary `.olean`
/// directory (`lean -R <root> -o <tmp>/<Mod>.olean <file>`), setting `LEAN_PATH`, and
/// kernel-checking every touched `.lean` file with `lean <file>`.
fn run_standalone_lean_verify(
    working_dir: &Path,
    lean_paths: &[&String],
    env: &RepoVerifyEnv,
) -> Result<(), String> {
    let lean_bin = resolve_lean_tool_bin("lean", env);
    let extra_path = path_with_tool_parent(env, &lean_bin);
    let local_deps = collect_local_lean_deps_topo(working_dir, lean_paths);
    let temp_olean = if local_deps.is_empty() {
        None
    } else {
        Some(TempOleanDir::new()?)
    };
    let lean_path_var = build_standalone_lean_path(
        working_dir,
        temp_olean.as_ref().map(TempOleanDir::path),
        env,
    );

    let mut already_checked: BTreeSet<PathBuf> = BTreeSet::new();
    if let Some(ref olean_dir) = temp_olean {
        for dep in &local_deps {
            let mut olean_rel = dep.rel_lean_under_root.clone();
            olean_rel.set_extension("olean");
            let olean_out = olean_dir.path().join(&olean_rel);
            if let Some(parent) = olean_out.parent() {
                fs::create_dir_all(parent).map_err(|e| {
                    format!(
                        "failed to create `.olean` directory {}: {e}",
                        parent.display()
                    )
                })?;
            }
            let mut cmd = Command::new(&lean_bin);
            cmd.arg("-R")
                .arg(&dep.root_dir)
                .arg("-o")
                .arg(&olean_out)
                .arg(&dep.abs_path)
                .current_dir(working_dir)
                .envs(&env.env_vars)
                .env("LEAN_PATH", &lean_path_var);
            if let Some(ref p) = extra_path {
                cmd.env("PATH", p);
            }
            let output = cmd.output().map_err(|e| {
                format!(
                    "failed to spawn `{} -R {} -o {} {}`: {e}",
                    lean_bin.display(),
                    dep.root_dir.display(),
                    olean_out.display(),
                    dep.abs_path.display()
                )
            })?;
            if !output.status.success() {
                return Err(format_verify_failure_output(
                    output.status,
                    &output.stdout,
                    &output.stderr,
                ));
            }
            already_checked.insert(canonical_or_self(&dep.abs_path));
        }
    }

    for rel in lean_paths {
        let abs = canonical_or_self(&working_dir.join(rel));
        if already_checked.contains(&abs) {
            continue;
        }
        let mut cmd = Command::new(&lean_bin);
        cmd.arg(rel)
            .current_dir(working_dir)
            .envs(&env.env_vars)
            .env("LEAN_PATH", &lean_path_var);
        if let Some(ref p) = extra_path {
            cmd.env("PATH", p);
        }
        let output = cmd
            .output()
            .map_err(|e| format!("failed to spawn `{} {rel}`: {e}", lean_bin.display()))?;
        if !output.status.success() {
            return Err(format_verify_failure_output(
                output.status,
                &output.stdout,
                &output.stderr,
            ));
        }
    }
    Ok(())
}

fn run_lake_verify_with_env(
    working_dir: &Path,
    touched_rel_paths: &[String],
    env: &RepoVerifyEnv,
) -> Result<(), String> {
    let lean_paths: Vec<&String> = touched_rel_paths
        .iter()
        .filter(|p| p.ends_with(".lean"))
        .collect();
    if !has_lakefile(working_dir) && !lean_paths.is_empty() {
        return run_standalone_lean_verify(working_dir, &lean_paths, env);
    }

    let cmds = lake_verify_commands(working_dir, touched_rel_paths);
    for (bin_name, args) in cmds {
        let bin_path = resolve_lean_tool_bin(bin_name, env);
        let extra_path = path_with_tool_parent(env, &bin_path);
        let mut cmd = Command::new(&bin_path);
        cmd.args(&args).current_dir(working_dir);
        cmd.envs(&env.env_vars);
        if let Some(ref p) = extra_path {
            cmd.env("PATH", p);
        }
        let output = cmd.output().map_err(|e| {
            format!(
                "failed to spawn `{} {}`: {e}",
                bin_path.display(),
                args.join(" ")
            )
        })?;
        if !output.status.success() {
            return Err(format_verify_failure_output(
                output.status,
                &output.stdout,
                &output.stderr,
            ));
        }
    }
    Ok(())
}

/// Lean 4 kernel verifier (`--verify-lake`) that caches dev-shell environment detection
/// per repository root, enforces the zero-`sorry`/`admit`/`axiom` soundness guard, and runs
/// `lake build` / `lake env lean` (or standalone `lean` with `.olean` + `LEAN_PATH` fallback
/// when no Lakefile is present).
#[derive(Debug, Default)]
pub struct LakeVerifier {
    env_cache: AutoEnvVerifier,
}

impl LakeVerifier {
    pub fn new() -> Self {
        Self::default()
    }
}

impl Verifier for LakeVerifier {
    fn verify(&mut self, working_dir: &Path) -> Result<(), String> {
        self.verify_touched_with_diffs(working_dir, &[], &BTreeMap::new())
    }

    fn verify_touched(
        &mut self,
        working_dir: &Path,
        touched_rel_paths: &[String],
    ) -> Result<(), String> {
        self.verify_touched_with_diffs(working_dir, touched_rel_paths, &BTreeMap::new())
    }

    fn verify_touched_with_diffs(
        &mut self,
        working_dir: &Path,
        touched_rel_paths: &[String],
        touched_diffs: &BTreeMap<String, (Option<String>, String)>,
    ) -> Result<(), String> {
        check_touched_lean_soundness(working_dir, touched_rel_paths, touched_diffs)?;
        let env = self.env_cache.env_for(working_dir).clone();
        run_lake_verify_with_env(working_dir, touched_rel_paths, &env)
    }
}

/// Build deterministic `vrml run <dir> <file>` invocations for each touched `.rs` file
/// inside a Vermilion-initialized repository (`<root>/.vermilion/home`).
pub(crate) fn vermilion_verify_commands(
    working_dir: &Path,
    touched_rel_paths: &[String],
) -> Result<Vec<Vec<String>>, String> {
    if !working_dir.join(".vermilion").join("home").exists() {
        return Err(format!(
            "{} is not initialized as a Vermilion project (missing `.vermilion/home`); run `vrml init {}` first",
            working_dir.display(),
            working_dir.display()
        ));
    }
    let rs_paths: Vec<&String> = touched_rel_paths
        .iter()
        .filter(|p| p.ends_with(".rs"))
        .collect();
    if rs_paths.is_empty() {
        return Err(
            "--verify-vermilion requires at least one touched `.rs` Verus source file".to_owned(),
        );
    }
    let mut cmds = Vec::with_capacity(rs_paths.len());
    for rel in rs_paths {
        let p = Path::new(rel);
        let dir = p
            .parent()
            .filter(|d| !d.as_os_str().is_empty())
            .map(|d| d.to_string_lossy().into_owned())
            .unwrap_or_else(|| ".".to_owned());
        let file = p
            .file_name()
            .map(|f| f.to_string_lossy().into_owned())
            .unwrap_or_else(|| rel.clone());
        cmds.push(vec!["run".to_owned(), dir, file]);
    }
    Ok(cmds)
}

fn resolve_vrml_bin(env: &RepoVerifyEnv) -> PathBuf {
    if let Some(explicit) = env::var_os("VERMILION_BIN").filter(|v| !v.is_empty()) {
        return PathBuf::from(explicit);
    }
    if let Some(found) = env
        .env_vars
        .get("PATH")
        .and_then(|path_var| find_executable_in_path("vrml", path_var))
    {
        return found;
    }
    if let Some(home) = env::var_os("HOME").filter(|v| !v.is_empty()) {
        let candidate = PathBuf::from(home).join("git/vermilion/scripts/vrml");
        if candidate.is_file() {
            return candidate;
        }
    }
    PathBuf::from("vrml")
}

/// Vermilion (`vrml run`) Verus -> Lean 4 kernel verifier (`--verify-vermilion`).
#[derive(Debug, Default)]
pub struct VermilionVerifier {
    env_cache: AutoEnvVerifier,
}

impl VermilionVerifier {
    pub fn new() -> Self {
        Self::default()
    }
}

impl Verifier for VermilionVerifier {
    fn verify(&mut self, working_dir: &Path) -> Result<(), String> {
        self.verify_touched(working_dir, &[])
    }

    fn verify_touched(
        &mut self,
        working_dir: &Path,
        touched_rel_paths: &[String],
    ) -> Result<(), String> {
        let env = self.env_cache.env_for(working_dir).clone();
        let cmds = vermilion_verify_commands(working_dir, touched_rel_paths)?;
        let vrml_bin = resolve_vrml_bin(&env);
        let nix_ld = env::var("NIX_LD_LIBRARY_PATH")
            .ok()
            .filter(|s| !s.is_empty());
        for args in cmds {
            let mut cmd = Command::new(&vrml_bin);
            cmd.args(&args).current_dir(working_dir);
            cmd.envs(&env.env_vars);
            if let Some(ref ld) = nix_ld {
                let merged = match env::var("LD_LIBRARY_PATH") {
                    Ok(cur) if !cur.is_empty() => format!("{cur}:{ld}"),
                    _ => ld.clone(),
                };
                cmd.env("LD_LIBRARY_PATH", merged);
            }
            let output = cmd.output().map_err(|e| {
                format!(
                    "failed to spawn `{} {}`: {e}",
                    vrml_bin.display(),
                    args.join(" ")
                )
            })?;
            if !output.status.success() {
                return Err(format_verify_failure(output.status, &output.stderr));
            }
        }
        Ok(())
    }
}

impl Verifier for AutoEnvVerifier {
    fn verify(&mut self, working_dir: &Path) -> Result<(), String> {
        self.verify_touched_with_diffs(working_dir, &[], &BTreeMap::new())
    }

    fn verify_touched(
        &mut self,
        working_dir: &Path,
        touched_rel_paths: &[String],
    ) -> Result<(), String> {
        self.verify_touched_with_diffs(working_dir, touched_rel_paths, &BTreeMap::new())
    }

    fn verify_touched_with_diffs(
        &mut self,
        working_dir: &Path,
        touched_rel_paths: &[String],
        touched_diffs: &BTreeMap<String, (Option<String>, String)>,
    ) -> Result<(), String> {
        let env = self.env_for(working_dir).clone();
        let all_lean =
            !touched_rel_paths.is_empty() && touched_rel_paths.iter().all(|p| p.ends_with(".lean"));
        if all_lean {
            check_touched_lean_soundness(working_dir, touched_rel_paths, touched_diffs)?;
            return run_lake_verify_with_env(working_dir, touched_rel_paths, &env);
        }
        let args = cargo_check_args(working_dir);

        let cargo_bin = env
            .env_vars
            .get("PATH")
            .and_then(|path_var| find_executable_in_path("cargo", path_var))
            .unwrap_or_else(|| PathBuf::from("cargo"));
        let mut cmd = Command::new(&cargo_bin);
        cmd.args(&args).current_dir(working_dir);
        if env.has_rust_toolchain {
            for key in RUST_TOOLCHAIN_OVERRIDE_KEYS {
                cmd.env_remove(key);
            }
        }
        cmd.envs(&env.env_vars);
        let output = cmd.output().map_err(|e| {
            format!(
                "failed to spawn `{} {}`: {e}",
                cargo_bin.display(),
                args.join(" ")
            )
        })?;
        if output.status.success() {
            return Ok(());
        }
        Err(format_verify_failure(output.status, &output.stderr))
    }
}

/// Temporarily append a synthesized differential proof test module to `target_rel_path`,
/// execute `cargo test --lib <test_mod_name>` using [`detect_repo_verify_env`], and
/// **unconditionally** restore the exact original file bytes before returning.
#[cfg_attr(not(test), allow(dead_code))]
pub fn verify_with_differential_proof(
    working_dir: &Path,
    target_rel_path: &str,
    diff_test_code: &str,
    test_mod_name: &str,
) -> Result<(), String> {
    if test_mod_name.is_empty()
        || !test_mod_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(format!(
            "refusing invalid differential proof test module name `{test_mod_name}`"
        ));
    }

    let abs_path = safe_destination(working_dir, target_rel_path)?;
    let original_bytes = fs::read(&abs_path).map_err(|e| {
        format!(
            "failed to snapshot {} before differential proof verification: {e}",
            abs_path.display()
        )
    })?;

    let mut augmented = original_bytes.clone();
    augmented.extend_from_slice(b"\n\n");
    augmented.extend_from_slice(diff_test_code.as_bytes());
    augmented.push(b'\n');

    let write_res = fs::write(&abs_path, &augmented).map_err(|e| {
        format!(
            "failed to write temporary differential proof test to {}: {e}",
            abs_path.display()
        )
    });

    let test_res = match write_res {
        Err(err) => Err(err),
        Ok(()) => {
            let env = detect_repo_verify_env(working_dir);
            let cargo_bin = env
                .env_vars
                .get("PATH")
                .and_then(|path_var| find_executable_in_path("cargo", path_var))
                .unwrap_or_else(|| PathBuf::from("cargo"));
            let mut cmd = Command::new(&cargo_bin);
            cmd.args(["test", "--lib", test_mod_name])
                .current_dir(working_dir);
            if env.has_rust_toolchain {
                for key in RUST_TOOLCHAIN_OVERRIDE_KEYS {
                    cmd.env_remove(key);
                }
            }
            cmd.envs(&env.env_vars);
            match cmd.output() {
                Err(e) => Err(format!(
                    "failed to spawn `{} test --lib {test_mod_name}`: {e}",
                    cargo_bin.display()
                )),
                Ok(output) if output.status.success() => Ok(()),
                Ok(output) => {
                    let stderr = String::from_utf8_lossy(&output.stderr);
                    let stdout = String::from_utf8_lossy(&output.stdout);
                    let detail = if !stdout.trim().is_empty() {
                        stdout.lines().take(12).collect::<Vec<_>>().join("\n")
                    } else {
                        stderr.lines().take(12).collect::<Vec<_>>().join("\n")
                    };
                    Err(format!(
                        "differential proof `{test_mod_name}` failed with {}:\n{detail}",
                        output.status
                    ))
                }
            }
        }
    };

    // Unconditionally restore exact original bytes before returning.
    let restore_res = fs::write(&abs_path, &original_bytes).map_err(|e| {
        format!(
            "failed to restore original bytes of {} after differential proof run: {e}",
            abs_path.display()
        )
    });

    match (test_res, restore_res) {
        (Ok(()), Ok(())) => Ok(()),
        (Err(test_err), Ok(())) => Err(test_err),
        (Ok(()), Err(restore_err)) => Err(restore_err),
        (Err(test_err), Err(restore_err)) => Err(format!("{test_err}\n{restore_err}")),
    }
}

/// Filesystem context shared by every action.
pub struct ApplyCtx<'a> {
    pub repo_roots: &'a BTreeMap<String, PathBuf>,
    pub original_sources: &'a BTreeMap<SourceKey, String>,
}

/// Execute `plan` according to `mode`, returning one outcome per action in plan order.
pub fn execute_plan(
    plan: &ExtractionPlan,
    mode: ExtractMode,
    verify_mode: &VerifyMode,
    ctx: &ApplyCtx<'_>,
) -> Vec<ActionOutcome> {
    if mode != ExtractMode::Apply {
        return plan
            .actions
            .iter()
            .map(|a| outcome(a, ActionStatus::DryRun))
            .collect();
    }
    let mut command_verifier = CommandVerifier { mode: verify_mode };
    let mut auto_verifier = AutoEnvVerifier::new();
    let mut lake_verifier = LakeVerifier::new();
    let mut vermilion_verifier = VermilionVerifier::new();
    let verifier: Option<&mut dyn Verifier> = match verify_mode {
        VerifyMode::Off => None,
        VerifyMode::CargoCheck | VerifyMode::CustomCommand(_) => Some(&mut command_verifier),
        VerifyMode::LakeCheck => Some(&mut lake_verifier),
        VerifyMode::VermilionCheck => Some(&mut vermilion_verifier),
        VerifyMode::Auto => Some(&mut auto_verifier),
    };
    apply_actions(&plan.actions, ctx, verifier).0
}

/// Outcome status of a direct `--apply-edits` invocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ApplyEditsStatus {
    AppliedUnverified,
    AppliedVerified,
    RolledBack(String),
    Failed(String),
    RollbackFailed {
        error: String,
        unrestored_paths: Vec<String>,
    },
}

/// Structured result of [`apply_edits_to_repo`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ApplyEditsResult {
    pub repo: String,
    pub files_touched: Vec<String>,
    pub status: ApplyEditsStatus,
}

impl ApplyEditsResult {
    pub fn is_ok(&self) -> bool {
        matches!(
            self.status,
            ApplyEditsStatus::AppliedUnverified | ApplyEditsStatus::AppliedVerified
        )
    }

    pub fn error_message(&self) -> Option<&str> {
        match &self.status {
            ApplyEditsStatus::AppliedUnverified | ApplyEditsStatus::AppliedVerified => None,
            ApplyEditsStatus::RolledBack(err)
            | ApplyEditsStatus::Failed(err)
            | ApplyEditsStatus::RollbackFailed { error: err, .. } => Some(err.as_str()),
        }
    }

    pub fn to_json(&self) -> serde_json::Value {
        match &self.status {
            ApplyEditsStatus::AppliedUnverified => serde_json::json!({
                "mode": "apply-edits",
                "repo": self.repo,
                "files_touched": self.files_touched,
                "status": "applied",
                "verified": false,
                "error": serde_json::Value::Null,
            }),
            ApplyEditsStatus::AppliedVerified => serde_json::json!({
                "mode": "apply-edits",
                "repo": self.repo,
                "files_touched": self.files_touched,
                "status": "applied",
                "verified": true,
                "error": serde_json::Value::Null,
            }),
            ApplyEditsStatus::RolledBack(err) => serde_json::json!({
                "mode": "apply-edits",
                "repo": self.repo,
                "files_touched": self.files_touched,
                "status": "rolled-back",
                "verified": false,
                "error": err,
            }),
            ApplyEditsStatus::Failed(err) => serde_json::json!({
                "mode": "apply-edits",
                "repo": self.repo,
                "files_touched": self.files_touched,
                "status": "failed",
                "verified": false,
                "error": err,
            }),
            ApplyEditsStatus::RollbackFailed {
                error,
                unrestored_paths,
            } => serde_json::json!({
                "mode": "apply-edits",
                "repo": self.repo,
                "files_touched": self.files_touched,
                "status": "rollback-failed",
                "verified": false,
                "error": error,
                "unrestored_paths": unrestored_paths,
            }),
        }
    }
}

/// Apply a serialized list of [`FileEdit`]s directly to a single repository directory with
/// path-safety checks, atomic pre-write snapshots, optional verification, and byte-for-byte
/// rollback on failure.
pub fn apply_edits_to_repo(
    repo_dir: &Path,
    repo_name: &str,
    edits: &[FileEdit],
    verify_mode: &VerifyMode,
) -> ApplyEditsResult {
    let mut command_verifier = CommandVerifier { mode: verify_mode };
    let mut auto_verifier = AutoEnvVerifier::new();
    let mut lake_verifier = LakeVerifier::new();
    let mut vermilion_verifier = VermilionVerifier::new();
    let verifier: Option<&mut dyn Verifier> = match verify_mode {
        VerifyMode::Off => None,
        VerifyMode::CargoCheck | VerifyMode::CustomCommand(_) => Some(&mut command_verifier),
        VerifyMode::LakeCheck => Some(&mut lake_verifier),
        VerifyMode::VermilionCheck => Some(&mut vermilion_verifier),
        VerifyMode::Auto => Some(&mut auto_verifier),
    };
    apply_edits_with_verifier(repo_dir, repo_name, edits, verifier)
}

fn apply_edits_with_verifier(
    repo_dir: &Path,
    repo_name: &str,
    edits: &[FileEdit],
    mut verifier: Option<&mut dyn Verifier>,
) -> ApplyEditsResult {
    let fail = |files_touched: Vec<String>, err: String| ApplyEditsResult {
        repo: repo_name.to_owned(),
        files_touched,
        status: ApplyEditsStatus::Failed(err),
    };

    if !repo_dir.is_dir() {
        return fail(
            Vec::new(),
            format!(
                "target repository directory does not exist or is not a directory: {}",
                repo_dir.display()
            ),
        );
    }

    let distinct_repos: BTreeSet<&str> = edits
        .iter()
        .map(|e| e.repo.as_str())
        .filter(|r| !r.is_empty())
        .collect();
    if distinct_repos.len() > 1 {
        let names: Vec<&str> = distinct_repos.into_iter().collect();
        return fail(
            Vec::new(),
            format!(
                "refusing multi-repo edits file for single-repo `--apply-edits`: {}",
                names.join(", ")
            ),
        );
    }

    // Resolve each destination path first so aliases like `"src/lib.rs"`, `"./src/lib.rs"`,
    // and `"src//lib.rs"` are grouped into a single edit batch on the resolved file.
    let mut grouped: BTreeMap<PathBuf, (String, Vec<&FileEdit>)> = BTreeMap::new();
    for edit in edits {
        let abs_path = match safe_destination(repo_dir, &edit.path) {
            Ok(p) => p,
            Err(err) => return fail(Vec::new(), err),
        };
        let display_rel = abs_path
            .strip_prefix(repo_dir)
            .ok()
            .map(|p| {
                p.components()
                    .filter_map(|c| match c {
                        Component::Normal(part) => Some(part.to_string_lossy().into_owned()),
                        _ => None,
                    })
                    .collect::<Vec<_>>()
                    .join("/")
            })
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| edit.path.clone());
        grouped
            .entry(abs_path)
            .or_insert_with(|| (display_rel, Vec::new()))
            .1
            .push(edit);
    }
    let mut files_touched: Vec<String> = grouped
        .values()
        .map(|(rel_path, _)| rel_path.clone())
        .collect();
    files_touched.sort();

    let mut rendered = Vec::with_capacity(grouped.len());
    let mut snapshots = Vec::with_capacity(grouped.len());
    let mut touched_diffs: BTreeMap<String, (Option<String>, String)> = BTreeMap::new();
    let mut touches_manifest = false;
    for (abs_path, (rel_path, file_edits)) in grouped {
        if is_cargo_manifest_path(&rel_path) {
            touches_manifest = true;
        }
        let snapshot = match read_snapshot(&abs_path) {
            Ok(s) => s,
            Err(err) => return fail(files_touched, err),
        };
        let original = match &snapshot {
            PreWriteSnapshot::Absent => None,
            PreWriteSnapshot::Present(bytes) => match String::from_utf8(bytes.clone()) {
                Ok(text) => Some(text),
                Err(e) => {
                    return fail(
                        files_touched,
                        format!("file {} is not valid UTF-8: {e}", abs_path.display()),
                    );
                }
            },
        };
        if original.is_none()
            && file_edits
                .iter()
                .any(|edit| edit.kind == FileEditKind::ReplaceSpan)
        {
            return fail(
                files_touched,
                format!(
                    "cannot apply replace-span edit to missing file: {}",
                    abs_path.display()
                ),
            );
        }
        let content = match apply_file_edits(original.as_deref(), &file_edits) {
            Ok(text) => text,
            Err(err) => return fail(files_touched, err),
        };
        touched_diffs.insert(rel_path, (original.clone(), content.clone()));
        rendered.push(RenderedFile {
            abs_path,
            expected: original,
            content,
        });
        snapshots.push(snapshot);
    }

    let lockfile_snapshot = if verifier.is_some() && touches_manifest {
        let rendered_paths: BTreeSet<&Path> =
            rendered.iter().map(|r| r.abs_path.as_path()).collect();
        match safe_destination(repo_dir, "Cargo.lock") {
            Ok(lock_path) if !rendered_paths.contains(lock_path.as_path()) => {
                match read_snapshot(&lock_path) {
                    Ok(snap) => Some((lock_path, snap)),
                    Err(err) => return fail(files_touched, err),
                }
            }
            Ok(_) => None,
            Err(err) => return fail(files_touched, err),
        }
    } else {
        None
    };

    let mut journal = WriteJournal::default();
    if let Err(err) = write_files(&rendered, snapshots, &mut journal) {
        return ApplyEditsResult {
            repo: repo_name.to_owned(),
            files_touched,
            status: failure_to_apply_edits_status(rollback(&journal, err)),
        };
    }
    if let Some(lock) = lockfile_snapshot {
        journal.files.push(lock);
    }

    let verified = if let Some(verifier) = verifier.as_mut() {
        if let Err(err) =
            verifier.verify_touched_with_diffs(repo_dir, &files_touched, &touched_diffs)
        {
            let status = if journal.files.is_empty() && journal.created_dirs.is_empty() {
                ApplyEditsStatus::Failed(err)
            } else {
                failure_to_apply_edits_status(rollback(&journal, err))
            };
            return ApplyEditsResult {
                repo: repo_name.to_owned(),
                files_touched,
                status,
            };
        }
        true
    } else {
        false
    };

    ApplyEditsResult {
        repo: repo_name.to_owned(),
        files_touched,
        status: if verified {
            ApplyEditsStatus::AppliedVerified
        } else {
            ApplyEditsStatus::AppliedUnverified
        },
    }
}

fn failure_to_apply_edits_status(failure: GroupFailure) -> ApplyEditsStatus {
    match failure {
        GroupFailure::Rejected(err) => ApplyEditsStatus::Failed(err),
        GroupFailure::RolledBack(err) => ApplyEditsStatus::RolledBack(err),
        GroupFailure::RollbackFailed {
            error,
            unrestored_paths,
        } => ApplyEditsStatus::RollbackFailed {
            error,
            unrestored_paths,
        },
    }
}

fn outcome(action: &ExtractionAction, status: ActionStatus) -> ActionOutcome {
    ActionOutcome {
        id: action.id.clone(),
        summary: action.summary.clone(),
        status,
    }
}

/// Status message for actions left unsettled because an earlier rollback failed.
const NOT_ATTEMPTED: &str = "not attempted: aborted after rollback failure";

/// Apply `actions` with optimistic batching and bisection; also returns the number of
/// verification runs performed.
///
/// Halts as soon as any rollback fails: the failing group is marked
/// [`ActionStatus::RollbackFailed`] and every unsettled action is reported as not attempted.
pub fn apply_actions(
    actions: &[ExtractionAction],
    ctx: &ApplyCtx<'_>,
    verifier: Option<&mut dyn Verifier>,
) -> (Vec<ActionOutcome>, usize) {
    let mut applier = Applier {
        actions,
        ctx,
        verifier,
        accepted: BTreeMap::new(),
        statuses: vec![None; actions.len()],
        verify_runs: 0,
        aborted: false,
    };
    let all: Vec<usize> = (0..actions.len()).collect();
    applier.settle(&all);
    let unsettled = if applier.aborted {
        NOT_ATTEMPTED
    } else {
        "action was not processed"
    };
    let outcomes = actions
        .iter()
        .zip(applier.statuses)
        .map(|(action, status)| {
            outcome(
                action,
                status.unwrap_or_else(|| ActionStatus::Failed(unsettled.to_owned())),
            )
        })
        .collect();
    (outcomes, applier.verify_runs)
}

/// Why applying a group of actions failed.
enum GroupFailure {
    /// Edits could not be rendered (overlap, bad span, unknown repo) or a pre-write safety
    /// check failed (unsafe path, symlink, unexpected on-disk state); nothing touched disk.
    Rejected(String),
    /// Files were written and then restored exactly (write error or failed verification).
    RolledBack(String),
    /// Restoring at least one path failed; disk state is unknown, so the run must halt.
    RollbackFailed {
        error: String,
        unrestored_paths: Vec<String>,
    },
}

/// A candidate file state rendered from original + accepted + group edits.
struct RenderedFile {
    abs_path: PathBuf,
    /// Bytes the file must hold on disk before writing: original + accepted edits, or
    /// `None` when the file was neither scanned nor created by an accepted action.
    expected: Option<String>,
    content: String,
}

/// On-disk state of a destination captured right before a group writes it.
#[derive(Debug)]
enum PreWriteSnapshot {
    Absent,
    Present(Vec<u8>),
}

/// Everything a group write changed, so rollback restores exactly the pre-write state.
#[derive(Default)]
struct WriteJournal {
    /// Files in write order with their snapshot from before the write.
    files: Vec<(PathBuf, PreWriteSnapshot)>,
    /// Directories newly created for those files, parents before children.
    created_dirs: Vec<PathBuf>,
}

struct Applier<'a, 'v> {
    actions: &'a [ExtractionAction],
    ctx: &'a ApplyCtx<'a>,
    verifier: Option<&'v mut dyn Verifier>,
    /// Edits of accepted actions per file; disk always equals original + accepted.
    accepted: BTreeMap<SourceKey, Vec<FileEdit>>,
    statuses: Vec<Option<ActionStatus>>,
    verify_runs: usize,
    /// Set once a rollback failed; no further group is attempted.
    aborted: bool,
}

impl Applier<'_, '_> {
    fn settle(&mut self, group: &[usize]) {
        if self.aborted || group.is_empty() {
            return;
        }
        let (err, rolled_back) = match self.try_group(group) {
            Ok(()) => {
                self.accept(group);
                return;
            }
            Err(GroupFailure::Rejected(err)) => (err, false),
            Err(GroupFailure::RolledBack(err)) => (err, true),
            Err(GroupFailure::RollbackFailed {
                error,
                unrestored_paths,
            }) => {
                self.aborted = true;
                for &idx in group {
                    self.statuses[idx] = Some(ActionStatus::RollbackFailed {
                        error: error.clone(),
                        unrestored_paths: unrestored_paths.clone(),
                    });
                }
                return;
            }
        };
        match group {
            [single] => {
                self.statuses[*single] = Some(if rolled_back {
                    ActionStatus::RolledBack(err)
                } else {
                    ActionStatus::Failed(err)
                });
            }
            _ => {
                let (left, right) = group.split_at(group.len() / 2);
                self.settle(left);
                self.settle(right);
            }
        }
    }

    fn accept(&mut self, group: &[usize]) {
        let status = if self.verifier.is_some() {
            ActionStatus::AppliedVerified
        } else {
            ActionStatus::AppliedUnverified
        };
        for &idx in group {
            for edit in &self.actions[idx].edits {
                self.accepted
                    .entry((edit.repo.clone(), edit.path.clone()))
                    .or_default()
                    .push(edit.clone());
            }
            self.statuses[idx] = Some(status.clone());
        }
    }

    fn try_group(&mut self, group: &[usize]) -> Result<(), GroupFailure> {
        let rendered = self.render(group).map_err(GroupFailure::Rejected)?;
        let verify_targets = collect_verify_targets(self.actions, group, self.ctx.repo_roots)
            .map_err(GroupFailure::Rejected)?;
        // Check every destination before writing any of them.
        let snapshots = rendered
            .iter()
            .map(check_disk_state)
            .collect::<Result<Vec<_>, _>>()
            .map_err(GroupFailure::Rejected)?;
        // Whenever verification is enabled and a group edits or creates any `Cargo.toml`,
        // snapshot `<repo_root>/Cargo.lock` (present or absent) so rollback restores or
        // removes lockfile mutations produced by `cargo check`.
        let lockfile_snapshots = if self.verifier.is_some() {
            let rendered_paths: BTreeSet<&Path> =
                rendered.iter().map(|r| r.abs_path.as_path()).collect();
            snapshot_cargo_lockfiles(self.actions, group, self.ctx.repo_roots, &rendered_paths)
                .map_err(GroupFailure::Rejected)?
        } else {
            Vec::new()
        };

        let mut journal = WriteJournal::default();
        if let Err(err) = write_files(&rendered, snapshots, &mut journal) {
            return Err(rollback(&journal, err));
        }
        journal.files.extend(lockfile_snapshots);

        if let Some(verifier) = self.verifier.as_mut() {
            let rendered_by_abs: BTreeMap<&Path, (&Option<String>, &String)> = rendered
                .iter()
                .map(|file| (file.abs_path.as_path(), (&file.expected, &file.content)))
                .collect();
            for (dir, touched_paths) in &verify_targets {
                let mut touched_diffs = BTreeMap::new();
                for rel in touched_paths {
                    if let Ok(abs) = safe_destination(dir, rel)
                        && let Some((before, after)) = rendered_by_abs.get(abs.as_path())
                    {
                        touched_diffs.insert(rel.clone(), ((*before).clone(), (*after).clone()));
                    }
                }
                self.verify_runs += 1;
                if let Err(err) =
                    verifier.verify_touched_with_diffs(dir, touched_paths, &touched_diffs)
                {
                    return Err(rollback(&journal, err));
                }
            }
        }
        Ok(())
    }

    fn render(&self, group: &[usize]) -> Result<Vec<RenderedFile>, String> {
        let mut new_edits: BTreeMap<SourceKey, Vec<&FileEdit>> = BTreeMap::new();
        for &idx in group {
            for edit in &self.actions[idx].edits {
                new_edits
                    .entry((edit.repo.clone(), edit.path.clone()))
                    .or_default()
                    .push(edit);
            }
        }

        new_edits
            .into_iter()
            .map(|(key, edits)| {
                let root = self.ctx.repo_roots.get(&key.0).ok_or_else(|| {
                    format!(
                        "refusing to edit repository `{}`: unknown or read-only repository root",
                        key.0
                    )
                })?;
                let abs_path = safe_destination(root, &key.1)?;
                let mut combined: Vec<&FileEdit> = self
                    .accepted
                    .get(&key)
                    .map(|v| v.iter().collect())
                    .unwrap_or_default();
                let original = self.ctx.original_sources.get(&key).map(String::as_str);
                let expected = if original.is_some() || !combined.is_empty() {
                    Some(apply_file_edits(original, &combined)?)
                } else {
                    None
                };
                combined.extend(edits);
                let content = apply_file_edits(original, &combined)?;
                Ok(RenderedFile {
                    abs_path,
                    expected,
                    content,
                })
            })
            .collect()
    }
}

/// Collect the unique writable repository roots touched by every edit in `group` along
/// with the sorted repository-relative paths touched in each root.
///
/// Fails with a clear error if any edit targets a repository missing from `repo_roots`
/// (acting as a defense-in-depth guard against writing to read-only dependencies).
fn collect_verify_targets(
    actions: &[ExtractionAction],
    group: &[usize],
    repo_roots: &BTreeMap<String, PathBuf>,
) -> Result<BTreeMap<PathBuf, Vec<String>>, String> {
    let mut dirs: BTreeMap<PathBuf, BTreeSet<String>> = BTreeMap::new();
    for &idx in group {
        for edit in &actions[idx].edits {
            let root = repo_roots.get(&edit.repo).ok_or_else(|| {
                format!(
                    "refusing to verify or edit repository `{}`: unknown or read-only repository root",
                    edit.repo
                )
            })?;
            dirs.entry(root.clone())
                .or_default()
                .insert(edit.path.clone());
        }
    }
    Ok(dirs
        .into_iter()
        .map(|(root, paths)| (root, paths.into_iter().collect()))
        .collect())
}

fn is_cargo_manifest_path(rel_path: &str) -> bool {
    Path::new(rel_path)
        .file_name()
        .and_then(|name| name.to_str())
        == Some("Cargo.toml")
}

/// Snapshot `<repo_root>/Cargo.lock` for every repository in `group` whose edits touch or
/// create any `Cargo.toml` file (unless `Cargo.lock` is already in `rendered_paths`).
fn snapshot_cargo_lockfiles(
    actions: &[ExtractionAction],
    group: &[usize],
    repo_roots: &BTreeMap<String, PathBuf>,
    rendered_paths: &BTreeSet<&Path>,
) -> Result<Vec<(PathBuf, PreWriteSnapshot)>, String> {
    let mut manifest_roots = BTreeSet::new();
    for &idx in group {
        for edit in &actions[idx].edits {
            if is_cargo_manifest_path(&edit.path)
                && let Some(root) = repo_roots.get(&edit.repo)
            {
                manifest_roots.insert(root.clone());
            }
        }
    }
    let mut snapshots = Vec::with_capacity(manifest_roots.len());
    for root in manifest_roots {
        let lock_path = safe_destination(&root, "Cargo.lock")?;
        if rendered_paths.contains(lock_path.as_path()) {
            continue;
        }
        let snapshot = read_snapshot(&lock_path)?;
        snapshots.push((lock_path, snapshot));
    }
    Ok(snapshots)
}

/// Resolve `rel` under `root`, rejecting absolute paths and `..` components, and refusing
/// to write through any existing symlink between `root` and the destination (inclusive).
fn safe_destination(root: &Path, rel: &str) -> Result<PathBuf, String> {
    let mut parts = Vec::new();
    for component in Path::new(rel).components() {
        match component {
            Component::Normal(part) => parts.push(part),
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "refusing unsafe destination path `{rel}`: must be relative to the repository root without `..`"
                ));
            }
        }
    }
    if parts.is_empty() {
        return Err(format!("refusing empty destination path `{rel}`"));
    }
    let mut abs_path = root.to_path_buf();
    let mut exists = true;
    for part in parts {
        abs_path.push(part);
        if !exists {
            continue;
        }
        match fs::symlink_metadata(&abs_path) {
            Ok(meta) if meta.file_type().is_symlink() => {
                return Err(format!(
                    "refusing to write through symlink: {}",
                    abs_path.display()
                ));
            }
            Ok(_) => {}
            Err(e) if e.kind() == ErrorKind::NotFound => exists = false,
            Err(e) => return Err(format!("failed to inspect {}: {e}", abs_path.display())),
        }
    }
    Ok(abs_path)
}

fn read_snapshot(path: &Path) -> Result<PreWriteSnapshot, String> {
    match fs::read(path) {
        Ok(bytes) => Ok(PreWriteSnapshot::Present(bytes)),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(PreWriteSnapshot::Absent),
        Err(e) => Err(format!(
            "failed to read {} before writing: {e}",
            path.display()
        )),
    }
}

/// Snapshot `file`'s destination, refusing unless disk holds exactly the expected state.
fn check_disk_state(file: &RenderedFile) -> Result<PreWriteSnapshot, String> {
    let snapshot = read_snapshot(&file.abs_path)?;
    match (&file.expected, &snapshot) {
        (None, PreWriteSnapshot::Absent) => Ok(snapshot),
        (None, PreWriteSnapshot::Present(_)) => Err(format!(
            "destination already exists on disk outside scanned sources: {}",
            file.abs_path.display()
        )),
        (Some(expected), PreWriteSnapshot::Present(bytes)) if bytes == expected.as_bytes() => {
            Ok(snapshot)
        }
        (Some(_), _) => Err(format!(
            "file modified on disk since scanning: {}",
            file.abs_path.display()
        )),
    }
}

/// Ancestors of `dir` (inclusive) that do not exist yet, parents first.
fn missing_dirs(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut missing = Vec::new();
    let mut current = Some(dir);
    while let Some(path) = current {
        match fs::symlink_metadata(path) {
            Ok(_) => break,
            Err(e) if e.kind() == ErrorKind::NotFound => {
                missing.push(path.to_path_buf());
                current = path.parent();
            }
            Err(e) => return Err(format!("failed to inspect {}: {e}", path.display())),
        }
    }
    missing.reverse();
    Ok(missing)
}

fn write_files(
    rendered: &[RenderedFile],
    snapshots: Vec<PreWriteSnapshot>,
    journal: &mut WriteJournal,
) -> Result<(), String> {
    for (file, snapshot) in rendered.iter().zip(snapshots) {
        if let Some(parent) = file.abs_path.parent() {
            journal.created_dirs.extend(missing_dirs(parent)?);
            fs::create_dir_all(parent).map_err(|e| {
                format!(
                    "failed to create parent dir for {}: {e}",
                    file.abs_path.display()
                )
            })?;
        }
        journal.files.push((file.abs_path.clone(), snapshot));
        fs::write(&file.abs_path, &file.content)
            .map_err(|e| format!("failed to write {}: {e}", file.abs_path.display()))?;
    }
    Ok(())
}

fn restore_snapshot(path: &Path, snapshot: &PreWriteSnapshot) -> Result<(), String> {
    match snapshot {
        PreWriteSnapshot::Absent => match fs::remove_file(path) {
            Ok(()) => Ok(()),
            Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
            Err(e) => Err(format!("failed to remove {}: {e}", path.display())),
        },
        PreWriteSnapshot::Present(bytes) => {
            fs::write(path, bytes).map_err(|e| format!("failed to restore {}: {e}", path.display()))
        }
    }
}

/// Restore every journaled file to its pre-write snapshot and remove newly created
/// directories that are empty again. Any restore failure yields `RollbackFailed`.
fn rollback(journal: &WriteJournal, err: String) -> GroupFailure {
    let mut errors = Vec::new();
    let mut unrestored = BTreeSet::new();
    for (path, snapshot) in journal.files.iter().rev() {
        if let Err(e) = restore_snapshot(path, snapshot) {
            errors.push(e);
            unrestored.insert(path.display().to_string());
        }
    }
    for dir in journal.created_dirs.iter().rev() {
        match fs::remove_dir(dir) {
            Ok(()) => {}
            Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::DirectoryNotEmpty) => {}
            Err(e) => {
                errors.push(format!(
                    "failed to remove created directory {}: {e}",
                    dir.display()
                ));
                unrestored.insert(dir.display().to_string());
            }
        }
    }
    if errors.is_empty() {
        GroupFailure::RolledBack(err)
    } else {
        GroupFailure::RollbackFailed {
            error: format!("{err}\nrollback errors:\n{}", errors.join("\n")),
            unrestored_paths: unrestored.into_iter().collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};
    use vein_core::UnitKind;
    use vein_core::extract::ExtractionActionKind;
    use vein_core::index::CodeUnitRef;

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Self {
            let nonce = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let path = std::env::temp_dir().join(format!(
                "vein-runner-{label}-{}-{nonce}",
                std::process::id()
            ));
            fs::create_dir_all(path.join("src")).unwrap();
            Self(path)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    /// Fails whenever `src/lib.rs` contains `BAD`.
    #[derive(Default)]
    struct MarkerVerifier {
        calls: usize,
    }

    impl Verifier for MarkerVerifier {
        fn verify(&mut self, dir: &Path) -> Result<(), String> {
            self.calls += 1;
            let content = fs::read_to_string(dir.join("src/lib.rs")).unwrap();
            if content.contains("BAD") {
                Err("marker found".to_owned())
            } else {
                Ok(())
            }
        }
    }

    const ORIGINAL: &str = "slot0;\nslot1;\nslot2;\nslot3;\n";

    fn unit() -> CodeUnitRef {
        CodeUnitRef {
            repo: "demo".to_owned(),
            path: "src/lib.rs".to_owned(),
            kind: UnitKind::Function,
            symbol: "f".to_owned(),
            start_line: 1,
            end_line: 1,
            line_count: 1,
            token_count: 1,
            blake3: String::new(),
            strict_blake3: String::new(),
            literal_blake3: String::new(),
            is_test: false,
            role: Default::default(),
            visibility: Default::default(),
            package_name: None,
        }
    }

    /// Action replacing `slot{slot}` with `replacement`.
    fn action(slot: usize, replacement: &str) -> ExtractionAction {
        let start = slot * 7;
        ExtractionAction {
            id: format!("extract-{}", slot + 1),
            kind: ExtractionActionKind::SameFileDelegate,
            canonical: unit(),
            duplicate: unit(),
            edits: vec![FileEdit {
                repo: "demo".to_owned(),
                path: "src/lib.rs".to_owned(),
                kind: FileEditKind::ReplaceSpan,
                start_byte: start,
                end_byte: start + 5,
                replacement: replacement.to_owned(),
                description: String::new(),
            }],
            summary: format!("slot {slot}"),
            preview_diff: String::new(),
        }
    }

    /// A temp repo `demo` whose `src/lib.rs` holds `ORIGINAL`, as scanned.
    struct Fixture {
        dir: TempDir,
        repo_roots: BTreeMap<String, PathBuf>,
        original_sources: BTreeMap<SourceKey, String>,
    }

    impl Fixture {
        fn new(label: &str) -> Self {
            let dir = TempDir::new(label);
            fs::write(dir.0.join("src/lib.rs"), ORIGINAL).unwrap();
            let repo_roots = BTreeMap::from([("demo".to_owned(), dir.0.clone())]);
            let original_sources = BTreeMap::from([(
                ("demo".to_owned(), "src/lib.rs".to_owned()),
                ORIGINAL.to_owned(),
            )]);
            Self {
                dir,
                repo_roots,
                original_sources,
            }
        }

        fn path(&self, rel: &str) -> PathBuf {
            self.dir.0.join(rel)
        }

        fn apply(
            &self,
            actions: &[ExtractionAction],
            verifier: Option<&mut dyn Verifier>,
        ) -> (Vec<ActionStatus>, usize) {
            let ctx = ApplyCtx {
                repo_roots: &self.repo_roots,
                original_sources: &self.original_sources,
            };
            let (outcomes, runs) = apply_actions(actions, &ctx, verifier);
            (outcomes.into_iter().map(|o| o.status).collect(), runs)
        }
    }

    fn run(actions: &[ExtractionAction]) -> (Vec<ActionStatus>, usize, String) {
        let fixture = Fixture::new("bisect");
        let mut verifier = MarkerVerifier::default();
        let (statuses, runs) = fixture.apply(actions, Some(&mut verifier));
        assert_eq!(runs, verifier.calls);
        let content = fs::read_to_string(fixture.path("src/lib.rs")).unwrap();
        (statuses, runs, content)
    }

    #[test]
    fn passing_batch_is_verified_once() {
        let actions: Vec<_> = (0..4).map(|i| action(i, &format!("ok{i}"))).collect();
        let (statuses, runs, content) = run(&actions);
        assert_eq!(runs, 1);
        assert!(statuses.iter().all(|s| *s == ActionStatus::AppliedVerified));
        assert_eq!(content, "ok0;\nok1;\nok2;\nok3;\n");
    }

    #[test]
    fn failing_batch_bisects_and_rolls_back_only_the_bad_action() {
        let actions = vec![
            action(0, "ok0"),
            action(1, "ok1"),
            action(2, "BAD2"),
            action(3, "ok3"),
        ];
        let (statuses, runs, content) = run(&actions);
        // batch(fail) -> [0,1](pass) -> [2,3](fail) -> [2](fail) -> [3](pass)
        assert_eq!(runs, 5);
        assert_eq!(statuses[0], ActionStatus::AppliedVerified);
        assert_eq!(statuses[1], ActionStatus::AppliedVerified);
        assert!(matches!(&statuses[2], ActionStatus::RolledBack(e) if e.contains("marker found")));
        assert_eq!(statuses[3], ActionStatus::AppliedVerified);
        assert_eq!(content, "ok0;\nok1;\nslot2;\nok3;\n");
    }

    #[test]
    fn single_failing_action_rolls_back_byte_for_byte() {
        let (statuses, runs, content) = run(&[action(1, "BAD1")]);
        assert_eq!(runs, 1);
        assert!(matches!(statuses[0], ActionStatus::RolledBack(_)));
        assert_eq!(content, ORIGINAL);
    }

    #[test]
    fn overlapping_actions_fail_without_touching_accepted_edits() {
        let mut overlapping = action(1, "zz");
        overlapping.edits[0].start_byte = 8;
        let (statuses, _, content) = run(&[action(1, "ok1"), overlapping]);
        assert_eq!(statuses[0], ActionStatus::AppliedVerified);
        assert!(matches!(&statuses[1], ActionStatus::Failed(e) if e.contains("overlapping")));
        assert_eq!(content, "slot0;\nok1;\nslot2;\nslot3;\n");
    }

    #[test]
    fn outcome_json_schema_is_stable() {
        let o = |status| ActionOutcome {
            id: "extract-1".to_owned(),
            summary: "s".to_owned(),
            status,
        };
        assert_eq!(
            o(ActionStatus::AppliedVerified).to_json(),
            serde_json::json!({"id": "extract-1", "summary": "s", "status": "applied", "verified": true})
        );
        assert_eq!(
            o(ActionStatus::RolledBack("e".to_owned())).to_json(),
            serde_json::json!({"id": "extract-1", "summary": "s", "status": "rolled-back", "error": "e"})
        );
        assert_eq!(
            o(ActionStatus::DryRun).to_json(),
            serde_json::json!({"id": "extract-1", "summary": "s", "status": "dry-run"})
        );
    }

    #[test]
    fn rollback_failed_json_schema() {
        let o = ActionOutcome {
            id: "extract-1".to_owned(),
            summary: "s".to_owned(),
            status: ActionStatus::RollbackFailed {
                error: "e".to_owned(),
                unrestored_paths: vec!["/r/src/lib.rs".to_owned()],
            },
        };
        assert_eq!(
            o.to_json(),
            serde_json::json!({
                "id": "extract-1",
                "summary": "s",
                "status": "rollback-failed",
                "error": "e",
                "unrestored_paths": ["/r/src/lib.rs"],
            })
        );
    }

    /// Action creating `src/vein_shared.rs` (never scanned) and delegating slot 0 to it.
    fn create_shared_action() -> ExtractionAction {
        let mut create = action(0, "ok0");
        create.edits.push(FileEdit {
            repo: "demo".to_owned(),
            path: "src/vein_shared.rs".to_owned(),
            kind: FileEditKind::CreateOrAppendFile,
            start_byte: 0,
            end_byte: 0,
            replacement: "pub fn shared() {}\n".to_owned(),
            description: String::new(),
        });
        create
    }

    #[test]
    fn new_file_creation_refuses_to_clobber_unscanned_existing_file() {
        let fixture = Fixture::new("clobber");
        let shared = fixture.path("src/vein_shared.rs");
        fs::write(&shared, "SENTINEL: hand-written, excluded from scan\n").unwrap();
        let mut verifier = MarkerVerifier::default();

        let (statuses, runs) = fixture.apply(&[create_shared_action()], Some(&mut verifier));

        assert_eq!(runs, 0);
        assert!(
            matches!(&statuses[0], ActionStatus::Failed(e) if e.contains("already exists") && e.contains("vein_shared.rs")),
            "{statuses:?}"
        );
        assert_eq!(
            fs::read_to_string(&shared).unwrap(),
            "SENTINEL: hand-written, excluded from scan\n"
        );
        assert_eq!(
            fs::read_to_string(fixture.path("src/lib.rs")).unwrap(),
            ORIGINAL
        );
    }

    #[test]
    fn new_file_is_removed_with_its_new_directory_on_rollback() {
        let fixture = Fixture::new("new-dir");
        let mut create = create_shared_action();
        create.edits[1].path = "src/gen/deep/vein_shared.rs".to_owned();
        create.edits[0].replacement = "BAD0".to_owned();
        let mut verifier = MarkerVerifier::default();

        let (statuses, _) = fixture.apply(&[create], Some(&mut verifier));

        assert!(
            matches!(statuses[0], ActionStatus::RolledBack(_)),
            "{statuses:?}"
        );
        assert!(!fixture.path("src/gen").exists());
        assert_eq!(
            fs::read_to_string(fixture.path("src/lib.rs")).unwrap(),
            ORIGINAL
        );
    }

    #[test]
    fn file_modified_on_disk_after_scan_is_not_overwritten() {
        let fixture = Fixture::new("modified");
        let lib = fixture.path("src/lib.rs");
        let edited = format!("{ORIGINAL}// edited after scan\n");
        fs::write(&lib, &edited).unwrap();
        let mut verifier = MarkerVerifier::default();

        let (statuses, runs) = fixture.apply(&[action(1, "ok1")], Some(&mut verifier));

        assert_eq!(runs, 0);
        assert!(
            matches!(&statuses[0], ActionStatus::Failed(e) if e.contains("modified on disk")),
            "{statuses:?}"
        );
        assert_eq!(fs::read_to_string(&lib).unwrap(), edited);
    }

    #[test]
    fn unsafe_destination_paths_are_rejected_before_writing() {
        let fixture = Fixture::new("unsafe");
        let mut escape = create_shared_action();
        escape.edits[1].path = "../escape.rs".to_owned();
        let mut absolute = create_shared_action();
        absolute.edits[1].path = fixture.path("abs.rs").display().to_string();

        let (statuses, _) = fixture.apply(&[escape], None);
        assert!(
            matches!(&statuses[0], ActionStatus::Failed(e) if e.contains("unsafe destination"))
        );
        let (statuses, _) = fixture.apply(&[absolute], None);
        assert!(
            matches!(&statuses[0], ActionStatus::Failed(e) if e.contains("unsafe destination"))
        );
        assert!(!fixture.dir.0.parent().unwrap().join("escape.rs").exists());
        assert!(!fixture.path("abs.rs").exists());
        assert_eq!(
            fs::read_to_string(fixture.path("src/lib.rs")).unwrap(),
            ORIGINAL
        );
    }

    #[cfg(unix)]
    #[test]
    fn symlinked_destination_component_is_rejected() {
        let fixture = Fixture::new("symlink");
        let outside = TempDir::new("symlink-target");
        std::os::unix::fs::symlink(&outside.0, fixture.path("src/linked")).unwrap();
        let mut create = create_shared_action();
        create.edits[1].path = "src/linked/vein_shared.rs".to_owned();

        let (statuses, _) = fixture.apply(&[create], None);

        assert!(
            matches!(&statuses[0], ActionStatus::Failed(e) if e.contains("symlink")),
            "{statuses:?}"
        );
        assert!(!outside.0.join("src/vein_shared.rs").exists());
        assert!(!outside.0.join("vein_shared.rs").exists());
    }

    /// Behaves like [`MarkerVerifier`] except on call `sabotage_on`, where it replaces
    /// `src/lib.rs` with a directory and fails, so restoring that file cannot succeed.
    struct SabotageVerifier {
        calls: usize,
        sabotage_on: usize,
    }

    impl Verifier for SabotageVerifier {
        fn verify(&mut self, dir: &Path) -> Result<(), String> {
            self.calls += 1;
            let lib = dir.join("src/lib.rs");
            if self.calls == self.sabotage_on {
                fs::remove_file(&lib).unwrap();
                fs::create_dir(&lib).unwrap();
                return Err("sabotaged".to_owned());
            }
            if fs::read_to_string(&lib).unwrap().contains("BAD") {
                Err("marker found".to_owned())
            } else {
                Ok(())
            }
        }
    }

    fn assert_rollback_failed(status: &ActionStatus, lib: &Path) {
        let lib = lib.display().to_string();
        assert!(
            matches!(
                status,
                ActionStatus::RollbackFailed { error, unrestored_paths }
                    if error.contains("sabotaged") && unrestored_paths == &vec![lib.clone()]
            ),
            "{status:?}"
        );
    }

    #[test]
    fn rollback_failure_halts_without_bisecting() {
        let fixture = Fixture::new("rollback-fail");
        let actions: Vec<_> = (0..4).map(|i| action(i, &format!("ok{i}"))).collect();
        let mut verifier = SabotageVerifier {
            calls: 0,
            sabotage_on: 1,
        };

        let (statuses, runs) = fixture.apply(&actions, Some(&mut verifier));

        assert_eq!(runs, 1);
        assert_eq!(verifier.calls, 1);
        let lib = fixture.path("src/lib.rs");
        for status in &statuses {
            assert_rollback_failed(status, &lib);
        }
    }

    #[test]
    fn rollback_failure_in_subgroup_keeps_accepted_and_skips_rest() {
        let fixture = Fixture::new("rollback-fail-sub");
        let actions = vec![
            action(0, "ok0"),
            action(1, "BAD1"),
            action(2, "ok2"),
            action(3, "ok3"),
        ];
        // batch(fail) -> [0,1](fail) -> [0](pass) -> [1](sabotaged rollback) -> halt
        let mut verifier = SabotageVerifier {
            calls: 0,
            sabotage_on: 4,
        };

        let (statuses, runs) = fixture.apply(&actions, Some(&mut verifier));

        assert_eq!(runs, 4);
        assert_eq!(statuses[0], ActionStatus::AppliedVerified);
        assert_rollback_failed(&statuses[1], &fixture.path("src/lib.rs"));
        for status in &statuses[2..] {
            assert_eq!(*status, ActionStatus::Failed(NOT_ATTEMPTED.to_owned()));
        }
    }

    #[derive(Default)]
    struct RecordingVerifier {
        visited: Vec<PathBuf>,
        fail_dir: Option<PathBuf>,
    }

    impl Verifier for RecordingVerifier {
        fn verify(&mut self, dir: &Path) -> Result<(), String> {
            self.visited.push(dir.to_path_buf());
            if self.fail_dir.as_deref() == Some(dir) {
                Err(format!("failed in {}", dir.display()))
            } else {
                Ok(())
            }
        }
    }

    #[test]
    fn multi_repo_action_verifies_every_edited_repo_and_rolls_back_all() {
        let alpha = TempDir::new("multi-alpha");
        let beta = TempDir::new("multi-beta");
        fs::write(alpha.0.join("src/lib.rs"), ORIGINAL).unwrap();
        fs::write(beta.0.join("src/lib.rs"), ORIGINAL).unwrap();

        let repo_roots = BTreeMap::from([
            ("alpha".to_owned(), alpha.0.clone()),
            ("beta".to_owned(), beta.0.clone()),
        ]);
        let original_sources = BTreeMap::from([
            (
                ("alpha".to_owned(), "src/lib.rs".to_owned()),
                ORIGINAL.to_owned(),
            ),
            (
                ("beta".to_owned(), "src/lib.rs".to_owned()),
                ORIGINAL.to_owned(),
            ),
        ]);

        // canonical.repo is "alpha", while edits touch BOTH "alpha" and "beta".
        let mut cross_action = action(0, "ok0");
        cross_action.canonical.repo = "alpha".to_owned();
        cross_action.edits[0].repo = "alpha".to_owned();
        cross_action.edits.push(FileEdit {
            repo: "beta".to_owned(),
            path: "src/lib.rs".to_owned(),
            kind: FileEditKind::ReplaceSpan,
            start_byte: 0,
            end_byte: 5,
            replacement: "ok0".to_owned(),
            description: String::new(),
        });

        let ctx = ApplyCtx {
            repo_roots: &repo_roots,
            original_sources: &original_sources,
        };

        // Failure in `beta` rolls back both `alpha` and `beta`.
        let mut failing_verifier = RecordingVerifier {
            visited: Vec::new(),
            fail_dir: Some(beta.0.clone()),
        };
        let (outcomes, runs) = apply_actions(
            std::slice::from_ref(&cross_action),
            &ctx,
            Some(&mut failing_verifier),
        );
        assert!(matches!(outcomes[0].status, ActionStatus::RolledBack(_)));
        assert_eq!(runs, failing_verifier.visited.len());
        assert!(failing_verifier.visited.contains(&beta.0));
        assert_eq!(
            fs::read_to_string(alpha.0.join("src/lib.rs")).unwrap(),
            ORIGINAL
        );
        assert_eq!(
            fs::read_to_string(beta.0.join("src/lib.rs")).unwrap(),
            ORIGINAL
        );

        // Passing verification visits BOTH `alpha` and `beta` (never only canonical.repo).
        let mut ok_verifier = RecordingVerifier::default();
        let (outcomes, runs) = apply_actions(&[cross_action], &ctx, Some(&mut ok_verifier));
        assert_eq!(outcomes[0].status, ActionStatus::AppliedVerified);
        assert_eq!(runs, 2);
        let visited_set: BTreeSet<PathBuf> = ok_verifier.visited.into_iter().collect();
        assert_eq!(
            visited_set,
            BTreeSet::from([alpha.0.clone(), beta.0.clone()])
        );
    }

    #[test]
    fn refuses_to_edit_repo_missing_from_repo_roots_read_only_guard() {
        let fixture = Fixture::new("ro-dep");
        let dep_dir = TempDir::new("ro-dep-ext");
        fs::write(dep_dir.0.join("src/lib.rs"), ORIGINAL).unwrap();

        // Action edits both writable `demo` and read-only `dep:cargo:ext@0.1.0` (absent from repo_roots).
        let mut bad = action(0, "ok0");
        bad.edits.push(FileEdit {
            repo: "dep:cargo:ext@0.1.0".to_owned(),
            path: "src/lib.rs".to_owned(),
            kind: FileEditKind::ReplaceSpan,
            start_byte: 0,
            end_byte: 5,
            replacement: "hack".to_owned(),
            description: String::new(),
        });

        let mut verifier = MarkerVerifier::default();
        let (statuses, runs) = fixture.apply(&[bad], Some(&mut verifier));
        assert_eq!(runs, 0);
        assert!(
            matches!(&statuses[0], ActionStatus::Failed(e) if e.contains("dep:cargo:ext@0.1.0")),
            "{statuses:?}"
        );
        // Writable `demo` was untouched too because rejection happened pre-write.
        assert_eq!(
            fs::read_to_string(fixture.path("src/lib.rs")).unwrap(),
            ORIGINAL
        );
        assert_eq!(
            fs::read_to_string(dep_dir.0.join("src/lib.rs")).unwrap(),
            ORIGINAL
        );
    }

    /// Simulates `cargo check` mutating or creating `Cargo.lock` before failing.
    struct LockMutatingVerifier {
        lock_content: String,
        should_fail: bool,
    }

    impl Verifier for LockMutatingVerifier {
        fn verify(&mut self, dir: &Path) -> Result<(), String> {
            fs::write(dir.join("Cargo.lock"), &self.lock_content).unwrap();
            if self.should_fail {
                Err("simulated cargo check failure".to_owned())
            } else {
                Ok(())
            }
        }
    }

    #[test]
    fn cargo_lock_is_restored_or_removed_on_failed_verify_rollback() {
        let manifest_orig = "[workspace]\nmembers = []\n";
        let lock_orig = "# original lockfile\nversion = 4\n";

        // Case 1: existing Cargo.lock is restored byte-for-byte on rollback.
        let mut fixture = Fixture::new("lock-present");
        fs::write(fixture.path("Cargo.toml"), manifest_orig).unwrap();
        fs::write(fixture.path("Cargo.lock"), lock_orig).unwrap();
        fixture.original_sources.insert(
            ("demo".to_owned(), "Cargo.toml".to_owned()),
            manifest_orig.to_owned(),
        );
        let mut edit_manifest = action(0, "ok0");
        edit_manifest.edits.push(FileEdit {
            repo: "demo".to_owned(),
            path: "Cargo.toml".to_owned(),
            kind: FileEditKind::EnsureLine,
            start_byte: 0,
            end_byte: 0,
            replacement: "# added by action".to_owned(),
            description: String::new(),
        });

        let mut verifier = LockMutatingVerifier {
            lock_content: "# dirty lockfile from failed cargo check\n".to_owned(),
            should_fail: true,
        };
        let (statuses, runs) = fixture.apply(&[edit_manifest], Some(&mut verifier));
        assert_eq!(runs, 1);
        assert!(matches!(statuses[0], ActionStatus::RolledBack(_)));
        assert_eq!(
            fs::read_to_string(fixture.path("Cargo.lock")).unwrap(),
            lock_orig
        );
        assert_eq!(
            fs::read_to_string(fixture.path("Cargo.toml")).unwrap(),
            manifest_orig
        );

        // Case 2: absent Cargo.lock created during failed verify is deleted cleanly,
        // and newly created crate directories (`crates/new-lib/src`, `crates/new-lib`, `crates`)
        // are removed cleanly on rollback.
        let mut fixture = Fixture::new("lock-absent-new-crate");
        fs::write(fixture.path("Cargo.toml"), manifest_orig).unwrap();
        fixture.original_sources.insert(
            ("demo".to_owned(), "Cargo.toml".to_owned()),
            manifest_orig.to_owned(),
        );
        let mut new_crate_action = action(0, "ok0");
        new_crate_action.edits.push(FileEdit {
            repo: "demo".to_owned(),
            path: "crates/new-lib/Cargo.toml".to_owned(),
            kind: FileEditKind::CreateOrAppendFile,
            start_byte: 0,
            end_byte: 0,
            replacement: "[package]\nname = \"new-lib\"\nversion = \"0.1.0\"\n".to_owned(),
            description: String::new(),
        });
        new_crate_action.edits.push(FileEdit {
            repo: "demo".to_owned(),
            path: "crates/new-lib/src/lib.rs".to_owned(),
            kind: FileEditKind::CreateOrAppendFile,
            start_byte: 0,
            end_byte: 0,
            replacement: "pub mod vein_shared;\n".to_owned(),
            description: String::new(),
        });
        new_crate_action.edits.push(FileEdit {
            repo: "demo".to_owned(),
            path: "crates/new-lib/src/vein_shared.rs".to_owned(),
            kind: FileEditKind::CreateOrAppendFile,
            start_byte: 0,
            end_byte: 0,
            replacement: "pub fn shared() {}\n".to_owned(),
            description: String::new(),
        });

        let mut verifier = LockMutatingVerifier {
            lock_content: "# generated by cargo check\n".to_owned(),
            should_fail: true,
        };
        let (statuses, runs) = fixture.apply(&[new_crate_action], Some(&mut verifier));
        assert_eq!(runs, 1);
        assert!(matches!(statuses[0], ActionStatus::RolledBack(_)));
        assert!(!fixture.path("Cargo.lock").exists());
        assert!(!fixture.path("crates/new-lib/src/vein_shared.rs").exists());
        assert!(!fixture.path("crates/new-lib/src/lib.rs").exists());
        assert!(!fixture.path("crates/new-lib/Cargo.toml").exists());
        assert!(!fixture.path("crates/new-lib/src").exists());
        assert!(!fixture.path("crates/new-lib").exists());
        assert!(!fixture.path("crates").exists());
        assert_eq!(
            fs::read_to_string(fixture.path("src/lib.rs")).unwrap(),
            ORIGINAL
        );
    }

    #[cfg(unix)]
    fn write_executable(path: &Path, script: &str) {
        use std::os::unix::fs::PermissionsExt;
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(path, script).unwrap();
        let mut perms = fs::metadata(path).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(path, perms).unwrap();
    }

    #[test]
    fn detect_repo_verify_env_sets_incremental_zero_and_private_target_dir() {
        let repo = TempDir::new("env-basic");
        let fake_home = TempDir::new("env-home");
        let host = HostEnvSnapshot {
            path: "/usr/bin:/bin".to_owned(),
            home: Some(fake_home.0.clone()),
            cargo_home: None,
            verify_target_dir: None,
            os: "linux",
            arch: "x86_64",
        };
        let detected = detect_repo_verify_env_with_host(&repo.0, &host);
        assert!(!detected.has_flake_nix);
        assert!(!detected.nix_dev_env_loaded);
        assert!(!detected.has_rust_toolchain);
        assert!(!detected.linker_fallback_cc);
        assert_eq!(
            detected
                .env_vars
                .get("CARGO_INCREMENTAL")
                .map(String::as_str),
            Some("0")
        );
        let target_dir = detected
            .env_vars
            .get("CARGO_TARGET_DIR")
            .expect("CARGO_TARGET_DIR must be set");
        let expected_prefix = fake_home.0.join(".cache").join("vein-verify-");
        assert!(
            target_dir.starts_with(expected_prefix.to_string_lossy().as_ref()),
            "expected private target dir under {}, got {target_dir}",
            expected_prefix.display()
        );

        // Second call on same working_dir yields identical deterministic target dir.
        let detected_again = detect_repo_verify_env_with_host(&repo.0, &host);
        assert_eq!(
            detected_again.env_vars.get("CARGO_TARGET_DIR"),
            Some(target_dir)
        );

        // Explicit `VEIN_VERIFY_TARGET_DIR` overrides the default private target dir.
        let override_dir = repo.0.join("custom-target");
        let override_host = HostEnvSnapshot {
            verify_target_dir: Some(override_dir.clone()),
            ..host
        };
        let overridden = detect_repo_verify_env_with_host(&repo.0, &override_host);
        assert_eq!(
            overridden
                .env_vars
                .get("CARGO_TARGET_DIR")
                .map(String::as_str),
            Some(override_dir.to_string_lossy().as_ref())
        );
    }

    #[cfg(unix)]
    #[test]
    fn detect_repo_verify_env_with_flake_nix_captures_dev_env_and_falls_back_on_error() {
        let repo = TempDir::new("env-flake");
        fs::write(repo.0.join("flake.nix"), "{ outputs = _: {}; }\n").unwrap();

        // Case 1: mock `nix` returns valid `print-dev-env --json` payload.
        let ok_bin = TempDir::new("mock-nix-ok");
        write_executable(
            &ok_bin.0.join("nix"),
            r#"#!/bin/sh
cat <<'EOF'
{
  "variables": {
    "PATH": { "type": "exported", "value": "/nix/store/fake-cargo/bin:/nix/store/fake-cc/bin" },
    "PKG_CONFIG_PATH": { "type": "exported", "value": "/nix/store/fake-openssl/lib/pkgconfig" },
    "HOME": { "type": "exported", "value": "/homeless-shelter" },
    "TMPDIR": { "type": "exported", "value": "/build" },
    "CARGO_INCREMENTAL": { "type": "exported", "value": "1" }
  }
}
EOF
"#,
        );
        let fake_home = TempDir::new("flake-home");
        let host = HostEnvSnapshot {
            path: ok_bin.0.to_string_lossy().into_owned(),
            home: Some(fake_home.0.clone()),
            cargo_home: None,
            verify_target_dir: None,
            os: "linux",
            arch: "x86_64",
        };
        let env_ok = detect_repo_verify_env_with_host(&repo.0, &host);
        assert!(env_ok.has_flake_nix);
        assert!(env_ok.nix_dev_env_loaded);
        assert_eq!(
            env_ok.env_vars.get("PKG_CONFIG_PATH").map(String::as_str),
            Some("/nix/store/fake-openssl/lib/pkgconfig")
        );
        // Sandbox variables must not leak, and CARGO_INCREMENTAL stays 0.
        assert!(!env_ok.env_vars.contains_key("HOME"));
        assert!(!env_ok.env_vars.contains_key("TMPDIR"));
        assert_eq!(
            env_ok.env_vars.get("CARGO_INCREMENTAL").map(String::as_str),
            Some("0")
        );
        let path_val = env_ok.env_vars.get("PATH").expect("PATH present");
        assert!(
            path_val.starts_with("/nix/store/fake-cargo/bin"),
            "{path_val}"
        );

        // Case 2: mock `nix` fails (non-zero exit) -> falls back cleanly to host env.
        let bad_bin = TempDir::new("mock-nix-fail");
        write_executable(&bad_bin.0.join("nix"), "#!/bin/sh\nexit 1\n");
        let fail_host = HostEnvSnapshot {
            path: bad_bin.0.to_string_lossy().into_owned(),
            ..host.clone()
        };
        let env_fail = detect_repo_verify_env_with_host(&repo.0, &fail_host);
        assert!(env_fail.has_flake_nix);
        assert!(!env_fail.nix_dev_env_loaded);
        assert_eq!(
            env_fail
                .env_vars
                .get("CARGO_INCREMENTAL")
                .map(String::as_str),
            Some("0")
        );

        // Case 3: `nix` not on PATH -> falls back cleanly without error.
        let empty_bin = TempDir::new("no-nix");
        let no_nix_host = HostEnvSnapshot {
            path: empty_bin.0.to_string_lossy().into_owned(),
            ..host
        };
        let env_no_nix = detect_repo_verify_env_with_host(&repo.0, &no_nix_host);
        assert!(env_no_nix.has_flake_nix);
        assert!(!env_no_nix.nix_dev_env_loaded);
    }

    #[cfg(unix)]
    #[test]
    fn detect_repo_verify_env_rust_toolchain_precedes_nix_store_in_path() {
        let repo = TempDir::new("env-toolchain");
        fs::write(
            repo.0.join("rust-toolchain.toml"),
            "[toolchain]\nchannel = \"stable\"\n",
        )
        .unwrap();
        let fake_home = TempDir::new("toolchain-home");
        let cargo_bin = fake_home.0.join(".cargo/bin");
        fs::create_dir_all(&cargo_bin).unwrap();
        fs::create_dir_all(fake_home.0.join(".rustup/toolchains")).unwrap();

        let host = HostEnvSnapshot {
            path: format!("/nix/store/abc-cargo/bin:{}", cargo_bin.display()),
            home: Some(fake_home.0.clone()),
            cargo_home: None,
            verify_target_dir: None,
            os: "linux",
            arch: "x86_64",
        };
        let detected = detect_repo_verify_env_with_host(&repo.0, &host);
        assert!(detected.has_rust_toolchain);
        let path_entries: Vec<PathBuf> =
            env::split_paths(detected.env_vars.get("PATH").expect("PATH")).collect();
        let cargo_pos = path_entries
            .iter()
            .position(|p| p == &cargo_bin)
            .expect("cargo_bin must be on PATH");
        let nix_pos = path_entries
            .iter()
            .position(|p| p == Path::new("/nix/store/abc-cargo/bin"))
            .expect("nix store entry preserved");
        assert!(
            cargo_pos < nix_pos,
            "rustup cargo bin must precede nix store toolchain: {path_entries:?}"
        );
    }

    #[cfg(unix)]
    #[test]
    fn detect_repo_verify_env_linker_fallback_triggers_only_when_clang_missing() {
        let repo = TempDir::new("env-linker");
        fs::create_dir_all(repo.0.join(".cargo")).unwrap();
        fs::write(
            repo.0.join(".cargo/config.toml"),
            "[target.x86_64-unknown-linux-gnu]\nlinker = \"clang\"\n",
        )
        .unwrap();

        // PATH with `cc` only (no `clang`) -> injects fallback `cc`.
        let bin_cc_only = TempDir::new("bin-cc-only");
        write_executable(&bin_cc_only.0.join("cc"), "#!/bin/sh\nexit 0\n");
        let host_cc_only = HostEnvSnapshot {
            path: bin_cc_only.0.to_string_lossy().into_owned(),
            home: None,
            cargo_home: None,
            verify_target_dir: None,
            os: "linux",
            arch: "x86_64",
        };
        let detected_fallback = detect_repo_verify_env_with_host(&repo.0, &host_cc_only);
        assert!(detected_fallback.linker_fallback_cc);
        assert_eq!(
            detected_fallback
                .env_vars
                .get("CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER")
                .map(String::as_str),
            Some("cc")
        );

        // PATH with both `cc` and `clang` -> does NOT override linker.
        let bin_with_clang = TempDir::new("bin-with-clang");
        write_executable(&bin_with_clang.0.join("cc"), "#!/bin/sh\nexit 0\n");
        write_executable(&bin_with_clang.0.join("clang"), "#!/bin/sh\nexit 0\n");
        let host_with_clang = HostEnvSnapshot {
            path: bin_with_clang.0.to_string_lossy().into_owned(),
            ..host_cc_only
        };
        let detected_clang = detect_repo_verify_env_with_host(&repo.0, &host_with_clang);
        assert!(!detected_clang.linker_fallback_cc);
        assert!(
            !detected_clang
                .env_vars
                .contains_key("CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER")
        );
    }

    #[test]
    fn auto_env_verifier_caches_detection_per_working_dir() {
        let repo_a = TempDir::new("cache-a");
        let repo_b = TempDir::new("cache-b");
        let mut verifier = AutoEnvVerifier::new();
        assert_eq!(verifier.detect_calls(), 0);

        let first = verifier.env_for(&repo_a.0).clone();
        assert_eq!(verifier.detect_calls(), 1);
        let second = verifier.env_for(&repo_a.0).clone();
        assert_eq!(verifier.detect_calls(), 1);
        assert_eq!(first, second);

        let _ = verifier.env_for(&repo_b.0);
        assert_eq!(verifier.detect_calls(), 2);
        let _ = verifier.env_for(&repo_b.0);
        assert_eq!(verifier.detect_calls(), 2);
    }

    #[test]
    fn cargo_check_args_uses_workspace_for_workspaces_and_all_targets_for_single_crate() {
        let ws = TempDir::new("ws-scope");
        fs::write(
            ws.0.join("Cargo.toml"),
            "[workspace]\nmembers = [\"crates/alpha\", \"crates/beta\"]\nexclude = [\"tools/excluded\"]\n",
        )
        .unwrap();
        assert_eq!(
            cargo_check_args(&ws.0),
            vec!["check", "--workspace", "--all-targets"]
        );

        let single = TempDir::new("single-scope");
        fs::write(
            single.0.join("Cargo.toml"),
            "[package]\nname = \"solo\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        assert_eq!(cargo_check_args(&single.0), vec!["check", "--all-targets"]);
    }

    #[cfg(unix)]
    #[test]
    fn detect_repo_verify_env_strips_nix_rust_overrides_under_rust_toolchain() {
        let repo = TempDir::new("env-flake-toolchain");
        fs::write(repo.0.join("flake.nix"), "{ outputs = _: {}; }\n").unwrap();
        fs::write(
            repo.0.join("rust-toolchain.toml"),
            "[toolchain]\nchannel = \"stable\"\n",
        )
        .unwrap();

        let ok_bin = TempDir::new("mock-nix-rustc");
        write_executable(
            &ok_bin.0.join("nix"),
            r#"#!/bin/sh
cat <<'EOF'
{
  "variables": {
    "PATH": { "type": "exported", "value": "/nix/store/fake-cargo/bin" },
    "RUSTC": { "type": "exported", "value": "/nix/store/fake-rustc/bin/rustc" },
    "CARGO": { "type": "exported", "value": "/nix/store/fake-cargo/bin/cargo" },
    "RUSTDOC": { "type": "exported", "value": "/nix/store/fake-rustc/bin/rustdoc" },
    "RUST_SRC_PATH": { "type": "exported", "value": "/nix/store/fake-rust-src" },
    "PKG_CONFIG_PATH": { "type": "exported", "value": "/nix/store/fake-openssl/lib/pkgconfig" }
  }
}
EOF
"#,
        );
        let fake_home = TempDir::new("flake-toolchain-home");
        let cargo_bin = fake_home.0.join(".cargo/bin");
        fs::create_dir_all(&cargo_bin).unwrap();
        let host = HostEnvSnapshot {
            path: ok_bin.0.to_string_lossy().into_owned(),
            home: Some(fake_home.0.clone()),
            cargo_home: None,
            verify_target_dir: None,
            os: "linux",
            arch: "x86_64",
        };
        let detected = detect_repo_verify_env_with_host(&repo.0, &host);
        assert!(detected.has_flake_nix);
        assert!(detected.nix_dev_env_loaded);
        assert!(detected.has_rust_toolchain);
        for stripped in RUST_TOOLCHAIN_OVERRIDE_KEYS {
            assert!(
                !detected.env_vars.contains_key(*stripped),
                "{stripped} must be stripped when rust-toolchain.toml is present: {:?}",
                detected.env_vars
            );
        }
        assert_eq!(
            detected.env_vars.get("PKG_CONFIG_PATH").map(String::as_str),
            Some("/nix/store/fake-openssl/lib/pkgconfig")
        );
    }

    #[test]
    fn cargo_config_requests_clang_ignores_macos_and_non_x86_64_linux_targets() {
        let macos_only = TempDir::new("linker-macos");
        fs::create_dir_all(macos_only.0.join(".cargo")).unwrap();
        fs::write(
            macos_only.0.join(".cargo/config.toml"),
            "[target.'cfg(target_os = \"macos\")']\nlinker = \"clang\"\n",
        )
        .unwrap();
        assert!(!cargo_config_requests_clang(&macos_only.0));

        let arm_linux = TempDir::new("linker-arm-linux");
        fs::create_dir_all(arm_linux.0.join(".cargo")).unwrap();
        fs::write(
            arm_linux.0.join(".cargo/config.toml"),
            "[target.'cfg(all(target_os = \"linux\", target_arch = \"aarch64\"))']\nlinker = \"clang\"\n",
        )
        .unwrap();
        assert!(!cargo_config_requests_clang(&arm_linux.0));

        let windows_cfg = TempDir::new("linker-windows");
        fs::create_dir_all(windows_cfg.0.join(".cargo")).unwrap();
        fs::write(
            windows_cfg.0.join(".cargo/config.toml"),
            "[target.\"cfg(windows)\"]\nlinker = \"clang\"\n",
        )
        .unwrap();
        assert!(!cargo_config_requests_clang(&windows_cfg.0));

        let linux_cfg = TempDir::new("linker-linux-cfg");
        fs::create_dir_all(linux_cfg.0.join(".cargo")).unwrap();
        fs::write(
            linux_cfg.0.join(".cargo/config.toml"),
            "[target.'cfg(all(target_os = \"linux\", target_arch = \"x86_64\"))']\nlinker = \"clang\"\n",
        )
        .unwrap();
        assert!(cargo_config_requests_clang(&linux_cfg.0));

        let linux_os_cfg = TempDir::new("linker-linux-os-cfg");
        fs::create_dir_all(linux_os_cfg.0.join(".cargo")).unwrap();
        fs::write(
            linux_os_cfg.0.join(".cargo/config.toml"),
            "[target.'cfg(target_os = \"linux\")']\nlinker = \"clang\"\n",
        )
        .unwrap();
        assert!(cargo_config_requests_clang(&linux_os_cfg.0));
    }

    #[test]
    fn apply_edits_with_verifier_merges_equivalent_relative_paths_without_clobbering() {
        let repo = TempDir::new("apply-edits-alias-paths");
        fs::write(repo.0.join("src/lib.rs"), ORIGINAL).unwrap();

        let edits = vec![
            FileEdit {
                repo: "demo".to_owned(),
                path: "src/lib.rs".to_owned(),
                kind: FileEditKind::ReplaceSpan,
                start_byte: 0,
                end_byte: 5,
                replacement: "ok000".to_owned(),
                description: "first slot".to_owned(),
            },
            FileEdit {
                repo: "demo".to_owned(),
                path: "./src/lib.rs".to_owned(),
                kind: FileEditKind::ReplaceSpan,
                start_byte: 7,
                end_byte: 12,
                replacement: "ok111".to_owned(),
                description: "second slot via ./ prefix".to_owned(),
            },
            FileEdit {
                repo: "demo".to_owned(),
                path: "src//lib.rs".to_owned(),
                kind: FileEditKind::ReplaceSpan,
                start_byte: 14,
                end_byte: 19,
                replacement: "ok222".to_owned(),
                description: "third slot via double slash".to_owned(),
            },
        ];

        let mut verifier = MarkerVerifier::default();
        let res = apply_edits_with_verifier(&repo.0, "demo", &edits, Some(&mut verifier));
        assert!(res.is_ok(), "{res:?}");
        assert_eq!(res.status, ApplyEditsStatus::AppliedVerified);
        assert_eq!(res.files_touched, vec!["src/lib.rs"]);
        assert_eq!(
            fs::read_to_string(repo.0.join("src/lib.rs")).unwrap(),
            "ok000;\nok111;\nok222;\nslot3;\n"
        );
    }

    #[test]
    fn apply_edits_with_verifier_handles_success_rollback_and_path_traversal() {
        let repo = TempDir::new("apply-edits");
        fs::write(repo.0.join("src/lib.rs"), ORIGINAL).unwrap();

        // 1. Failing verification rolls back byte-for-byte.
        let bad_edit = vec![FileEdit {
            repo: "demo".to_owned(),
            path: "src/lib.rs".to_owned(),
            kind: FileEditKind::ReplaceSpan,
            start_byte: 0,
            end_byte: 5,
            replacement: "BAD00".to_owned(),
            description: "inject bad marker".to_owned(),
        }];
        let mut verifier = MarkerVerifier::default();
        let rolled = apply_edits_with_verifier(&repo.0, "demo", &bad_edit, Some(&mut verifier));
        assert!(!rolled.is_ok());
        assert!(matches!(rolled.status, ApplyEditsStatus::RolledBack(_)));
        assert_eq!(rolled.to_json()["status"], "rolled-back");
        assert_eq!(rolled.to_json()["verified"], false);
        assert_eq!(
            fs::read_to_string(repo.0.join("src/lib.rs")).unwrap(),
            ORIGINAL
        );

        // 2. Path traversal fails untouched before any write.
        let traversal = vec![
            FileEdit {
                repo: "demo".to_owned(),
                path: "src/lib.rs".to_owned(),
                kind: FileEditKind::ReplaceSpan,
                start_byte: 0,
                end_byte: 5,
                replacement: "ok000".to_owned(),
                description: "valid edit".to_owned(),
            },
            FileEdit {
                repo: "demo".to_owned(),
                path: "../outside.rs".to_owned(),
                kind: FileEditKind::CreateOrAppendFile,
                start_byte: 0,
                end_byte: 0,
                replacement: "escaped\n".to_owned(),
                description: "escape".to_owned(),
            },
        ];
        let rejected = apply_edits_with_verifier(&repo.0, "demo", &traversal, None);
        assert!(!rejected.is_ok());
        assert!(matches!(rejected.status, ApplyEditsStatus::Failed(_)));
        assert_eq!(rejected.to_json()["status"], "failed");
        assert!(!repo.0.parent().unwrap().join("outside.rs").exists());
        assert_eq!(
            fs::read_to_string(repo.0.join("src/lib.rs")).unwrap(),
            ORIGINAL
        );

        // 3. Valid edit passes verification and updates disk.
        let good_edit = vec![FileEdit {
            repo: "demo".to_owned(),
            path: "src/lib.rs".to_owned(),
            kind: FileEditKind::ReplaceSpan,
            start_byte: 0,
            end_byte: 5,
            replacement: "ok000".to_owned(),
            description: "valid edit".to_owned(),
        }];
        let ok = apply_edits_with_verifier(&repo.0, "demo", &good_edit, Some(&mut verifier));
        assert!(ok.is_ok());
        assert_eq!(ok.status, ApplyEditsStatus::AppliedVerified);
        assert_eq!(
            ok.to_json(),
            serde_json::json!({
                "mode": "apply-edits",
                "repo": "demo",
                "files_touched": ["src/lib.rs"],
                "status": "applied",
                "verified": true,
                "error": null,
            })
        );
        assert_eq!(
            fs::read_to_string(repo.0.join("src/lib.rs")).unwrap(),
            "ok000;\nslot1;\nslot2;\nslot3;\n"
        );
    }

    #[test]
    fn verify_with_differential_proof_passes_equivalent_fails_buggy_and_restores_bytes() {
        let repo = TempDir::new("diff-proof-verify");
        fs::write(
            repo.0.join("Cargo.toml"),
            "[package]\nname = \"diff_proof_demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();

        // 1. Equivalent delegated rewrite passes and restores exact original bytes.
        let good_src = concat!(
            "pub fn canonical_is_lower_hex(s: &str) -> bool {\n",
            "    s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))\n",
            "}\n\n",
            "pub fn delegated_is_lower_hex(s: &str) -> bool {\n",
            "    canonical_is_lower_hex(s)\n",
            "}\n",
        );
        fs::write(repo.0.join("src/lib.rs"), good_src).unwrap();

        // Synthesize a real proof test via `vein_core::algo_equiv::find_algorithmic_equivalences`.
        let algo_sources = vec![
            (
                "repo-a".to_owned(),
                "src/a.rs".to_owned(),
                "pub fn delegated_is_lower_hex(s: &str) -> bool {\n    s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))\n}\n".to_owned(),
            ),
            (
                "repo-b".to_owned(),
                "src/b.rs".to_owned(),
                concat!(
                    "pub fn orig_is_lower_hex(s: &str) -> bool {\n",
                    "    for b in s.bytes() {\n",
                    "        if !(b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) {\n",
                    "            return false;\n",
                    "        }\n",
                    "    }\n",
                    "    true\n",
                    "}\n",
                )
                .to_owned(),
            ),
        ];
        let eq_matches = vein_core::algo_equiv::find_algorithmic_equivalences(&algo_sources, 3);
        let eq = eq_matches
            .iter()
            .find(|m| m.left_symbol == "delegated_is_lower_hex" && !m.syntactic_match)
            .expect("expected algorithmic equivalence match");
        let diff_test = eq
            .proof_test
            .as_deref()
            .expect("expected synthesized differential proof test");
        let test_mod_name = diff_test
            .split_whitespace()
            .skip_while(|tok| *tok != "mod")
            .nth(1)
            .expect("expected `mod <name>` in synthesized test");

        let pass = verify_with_differential_proof(&repo.0, "src/lib.rs", diff_test, test_mod_name);
        assert!(pass.is_ok(), "equivalent rewrite must pass proof: {pass:?}");
        assert_eq!(
            fs::read(repo.0.join("src/lib.rs")).unwrap(),
            good_src.as_bytes(),
            "target file must be byte-identical after passing proof run"
        );

        // 2. Subtly buggy delegated rewrite (accepts uppercase hex!) fails and STILL restores bytes.
        let buggy_src = concat!(
            "pub fn buggy_is_hex(s: &str) -> bool {\n",
            "    s.bytes().all(|b| b.is_ascii_hexdigit())\n",
            "}\n\n",
            "pub fn delegated_is_lower_hex(s: &str) -> bool {\n",
            "    buggy_is_hex(s)\n",
            "}\n",
        );
        fs::write(repo.0.join("src/lib.rs"), buggy_src).unwrap();

        let fail = verify_with_differential_proof(&repo.0, "src/lib.rs", diff_test, test_mod_name);
        assert!(fail.is_err(), "buggy rewrite must fail differential proof");
        assert_eq!(
            fs::read(repo.0.join("src/lib.rs")).unwrap(),
            buggy_src.as_bytes(),
            "target file must be byte-identical even after failing proof run"
        );

        // 3. Path traversal is rejected before touching disk.
        let traversal =
            verify_with_differential_proof(&repo.0, "../outside.rs", diff_test, test_mod_name);
        assert!(traversal.is_err());
    }

    #[test]
    fn lake_verify_commands_selects_single_file_lake_env_or_lake_build() {
        let dir = TempDir::new("lake-verify-cmds");
        // Without a lakefile: standalone `lean <file>` per touched Lean file.
        let standalone = lake_verify_commands(
            &dir.0,
            &["lean/A.lean".to_owned(), "lean/B.lean".to_owned()],
        );
        assert_eq!(
            standalone,
            vec![
                ("lean", vec!["lean/A.lean".to_owned()]),
                ("lean", vec!["lean/B.lean".to_owned()]),
            ]
        );

        // With `lakefile.toml`: single file -> `lake env lean <file>`, multi-file -> `lake build`.
        fs::write(dir.0.join("lakefile.toml"), "name = \"demo\"\n").unwrap();
        let single = lake_verify_commands(&dir.0, &["lean/A.lean".to_owned()]);
        assert_eq!(
            single,
            vec![(
                "lake",
                vec![
                    "env".to_owned(),
                    "lean".to_owned(),
                    "lean/A.lean".to_owned()
                ]
            )]
        );
        let multi = lake_verify_commands(
            &dir.0,
            &[
                "lean/Shared.lean".to_owned(),
                "lean/A.lean".to_owned(),
                "lean/B.lean".to_owned(),
            ],
        );
        assert_eq!(multi, vec![("lake", vec!["build".to_owned()])]);
    }

    #[test]
    fn vermilion_verify_commands_requires_init_and_builds_vrml_run_args() {
        let dir = TempDir::new("vermilion-verify-cmds");
        let missing = vermilion_verify_commands(&dir.0, &["verification/bounds.rs".to_owned()]);
        assert!(missing.is_err(), "uninitialized repo must fail closed");

        fs::create_dir_all(dir.0.join(".vermilion")).unwrap();
        fs::write(dir.0.join(".vermilion/home"), "/fake/vermilion\n").unwrap();
        let cmds = vermilion_verify_commands(
            &dir.0,
            &[
                "verification/bounds_proofs.rs".to_owned(),
                "README.md".to_owned(),
            ],
        )
        .expect("vermilion commands");
        assert_eq!(
            cmds,
            vec![vec![
                "run".to_owned(),
                "verification".to_owned(),
                "bounds_proofs.rs".to_owned(),
            ]]
        );
    }

    #[test]
    fn check_lean_proof_soundness_rejects_sorry_admit_axiom_and_ignores_comments_strings() {
        // 1. Clean proof passes for both newly created and modified files.
        let clean = concat!(
            "theorem add_zero (n : Nat) : n + 0 = n := by\n",
            "  -- sorry admit axiom in line comment\n",
            "  /- sorry in block comment /- nested admit -/ axiom -/\n",
            "  /-- doc comment with sorry and axiom -/\n",
            "  let msg := \"sorry admit \\\"axiom\\\"\"\n",
            "  let raw := r#\"sorry admit axiom\"#\n",
            "  let sorry_count := 0\n",
            "  let admitted := true\n",
            "  let my_axiom := 1\n",
            "  let sorry' := 2\n",
            "  let «sorry» := 3\n",
            "  omega\n",
        );
        assert!(check_lean_proof_soundness(None, clean).is_ok());
        assert!(check_lean_proof_soundness(Some("def x := 1\n"), clean).is_ok());

        // 2. Real `sorry`, `admit`, and `axiom` tokens are rejected with line info.
        let with_sorry = "theorem bad (n : Nat) : n = n + 1 := by\n  sorry\n";
        let err_sorry = check_lean_proof_soundness(None, with_sorry).unwrap_err();
        assert!(
            err_sorry.contains("`sorry` at line 2"),
            "unexpected sorry error: {err_sorry}"
        );

        let with_admit = "theorem bad : False := by\n  · admit\n";
        let err_admit = check_lean_proof_soundness(None, with_admit).unwrap_err();
        assert!(
            err_admit.contains("`admit` at line 2"),
            "unexpected admit error: {err_admit}"
        );

        let with_axiom = "axiom unsound_magic : False\n";
        let err_axiom = check_lean_proof_soundness(None, with_axiom).unwrap_err();
        assert!(
            err_axiom.contains("`axiom` at line 1"),
            "unexpected axiom error: {err_axiom}"
        );

        // 3. Real token after comment, string, or char literal `'"'` is still caught.
        let after_char_quote = "def q : Char := '\"'\ntheorem bad : False := by sorry\n";
        let err_char = check_lean_proof_soundness(None, after_char_quote).unwrap_err();
        assert!(err_char.contains("`sorry` at line 2"), "{err_char}");

        let after_block_comment = "theorem bad : False := by /- ok -/ admit\n";
        assert!(check_lean_proof_soundness(None, after_block_comment).is_err());

        // 4. Pre-existing unchanged `axiom` shifted by `import Shared` is allowed,
        //    but introducing a new `sorry` or moving `sorry` to a new line is rejected.
        let before = "axiom external_oracle : Prop\ntheorem t : True := by trivial\n";
        let shifted_ok =
            "import Shared\naxiom external_oracle : Prop\ntheorem t : True := by trivial\n";
        assert!(check_lean_proof_soundness(Some(before), shifted_ok).is_ok());

        let newly_unsound =
            "import Shared\naxiom external_oracle : Prop\ntheorem t : True := by sorry\n";
        let err_new = check_lean_proof_soundness(Some(before), newly_unsound).unwrap_err();
        assert!(err_new.contains("`sorry` at line 3"), "{err_new}");

        // Replacing one `sorry` line with a DIFFERENT `sorry` line is rejected.
        let before_moved = "theorem a : True := by sorry\ntheorem b : True := by trivial\n";
        let after_moved = "theorem a : True := by trivial\ntheorem b : True := by sorry\n";
        assert!(check_lean_proof_soundness(Some(before_moved), after_moved).is_err());

        // Uncommenting a commented-out `sorry` is rejected.
        let before_commented = "theorem a : True := by\n  -- sorry\n  trivial\n";
        let after_uncommented = "theorem a : True := by\n  sorry\n";
        assert!(check_lean_proof_soundness(Some(before_commented), after_uncommented).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn resolve_lean_tool_bin_falls_back_to_elan_bin_when_not_on_path() {
        let empty_path_dir = TempDir::new("empty-path");
        let fake_home = TempDir::new("elan-home");
        let elan_lake = fake_home.0.join(".elan/bin/lake");
        let elan_lean = fake_home.0.join(".elan/bin/lean");
        write_executable(&elan_lake, "#!/bin/sh\nexit 0\n");
        write_executable(&elan_lean, "#!/bin/sh\nexit 0\n");

        assert_eq!(
            resolve_lean_tool_bin_with_home(
                "lake",
                Some(&empty_path_dir.0.to_string_lossy()),
                Some(&fake_home.0),
            ),
            elan_lake
        );
        assert_eq!(
            resolve_lean_tool_bin_with_home(
                "lean",
                Some(&empty_path_dir.0.to_string_lossy()),
                Some(&fake_home.0),
            ),
            elan_lean
        );

        // When PATH already contains `lean`, PATH takes precedence over `$HOME/.elan/bin`.
        let path_lean = empty_path_dir.0.join("lean");
        write_executable(&path_lean, "#!/bin/sh\nexit 0\n");
        assert_eq!(
            resolve_lean_tool_bin_with_home(
                "lean",
                Some(&empty_path_dir.0.to_string_lossy()),
                Some(&fake_home.0),
            ),
            path_lean
        );
    }

    #[test]
    fn parse_lean_imports_and_local_dep_topo_order() {
        let dir = TempDir::new("lean-deps-topo");
        fs::create_dir_all(dir.0.join("lean/Core")).unwrap();
        fs::write(
            dir.0.join("lean/Core/Base.lean"),
            "namespace Base\ndef one : Nat := 1\nend Base\n",
        )
        .unwrap();
        fs::write(
            dir.0.join("lean/Shared.lean"),
            "-- header comment\nimport Core.Base\nimport Lean -- stdlib ignored\nnamespace VeinShared\ndef two : Nat := Base.one + 1\nend VeinShared\n",
        )
        .unwrap();
        fs::write(
            dir.0.join("lean/App.lean"),
            "/- block\n   comment -/\nimport Shared\ndef run : Nat := VeinShared.two\n",
        )
        .unwrap();

        let imports = parse_lean_imports(
            "-- top\n/- nested /- comment -/ -/\nimport Core.Base Shared -- trailing\n\ndef x := 1\nimport NotAnImport\n",
        );
        assert_eq!(imports, vec!["Core.Base", "Shared"]);

        let app_rel = "lean/App.lean".to_owned();
        let topo = collect_local_lean_deps_topo(&dir.0, &[&app_rel]);
        let rels: Vec<PathBuf> = topo.iter().map(|m| m.rel_lean_under_root.clone()).collect();
        assert_eq!(
            rels,
            vec![
                PathBuf::from("Core/Base.lean"),
                PathBuf::from("Shared.lean")
            ]
        );
    }

    #[test]
    fn lake_verifier_soundness_guard_bisects_and_rolls_back_only_unsound_lean_action() {
        let dir = TempDir::new("lean-soundness-bisect");
        fs::create_dir_all(dir.0.join("lean")).unwrap();
        let orig_good = "theorem good_a (n : Nat) : n + 0 = n := by omega\n";
        let orig_bad = "theorem bad_b (n : Nat) : n + 0 = n := by omega\n";
        fs::write(dir.0.join("lean/Good.lean"), orig_good).unwrap();
        fs::write(dir.0.join("lean/Bad.lean"), orig_bad).unwrap();

        // Only run full kernel check if real lean is available; otherwise verify soundness
        // rejection directly via check_touched_lean_soundness + rollback via LakeVerifier.
        let repo_roots = BTreeMap::from([("demo".to_owned(), dir.0.clone())]);
        let original_sources = BTreeMap::from([
            (
                ("demo".to_owned(), "lean/Good.lean".to_owned()),
                orig_good.to_owned(),
            ),
            (
                ("demo".to_owned(), "lean/Bad.lean".to_owned()),
                orig_bad.to_owned(),
            ),
        ]);

        let unsound_action = ExtractionAction {
            id: "unsound-1".to_owned(),
            kind: ExtractionActionKind::SameFileDelegate,
            canonical: unit(),
            duplicate: unit(),
            edits: vec![FileEdit {
                repo: "demo".to_owned(),
                path: "lean/Bad.lean".to_owned(),
                kind: FileEditKind::ReplaceSpan,
                start_byte: 0,
                end_byte: orig_bad.len(),
                replacement: "theorem bad_b (n : Nat) : n + 0 = n := by sorry\n".to_owned(),
                description: "introduce sorry".to_owned(),
            }],
            summary: "unsound proof".to_owned(),
            preview_diff: String::new(),
        };

        let ctx = ApplyCtx {
            repo_roots: &repo_roots,
            original_sources: &original_sources,
        };
        let mut verifier = LakeVerifier::new();
        let (outcomes, runs) = apply_actions(&[unsound_action], &ctx, Some(&mut verifier));
        assert_eq!(runs, 1);
        assert!(
            matches!(&outcomes[0].status, ActionStatus::RolledBack(err) if err.contains("soundness guard") && err.contains("sorry")),
            "expected soundness guard rollback, got {:?}",
            outcomes[0].status
        );
        assert_eq!(
            fs::read_to_string(dir.0.join("lean/Bad.lean")).unwrap(),
            orig_bad,
            "unsound edit must be rolled back byte-for-byte"
        );
    }
}
