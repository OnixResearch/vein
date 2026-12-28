use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

static TEST_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "vein-pre-commit-{prefix}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

struct ChildGuard(Option<Child>);

impl Drop for ChildGuard {
    fn drop(&mut self) {
        if let Some(mut child) = self.0.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

fn vein_bin() -> &'static str {
    env!("CARGO_BIN_EXE_vein")
}

fn strip_outer_git_env(cmd: &mut Command) -> &mut Command {
    cmd.env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env_remove("GIT_INDEX_FILE")
        .env_remove("GIT_COMMON_DIR")
        .env_remove("GIT_OBJECT_DIRECTORY")
        .env_remove("GIT_ALTERNATE_OBJECT_DIRECTORIES")
}

fn vein_isolated_cmd(empty_env_dir: &Path) -> Command {
    let mut cmd = Command::new(vein_bin());
    strip_outer_git_env(&mut cmd)
        .env_remove("VEIN_DAEMON_SOCKET")
        .env_remove("VEIN_FLEET_INDEX")
        .env_remove("VEIN_MNEME_GUARDS")
        .env_remove("VEIN_VALENCE_CACHE")
        .env_remove("LATTICE_PRE_COMMIT_FIX")
        .env("XDG_RUNTIME_DIR", empty_env_dir)
        .env("HOME", empty_env_dir);
    cmd
}

#[cfg(unix)]
fn send_unix_rpc(sock: &Path, req: &serde_json::Value) -> Result<serde_json::Value, String> {
    use std::os::unix::net::UnixStream;

    let mut stream = UnixStream::connect(sock).map_err(|e| format!("connect: {e}"))?;
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
    let mut line = serde_json::to_vec(req).map_err(|e| e.to_string())?;
    line.push(b'\n');
    stream
        .write_all(&line)
        .and_then(|()| stream.flush())
        .map_err(|e| format!("write: {e}"))?;
    let mut reader = BufReader::new(stream);
    let mut resp_line = String::new();
    reader
        .read_line(&mut resp_line)
        .map_err(|e| format!("read: {e}"))?;
    serde_json::from_str(&resp_line).map_err(|e| format!("parse `{resp_line}`: {e}"))
}

#[cfg(unix)]
fn wait_for_daemon_ready(sock: &Path) {
    let deadline = Instant::now() + Duration::from_secs(5);
    let ping = serde_json::json!({"op": "ping"});
    loop {
        if send_unix_rpc(sock, &ping).is_ok() {
            return;
        }
        assert!(
            Instant::now() < deadline,
            "timed out waiting for vein daemon socket {}",
            sock.display()
        );
        thread::sleep(Duration::from_millis(10));
    }
}

fn git(repo: &Path, args: &[&str]) {
    let mut cmd = Command::new("git");
    strip_outer_git_env(&mut cmd);
    let status = cmd
        .arg("-C")
        .arg(repo)
        .args(args)
        .env("GIT_AUTHOR_NAME", "Vein Test")
        .env("GIT_AUTHOR_EMAIL", "vein@example.com")
        .env("GIT_COMMITTER_NAME", "Vein Test")
        .env("GIT_COMMITTER_EMAIL", "vein@example.com")
        .status()
        .expect("git invocation");
    assert!(status.success(), "git {:?} failed", args);
}

#[test]
fn pre_commit_blocks_staged_effect_leak_and_ignores_unstaged_dirty_edits() {
    let temp = TempDir::new("effect-leak");
    let repo = temp.path();
    git(repo, &["init", "-q"]);

    let core_src = repo.join("crates/demo-core/src");
    fs::create_dir_all(&core_src).expect("mkdir");
    let lib_rs = core_src.join("lib.rs");

    // 1. Stage a clean pure function, then dirty the working tree with an effect leak.
    //    `vein pre-commit` must inspect the staged blob ONLY and PASS.
    fs::write(&lib_rs, "pub fn pure_add(a: u32, b: u32) -> u32 { a + b }\n").expect("write clean");
    git(repo, &["add", "crates/demo-core/src/lib.rs"]);
    fs::write(
        &lib_rs,
        "pub fn leaky_read(p: &str) -> String { std::fs::read_to_string(p).unwrap_or_default() }\n",
    )
    .expect("write unstaged dirty");

    let clean_out = vein_isolated_cmd(repo)
        .args(["pre-commit", "--repo"])
        .arg(repo)
        .args(["--no-fleet-index", "--json"])
        .output()
        .expect("run vein pre-commit clean");
    assert!(
        clean_out.status.success(),
        "clean staged blob must pass even when working tree is dirty: stdout={} stderr={}",
        String::from_utf8_lossy(&clean_out.stdout),
        String::from_utf8_lossy(&clean_out.stderr),
    );
    let clean_json: serde_json::Value =
        serde_json::from_slice(&clean_out.stdout).expect("valid json");
    assert_eq!(clean_json["status"], "pass");
    assert_eq!(clean_json["used_daemon"], false);
    assert_eq!(clean_json["files_checked"], 1);
    assert_eq!(clean_json["blocking_count"], 0);

    // 2. Now stage the effect leak in `*-core/src/` -> must BLOCK commit.
    git(repo, &["add", "crates/demo-core/src/lib.rs"]);
    let leak_out = vein_isolated_cmd(repo)
        .args(["pre-commit", "--repo"])
        .arg(repo)
        .args(["--no-fleet-index", "--json"])
        .output()
        .expect("run vein pre-commit leak");
    assert!(
        !leak_out.status.success(),
        "staged effect leak in *-core/src/ must block commit: stdout={} stderr={}",
        String::from_utf8_lossy(&leak_out.stdout),
        String::from_utf8_lossy(&leak_out.stderr),
    );
    let leak_json: serde_json::Value =
        serde_json::from_slice(&leak_out.stdout).expect("valid json");
    assert_eq!(leak_json["status"], "fail");
    assert!(
        leak_json["effect_leak_count"].as_u64().unwrap_or(0) >= 1,
        "expected >= 1 effect_leak_count, got {leak_json}"
    );
}

#[test]
fn pre_commit_install_honors_core_hooks_path_and_is_idempotent() {
    let temp = TempDir::new("install");
    let repo = temp.path();
    git(repo, &["init", "-q"]);
    git(repo, &["config", "core.hooksPath", ".githooks"]);

    let hooks_dir = repo.join(".githooks");
    fs::create_dir_all(&hooks_dir).expect("mkdir .githooks");
    let hook_file = hooks_dir.join("pre-commit");
    fs::write(
        &hook_file,
        "#!/bin/sh\nset -eu\n\nif [ -x ./xtask ]; then\n  exec ./xtask pre-commit\nfi\nexec cargo xtask pre-commit\n",
    )
    .expect("seed hook");

    for _ in 0..2 {
        let mut cmd = Command::new(vein_bin());
        let out = strip_outer_git_env(&mut cmd)
            .args(["pre-commit", "--repo"])
            .arg(repo)
            .args(["--install", "--json"])
            .output()
            .expect("run vein pre-commit --install");
        assert!(
            out.status.success(),
            "install failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let content = fs::read_to_string(&hook_file).expect("read installed hook");
    assert_eq!(
        content.matches("# BEGIN VEIN-PRE-COMMIT-HOOK").count(),
        1,
        "hook install must be idempotent:\n{content}"
    );
    assert!(
        !content.contains("/home/"),
        "portable installed hook must not embed /home/ paths:\n{content}"
    );
    let begin_pos = content.find("# BEGIN VEIN-PRE-COMMIT-HOOK").unwrap();
    let exec_if_pos = content.find("if [ -x ./xtask ]").unwrap();
    assert!(
        begin_pos < exec_if_pos,
        "vein pre-commit block must precede exec branch:\n{content}"
    );
}

#[cfg(unix)]
#[test]
fn pre_commit_auto_discovers_live_daemon_via_env_and_passes_under_50ms() {
    let temp = TempDir::new("daemon-env");
    let repo = temp.path().join("repo");
    let env_dir = temp.path().join("env");
    fs::create_dir_all(&repo).expect("mkdir repo");
    fs::create_dir_all(&env_dir).expect("mkdir env");
    git(&repo, &["init", "-q"]);

    let src_dir = repo.join("src");
    fs::create_dir_all(&src_dir).expect("mkdir src");
    fs::write(
        src_dir.join("lib.rs"),
        "pub fn clean_sum(a: u32, b: u32) -> u32 { a.wrapping_add(b) }\n",
    )
    .expect("write lib.rs");
    git(&repo, &["add", "src/lib.rs"]);

    let sock_path = temp.path().join("vein-live.sock");
    let child = vein_isolated_cmd(&env_dir)
        .args(["daemon", "--socket"])
        .arg(&sock_path)
        .spawn()
        .expect("spawn vein daemon");
    let mut daemon_guard = ChildGuard(Some(child));
    wait_for_daemon_ready(&sock_path);

    // Warm one request to eliminate any first-touch OS page-fault jitter, then assert <50ms.
    let json_out = vein_isolated_cmd(&env_dir)
        .env("VEIN_DAEMON_SOCKET", &sock_path)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .arg("--json")
        .output()
        .expect("run vein pre-commit with live daemon (json)");
    assert!(
        json_out.status.success(),
        "expected PASS via daemon: stdout={} stderr={}",
        String::from_utf8_lossy(&json_out.stdout),
        String::from_utf8_lossy(&json_out.stderr),
    );
    let report: serde_json::Value =
        serde_json::from_slice(&json_out.stdout).expect("valid pre-commit JSON");
    assert_eq!(report["status"], "pass");
    assert_eq!(report["used_daemon"], true, "expected used_daemon=true: {report:#}");
    assert_eq!(report["files_checked"], 1);
    let elapsed_ms = report["elapsed_ms"].as_u64().expect("elapsed_ms integer");
    assert!(
        elapsed_ms < 50,
        "expected daemon-backed pre-commit to finish in <50ms, got {elapsed_ms}ms: {report:#}"
    );

    // Text mode PASS line must mention `(daemon)`.
    let text_out = vein_isolated_cmd(&env_dir)
        .env("VEIN_DAEMON_SOCKET", &sock_path)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .output()
        .expect("run vein pre-commit with live daemon (text)");
    assert!(
        text_out.status.success(),
        "expected text PASS via daemon: stderr={}",
        String::from_utf8_lossy(&text_out.stderr),
    );
    let stdout_text = String::from_utf8_lossy(&text_out.stdout);
    assert!(
        stdout_text.contains("PASS") && stdout_text.contains("(daemon)"),
        "expected text PASS line to mention (daemon), got: {stdout_text}"
    );

    // Cleanly shut down daemon.
    let _ = send_unix_rpc(&sock_path, &serde_json::json!({"op": "shutdown"}));
    if let Some(mut c) = daemon_guard.0.take() {
        let _ = c.wait();
    }
}

#[cfg(unix)]
#[test]
fn pre_commit_falls_back_cleanly_when_daemon_socket_is_stale_or_missing() {
    use std::os::unix::net::UnixListener;

    let temp = TempDir::new("daemon-stale");
    let repo = temp.path().join("repo");
    let env_dir = temp.path().join("env");
    fs::create_dir_all(&repo).expect("mkdir repo");
    fs::create_dir_all(&env_dir).expect("mkdir env");
    git(&repo, &["init", "-q"]);

    let src_dir = repo.join("src");
    fs::create_dir_all(&src_dir).expect("mkdir src");
    fs::write(
        src_dir.join("lib.rs"),
        "pub fn pure_mul(a: u32, b: u32) -> u32 { a.wrapping_mul(b) }\n",
    )
    .expect("write lib.rs");
    git(&repo, &["add", "src/lib.rs"]);

    // 1. Real stale Unix socket left on disk after listener drops (exists() == true, connect refused).
    let stale_sock = temp.path().join("stale.sock");
    {
        let _listener = UnixListener::bind(&stale_sock).expect("bind stale socket");
    }
    assert!(stale_sock.exists(), "stale socket file must remain on disk");

    let stale_out = vein_isolated_cmd(&env_dir)
        .env("VEIN_DAEMON_SOCKET", &stale_sock)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .arg("--json")
        .output()
        .expect("run vein pre-commit against stale socket");
    assert!(
        stale_out.status.success(),
        "stale daemon socket must fall back cleanly to in-process evaluation: stdout={} stderr={}",
        String::from_utf8_lossy(&stale_out.stdout),
        String::from_utf8_lossy(&stale_out.stderr),
    );
    let stale_json: serde_json::Value =
        serde_json::from_slice(&stale_out.stdout).expect("valid json");
    assert_eq!(stale_json["status"], "pass");
    assert_eq!(stale_json["used_daemon"], false);
    assert_eq!(stale_json["daemon_files_checked"], 0);
    assert_eq!(stale_json["files_checked"], 1);

    // 2. Missing explicit --daemon-socket also falls back cleanly to in-process evaluation.
    let missing_sock = temp.path().join("does-not-exist.sock");
    let missing_out = vein_isolated_cmd(&env_dir)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .arg("--daemon-socket")
        .arg(&missing_sock)
        .arg("--json")
        .output()
        .expect("run vein pre-commit against missing socket");
    assert!(
        missing_out.status.success(),
        "missing daemon socket must fall back cleanly: stdout={} stderr={}",
        String::from_utf8_lossy(&missing_out.stdout),
        String::from_utf8_lossy(&missing_out.stderr),
    );
    let missing_json: serde_json::Value =
        serde_json::from_slice(&missing_out.stdout).expect("valid json");
    assert_eq!(missing_json["status"], "pass");
    assert_eq!(missing_json["used_daemon"], false);
    assert_eq!(missing_json["daemon_files_checked"], 0);
}

#[test]
fn pre_commit_fix_refuses_unstaged_edits_and_auto_heals_clean_weaker_drift() {
    let temp = TempDir::new("fix-mode");
    let repo = temp.path().join("repo");
    let env_dir = temp.path().join("env");
    fs::create_dir_all(repo.join("src")).expect("mkdir src");
    fs::create_dir_all(&env_dir).expect("mkdir env");
    git(&repo, &["init", "-q"]);

    fs::write(
        repo.join("Cargo.toml"),
        "[package]\nname = \"hex-precommit-demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("write Cargo.toml");

    // Canonical strict lowercase-hex validator.
    fs::write(
        repo.join("src/canonical.rs"),
        "pub fn is_blake3_hex(s: &str) -> bool {\n    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))\n}\n",
    )
    .expect("write canonical.rs");

    // Weaker validator accepting uppercase ASCII hex digits.
    let weaker_src = "pub fn is_blake3_hex(s: &str) -> bool {\n    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())\n}\n";
    let edited_path = repo.join("src/a_edited.rs");
    fs::write(&edited_path, weaker_src).expect("write a_edited.rs");
    git(&repo, &["add", "Cargo.toml", "src/canonical.rs", "src/a_edited.rs"]);

    // 1. Add unstaged working-tree edit -> `--fix` MUST refuse to overwrite working tree and BLOCK.
    let dirty_working_tree = format!("{weaker_src}// unstaged local edit must not be overwritten\n");
    fs::write(&edited_path, &dirty_working_tree).expect("write dirty working tree");

    let refused_out = vein_isolated_cmd(&env_dir)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .args(["--no-fleet-index", "--fix", "--json"])
        .output()
        .expect("run vein pre-commit --fix with unstaged edit");
    assert!(
        !refused_out.status.success(),
        "commit must stay blocked when --fix refuses unstaged file: stdout={} stderr={}",
        String::from_utf8_lossy(&refused_out.stdout),
        String::from_utf8_lossy(&refused_out.stderr),
    );
    let refused_json: serde_json::Value =
        serde_json::from_slice(&refused_out.stdout).expect("valid json");
    assert_eq!(refused_json["status"], "fail");
    assert_eq!(refused_json["weaker_drift_count"], 1, "{refused_json:#}");
    assert_eq!(refused_json["applied_fixes"], 0, "{refused_json:#}");
    let refusals = refused_json["fix_refusals"]
        .as_array()
        .expect("fix_refusals array");
    assert_eq!(refusals.len(), 1, "{refused_json:#}");
    assert_eq!(refusals[0]["rel_path"], "src/a_edited.rs");
    let stderr_text = String::from_utf8_lossy(&refused_out.stderr);
    assert!(
        stderr_text.contains("unstaged"),
        "expected clear unstaged diagnostic on stderr, got: {stderr_text}"
    );
    assert_eq!(
        fs::read_to_string(&edited_path).expect("read working tree"),
        dirty_working_tree,
        "--fix must not mutate a file with unstaged edits"
    );

    // 2. Restore working tree to match staged blob -> `--fix` auto-heals, re-stages, re-evaluates, and PASSES.
    fs::write(&edited_path, weaker_src).expect("restore clean working tree");
    let healed_out = vein_isolated_cmd(&env_dir)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .args(["--no-fleet-index", "--fix", "--json"])
        .output()
        .expect("run vein pre-commit --fix on clean file");
    assert!(
        healed_out.status.success(),
        "clean staged weaker-drift file should auto-heal and pass: stdout={} stderr={}",
        String::from_utf8_lossy(&healed_out.stdout),
        String::from_utf8_lossy(&healed_out.stderr),
    );
    let healed_json: serde_json::Value =
        serde_json::from_slice(&healed_out.stdout).expect("valid json");
    assert_eq!(healed_json["status"], "pass", "{healed_json:#}");
    assert_eq!(healed_json["weaker_drift_count"], 0, "{healed_json:#}");
    assert_eq!(healed_json["blocking_count"], 0, "{healed_json:#}");
    assert!(
        healed_json["applied_fixes"].as_u64().unwrap_or(0) >= 1,
        "expected >= 1 applied_fixes: {healed_json:#}"
    );
    assert_eq!(
        healed_json["fixed_files"],
        serde_json::json!(["src/a_edited.rs"])
    );

    let on_disk = fs::read_to_string(&edited_path).expect("read repaired disk file");
    assert!(
        on_disk.contains("is_ascii_uppercase"),
        "repaired file should contain lowercase-hex tightening: {on_disk}"
    );
    // Verify the repaired file was cleanly re-staged (`git diff --quiet` exits 0).
    git(&repo, &["diff", "--quiet", "--", "src/a_edited.rs"]);
}

#[test]
fn pre_commit_catches_renamed_drift_type_changes_and_skips_submodules() {
    let temp = TempDir::new("rename-typechange");
    let repo = temp.path().join("repo");
    let env_dir = temp.path().join("env");
    fs::create_dir_all(repo.join("src")).expect("mkdir src");
    fs::create_dir_all(repo.join("crates/demo-core/src")).expect("mkdir demo-core");
    fs::create_dir_all(&env_dir).expect("mkdir env");
    git(&repo, &["init", "-q"]);

    fs::write(
        repo.join("Cargo.toml"),
        "[package]\nname = \"rename-drift-demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("write Cargo.toml");
    fs::write(
        repo.join("src/canonical.rs"),
        "pub fn is_blake3_hex(s: &str) -> bool {\n    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))\n}\n",
    )
    .expect("write canonical.rs");
    let orig_src = "pub fn is_blake3_hex(s: &str) -> bool {\n    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())\n}\n";
    fs::write(repo.join("src/old_validator.rs"), orig_src).expect("write old_validator.rs");
    fs::write(
        repo.join("crates/demo-core/src/target.rs"),
        "pub fn ok() -> u32 { 1 }\n",
    )
    .expect("write target.rs");
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("target.rs", repo.join("crates/demo-core/src/linked.rs"))
            .expect("create symlink");
    }
    git(&repo, &["add", "."]);
    git(&repo, &["commit", "-q", "-m", "initial commit"]);

    let mut rev_cmd = Command::new("git");
    let head_sha = String::from_utf8(
        strip_outer_git_env(&mut rev_cmd)
            .arg("-C")
            .arg(&repo)
            .args(["rev-parse", "HEAD"])
            .output()
            .expect("rev-parse HEAD")
            .stdout,
    )
    .expect("utf8 sha")
    .trim()
    .to_owned();

    // 1. Pure `git mv` (100% rename -> git status `R100` under default rename detection) MUST be caught.
    git(&repo, &["mv", "src/old_validator.rs", "src/a_renamed.rs"]);
    // Also stage a gitlink submodule ending in `.rs` (mode 160000) to confirm it is skipped cleanly.
    let cacheinfo = format!("160000,{head_sha},vendor/submod.rs");
    git(&repo, &["update-index", "--add", "--cacheinfo", &cacheinfo]);

    let rename_out = vein_isolated_cmd(&env_dir)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .args(["--no-fleet-index", "--json"])
        .output()
        .expect("run vein pre-commit after git mv");
    assert!(
        !rename_out.status.success(),
        "renamed file with weaker drift must be caught and block commit: stdout={} stderr={}",
        String::from_utf8_lossy(&rename_out.stdout),
        String::from_utf8_lossy(&rename_out.stderr),
    );
    let rename_json: serde_json::Value =
        serde_json::from_slice(&rename_out.stdout).expect("valid json");
    assert_eq!(rename_json["status"], "fail", "{rename_json:#}");
    assert_eq!(rename_json["files_checked"], 1, "{rename_json:#}");
    assert!(
        rename_json["weaker_drift_count"].as_u64().unwrap_or(0) >= 1,
        "expected weaker_drift_count >= 1 on renamed file: {rename_json:#}"
    );

    // 2. Type-change (`T`): replace symlink in `*-core/src/` with a regular file containing an effect leak.
    #[cfg(unix)]
    {
        git(&repo, &["reset", "-q", "HEAD"]);
        let _ = fs::remove_file(repo.join("src/a_renamed.rs"));
        git(&repo, &["checkout", "--", "src/old_validator.rs"]);
        let linked = repo.join("crates/demo-core/src/linked.rs");
        fs::remove_file(&linked).expect("remove symlink");
        fs::write(
            &linked,
            "pub fn leaky(p: &str) -> String { std::fs::read_to_string(p).unwrap_or_default() }\n",
        )
        .expect("replace symlink with regular file");
        git(&repo, &["add", "crates/demo-core/src/linked.rs"]);

        let tc_out = vein_isolated_cmd(&env_dir)
            .args(["pre-commit", "--repo"])
            .arg(&repo)
            .args(["--no-fleet-index", "--json"])
            .output()
            .expect("run vein pre-commit after typechange");
        assert!(
            !tc_out.status.success(),
            "type-changed file with effect leak must block commit: stdout={} stderr={}",
            String::from_utf8_lossy(&tc_out.stdout),
            String::from_utf8_lossy(&tc_out.stderr),
        );
        let tc_json: serde_json::Value =
            serde_json::from_slice(&tc_out.stdout).expect("valid json");
        assert_eq!(tc_json["status"], "fail", "{tc_json:#}");
        assert!(
            tc_json["effect_leak_count"].as_u64().unwrap_or(0) >= 1,
            "expected effect_leak_count >= 1 on type-changed file: {tc_json:#}"
        );
    }
}

#[cfg(unix)]
#[test]
fn pre_commit_cache_overrides_disable_ambient_daemon_and_reject_explicit_socket() {
    let temp = TempDir::new("daemon-overrides");
    let repo = temp.path().join("repo");
    let env_dir = temp.path().join("env");
    fs::create_dir_all(repo.join("src")).expect("mkdir src");
    fs::create_dir_all(&env_dir).expect("mkdir env");
    git(&repo, &["init", "-q"]);
    fs::write(
        repo.join("src/lib.rs"),
        "pub fn pure_sub(a: u32, b: u32) -> u32 { a.wrapping_sub(b) }\n",
    )
    .expect("write lib.rs");
    git(&repo, &["add", "src/lib.rs"]);

    let sock_path = temp.path().join("vein-override.sock");
    let child = vein_isolated_cmd(&env_dir)
        .args(["daemon", "--socket"])
        .arg(&sock_path)
        .spawn()
        .expect("spawn vein daemon");
    let mut daemon_guard = ChildGuard(Some(child));
    wait_for_daemon_ready(&sock_path);

    // 1. `--no-fleet-index` disables ambient `VEIN_DAEMON_SOCKET` auto-discovery.
    let no_fleet_out = vein_isolated_cmd(&env_dir)
        .env("VEIN_DAEMON_SOCKET", &sock_path)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .args(["--no-fleet-index", "--json"])
        .output()
        .expect("run vein pre-commit with --no-fleet-index");
    assert!(
        no_fleet_out.status.success(),
        "expected PASS locally with --no-fleet-index: stdout={} stderr={}",
        String::from_utf8_lossy(&no_fleet_out.stdout),
        String::from_utf8_lossy(&no_fleet_out.stderr),
    );
    let no_fleet_json: serde_json::Value =
        serde_json::from_slice(&no_fleet_out.stdout).expect("valid json");
    assert_eq!(no_fleet_json["used_daemon"], false, "{no_fleet_json:#}");
    assert_eq!(no_fleet_json["daemon_files_checked"], 0, "{no_fleet_json:#}");

    // 2. Explicit `--fleet-index` also disables ambient `VEIN_DAEMON_SOCKET` auto-discovery.
    let fleet_path = temp.path().join("empty-fleet.json");
    fs::write(
        &fleet_path,
        r#"{"schema_version":1,"crates":[],"entries":[],"type_entries":[]}"#,
    )
    .expect("write fleet index");
    let fleet_out = vein_isolated_cmd(&env_dir)
        .env("VEIN_DAEMON_SOCKET", &sock_path)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .arg("--fleet-index")
        .arg(&fleet_path)
        .arg("--json")
        .output()
        .expect("run vein pre-commit with --fleet-index");
    assert!(
        fleet_out.status.success(),
        "expected PASS locally with --fleet-index: stdout={} stderr={}",
        String::from_utf8_lossy(&fleet_out.stdout),
        String::from_utf8_lossy(&fleet_out.stderr),
    );
    let fleet_json: serde_json::Value =
        serde_json::from_slice(&fleet_out.stdout).expect("valid json");
    assert_eq!(fleet_json["used_daemon"], false, "{fleet_json:#}");
    assert_eq!(fleet_json["daemon_files_checked"], 0, "{fleet_json:#}");

    // 3. Explicit `--daemon-socket` + `--no-fleet-index` MUST fail closed with a clear error.
    let conflict_out = vein_isolated_cmd(&env_dir)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .arg("--daemon-socket")
        .arg(&sock_path)
        .args(["--no-fleet-index", "--json"])
        .output()
        .expect("run vein pre-commit with conflicting flags");
    assert!(
        !conflict_out.status.success(),
        "explicit --daemon-socket + --no-fleet-index must fail closed"
    );
    let stderr = String::from_utf8_lossy(&conflict_out.stderr);
    assert!(
        stderr.contains("--daemon-socket") && stderr.contains("--no-fleet-index"),
        "expected clear conflict error on stderr, got: {stderr}"
    );

    let _ = send_unix_rpc(&sock_path, &serde_json::json!({"op": "shutdown"}));
    if let Some(mut c) = daemon_guard.0.take() {
        let _ = c.wait();
    }
}

#[cfg(unix)]
#[test]
fn pre_commit_stale_higher_precedence_socket_falls_through_to_live_lower_socket() {
    use std::os::unix::net::UnixListener;

    let temp = TempDir::new("daemon-fallthrough");
    let repo = temp.path().join("repo");
    let env_dir = temp.path().join("env");
    let xdg_dir = temp.path().join("xdg");
    fs::create_dir_all(repo.join("src")).expect("mkdir src");
    fs::create_dir_all(&env_dir).expect("mkdir env");
    fs::create_dir_all(&xdg_dir).expect("mkdir xdg");
    git(&repo, &["init", "-q"]);
    fs::write(
        repo.join("src/lib.rs"),
        "pub fn pure_xor(a: u32, b: u32) -> u32 { a ^ b }\n",
    )
    .expect("write lib.rs");
    git(&repo, &["add", "src/lib.rs"]);

    // Higher-precedence $VEIN_DAEMON_SOCKET is a stale Unix socket.
    let stale_sock = temp.path().join("stale-env.sock");
    {
        let _listener = UnixListener::bind(&stale_sock).expect("bind stale env sock");
    }

    // Lower-precedence $XDG_RUNTIME_DIR/vein-guardd.sock is a live resident daemon.
    let live_xdg_sock = xdg_dir.join("vein-guardd.sock");
    let child = vein_isolated_cmd(&env_dir)
        .args(["daemon", "--socket"])
        .arg(&live_xdg_sock)
        .spawn()
        .expect("spawn live xdg daemon");
    let mut daemon_guard = ChildGuard(Some(child));
    wait_for_daemon_ready(&live_xdg_sock);

    let out = vein_isolated_cmd(&env_dir)
        .env("VEIN_DAEMON_SOCKET", &stale_sock)
        .env("XDG_RUNTIME_DIR", &xdg_dir)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .arg("--json")
        .output()
        .expect("run vein pre-commit with stale env + live xdg socket");
    assert!(
        out.status.success(),
        "expected PASS via lower-precedence live daemon: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid json");
    assert_eq!(json["status"], "pass", "{json:#}");
    assert_eq!(json["used_daemon"], true, "{json:#}");
    assert_eq!(json["daemon_files_checked"], 1, "{json:#}");
    assert_eq!(json["files_checked"], 1, "{json:#}");

    let _ = send_unix_rpc(&live_xdg_sock, &serde_json::json!({"op": "shutdown"}));
    if let Some(mut c) = daemon_guard.0.take() {
        let _ = c.wait();
    }
}

#[cfg(unix)]
#[test]
fn pre_commit_fix_preserves_executable_mode_and_honors_lattice_fix_env() {
    use std::os::unix::fs::PermissionsExt;

    let temp = TempDir::new("fix-mode-perms");
    let repo = temp.path().join("repo");
    let env_dir = temp.path().join("env");
    fs::create_dir_all(repo.join("src")).expect("mkdir src");
    fs::create_dir_all(&env_dir).expect("mkdir env");
    git(&repo, &["init", "-q"]);

    fs::write(
        repo.join("Cargo.toml"),
        "[package]\nname = \"perms-demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("write Cargo.toml");
    fs::write(
        repo.join("src/canonical.rs"),
        "pub fn is_blake3_hex(s: &str) -> bool {\n    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))\n}\n",
    )
    .expect("write canonical.rs");

    let weaker_src = "pub fn is_blake3_hex(s: &str) -> bool {\n    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())\n}\n";
    let exec_rs = repo.join("src/a_exec.rs");
    fs::write(&exec_rs, weaker_src).expect("write a_exec.rs");
    fs::set_permissions(&exec_rs, fs::Permissions::from_mode(0o755)).expect("chmod 0755");
    git(&repo, &["add", "Cargo.toml", "src/canonical.rs", "src/a_exec.rs"]);

    // 1. LATTICE_PRE_COMMIT_FIX=0 opts out even when `--fix` is passed.
    let opt_out = vein_isolated_cmd(&env_dir)
        .env("LATTICE_PRE_COMMIT_FIX", "0")
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .args(["--no-fleet-index", "--fix", "--json"])
        .output()
        .expect("run with LATTICE_PRE_COMMIT_FIX=0");
    assert!(
        !opt_out.status.success(),
        "LATTICE_PRE_COMMIT_FIX=0 must opt out of auto-fix"
    );
    assert_eq!(
        fs::read_to_string(&exec_rs).expect("read unmodified"),
        weaker_src
    );

    // 2. LATTICE_PRE_COMMIT_FIX=1 enables auto-fix without `--fix`, preserving 0755 mode.
    let env_fix = vein_isolated_cmd(&env_dir)
        .env("LATTICE_PRE_COMMIT_FIX", "1")
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .args(["--no-fleet-index", "--json"])
        .output()
        .expect("run with LATTICE_PRE_COMMIT_FIX=1");
    assert!(
        env_fix.status.success(),
        "LATTICE_PRE_COMMIT_FIX=1 should auto-heal and pass: stdout={} stderr={}",
        String::from_utf8_lossy(&env_fix.stdout),
        String::from_utf8_lossy(&env_fix.stderr),
    );
    let fix_json: serde_json::Value =
        serde_json::from_slice(&env_fix.stdout).expect("valid json");
    assert_eq!(fix_json["status"], "pass", "{fix_json:#}");
    assert!(
        fix_json["applied_fixes"].as_u64().unwrap_or(0) >= 1,
        "expected applied_fixes >= 1: {fix_json:#}"
    );

    let mode = fs::metadata(&exec_rs)
        .expect("stat repaired file")
        .permissions()
        .mode()
        & 0o777;
    assert_eq!(
        mode, 0o755,
        "auto-fix must preserve executable 0755 file mode, got {mode:#o}"
    );
    let mut stage_cmd = Command::new("git");
    let stage_out = strip_outer_git_env(&mut stage_cmd)
        .arg("-C")
        .arg(&repo)
        .args(["ls-files", "--stage", "--", "src/a_exec.rs"])
        .output()
        .expect("git ls-files --stage");
    let stage_line = String::from_utf8_lossy(&stage_out.stdout);
    assert!(
        stage_line.starts_with("100755 "),
        "re-staged index entry must preserve 100755 mode, got: {stage_line}"
    );
}

#[test]
fn pre_commit_auto_discovers_ambient_mneme_guards_and_honors_override_flags() {
    let temp = TempDir::new("mneme-guards-e2e");
    let repo = temp.path().join("repo");
    let env_dir = temp.path().join("env");
    fs::create_dir_all(repo.join("src")).expect("mkdir src");
    fs::create_dir_all(env_dir.join(".cache/vein")).expect("mkdir .cache/vein");
    git(&repo, &["init", "-q"]);

    fs::write(
        repo.join("src/runner.rs"),
        "pub fn exec_cmd() { let _ = unsafe_shell_exec(\"ls\"); }\n",
    )
    .expect("write runner.rs");
    git(&repo, &["add", "src/runner.rs"]);

    // 1. Ambient ~/.cache/vein/mneme-compiled-guards.json with blocking `error` rule.
    let ambient_guards = env_dir.join(".cache/vein/mneme-compiled-guards.json");
    fs::write(
        &ambient_guards,
        serde_json::json!({
            "schema": "mneme-compiled-guards.v1",
            "compiled_blake3": "abcd",
            "source_playbook_entries": 1,
            "rules": [{
                "rule_id": "ban.unsafe_shell_exec",
                "rule_blake3": "1234",
                "kind": "forbidden_call_pattern",
                "match_pattern": "unsafe_shell_exec(",
                "scope_glob": "src/**/*.rs",
                "replacement_hint": "Use SafeExecutable::spawn instead of unsafe_shell_exec",
                "severity": "error",
                "rationale": "Prevent arbitrary command execution"
            }]
        })
        .to_string(),
    )
    .expect("write ambient mneme guards");

    let blocked = vein_isolated_cmd(&env_dir)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .args(["--no-fleet-index", "--json"])
        .output()
        .expect("run pre-commit with ambient mneme guards");
    assert!(
        !blocked.status.success(),
        "ambient error mneme guard must block commit: stdout={} stderr={}",
        String::from_utf8_lossy(&blocked.stdout),
        String::from_utf8_lossy(&blocked.stderr),
    );
    let blocked_json: serde_json::Value =
        serde_json::from_slice(&blocked.stdout).expect("valid json");
    assert_eq!(blocked_json["status"], "fail", "{blocked_json:#}");
    assert_eq!(blocked_json["mneme_guard_count"], 1, "{blocked_json:#}");
    assert_eq!(blocked_json["blocking_count"], 1, "{blocked_json:#}");
    let remediation = blocked_json["remediation"]
        .as_array()
        .expect("top-level remediation array");
    assert_eq!(remediation.len(), 1, "{blocked_json:#}");
    assert_eq!(remediation[0]["kind"], "mneme-guard");
    assert_eq!(remediation[0]["symbol"], "ban.unsafe_shell_exec");
    assert_eq!(remediation[0]["blocking"], true);
    assert_eq!(remediation[0]["auto_fixable"], false);
    assert!(remediation[0].get("fix_command").is_none());
    assert!(
        remediation[0]["action"]
            .as_str()
            .unwrap_or_default()
            .contains("SafeExecutable::spawn"),
        "expected replacement_hint in remediation action: {remediation:?}"
    );

    // 2. `--no-mneme-guards` disables ambient discovery and PASSES with no remediation key.
    let bypassed = vein_isolated_cmd(&env_dir)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .args(["--no-fleet-index", "--no-mneme-guards", "--json"])
        .output()
        .expect("run pre-commit with --no-mneme-guards");
    assert!(
        bypassed.status.success(),
        "--no-mneme-guards should bypass ambient guard: stdout={} stderr={}",
        String::from_utf8_lossy(&bypassed.stdout),
        String::from_utf8_lossy(&bypassed.stderr),
    );
    let bypassed_json: serde_json::Value =
        serde_json::from_slice(&bypassed.stdout).expect("valid json");
    assert_eq!(bypassed_json["status"], "pass", "{bypassed_json:#}");
    assert_eq!(bypassed_json["mneme_guard_count"], 0, "{bypassed_json:#}");
    assert!(
        bypassed_json.get("remediation").is_none(),
        "passing report with zero findings must omit remediation: {bypassed_json:#}"
    );

    // 3. Explicit `--mneme-guards` with warning-only rule reports advisory finding without blocking.
    let warn_guards = temp.path().join("warn-guards.json");
    fs::write(
        &warn_guards,
        serde_json::json!({
            "schema": "mneme-compiled-guards.v1",
            "compiled_blake3": "ef01",
            "source_playbook_entries": 1,
            "rules": [{
                "rule_id": "warn.unsafe_shell_exec",
                "rule_blake3": "5678",
                "kind": "forbidden_call_pattern",
                "match_pattern": "unsafe_shell_exec(",
                "replacement_hint": "Prefer typed SafeExecutable",
                "severity": "warning",
                "rationale": "Advisory shell check"
            }]
        })
        .to_string(),
    )
    .expect("write warn guards");

    let warned = vein_isolated_cmd(&env_dir)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .arg("--no-fleet-index")
        .arg("--mneme-guards")
        .arg(&warn_guards)
        .arg("--json")
        .output()
        .expect("run pre-commit with warning --mneme-guards");
    assert!(
        warned.status.success(),
        "warning-only mneme guard must not block commit: stdout={} stderr={}",
        String::from_utf8_lossy(&warned.stdout),
        String::from_utf8_lossy(&warned.stderr),
    );
    let warned_json: serde_json::Value =
        serde_json::from_slice(&warned.stdout).expect("valid json");
    assert_eq!(warned_json["status"], "pass", "{warned_json:#}");
    assert_eq!(warned_json["mneme_guard_count"], 1, "{warned_json:#}");
    assert_eq!(warned_json["blocking_count"], 0, "{warned_json:#}");
    assert_eq!(warned_json["remediation"][0]["blocking"], false);
}

#[test]
fn pre_commit_emits_structured_remediation_hints_for_auto_fixable_and_manual_findings() {
    let temp = TempDir::new("remediation-hints");
    let repo = temp.path().join("repo");
    let env_dir = temp.path().join("env");
    fs::create_dir_all(repo.join("src")).expect("mkdir src");
    fs::create_dir_all(repo.join("crates/demo-core/src")).expect("mkdir demo-core");
    fs::create_dir_all(&env_dir).expect("mkdir env");
    git(&repo, &["init", "-q"]);

    fs::write(
        repo.join("Cargo.toml"),
        "[package]\nname = \"remediation-demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("write Cargo.toml");
    fs::write(
        repo.join("src/canonical.rs"),
        "pub fn is_blake3_hex(s: &str) -> bool {\n    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))\n}\n",
    )
    .expect("write canonical.rs");
    fs::write(
        repo.join("src/a_weaker.rs"),
        "pub fn is_blake3_hex(s: &str) -> bool {\n    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())\n}\n",
    )
    .expect("write a_weaker.rs");
    fs::write(
        repo.join("crates/demo-core/src/lib.rs"),
        "pub fn leaky_read(p: &str) -> String { std::fs::read_to_string(p).unwrap_or_default() }\n",
    )
    .expect("write demo-core lib.rs");
    git(
        &repo,
        &[
            "add",
            "Cargo.toml",
            "src/canonical.rs",
            "src/a_weaker.rs",
            "crates/demo-core/src/lib.rs",
        ],
    );

    let out = vein_isolated_cmd(&env_dir)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .args(["--no-fleet-index", "--no-mneme-guards", "--json"])
        .output()
        .expect("run pre-commit with mixed findings");
    assert!(
        !out.status.success(),
        "mixed weaker-drift and effect-leak findings must block commit"
    );
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid json");
    assert_eq!(json["status"], "fail", "{json:#}");
    let remediation = json["remediation"]
        .as_array()
        .expect("non-empty remediation array");
    assert!(remediation.len() >= 2, "expected >= 2 remediation hints: {json:#}");

    let drift_hint = remediation
        .iter()
        .find(|h| h["kind"] == "weaker-drift")
        .expect("weaker-drift remediation hint");
    assert_eq!(drift_hint["auto_fixable"], true, "{drift_hint:#}");
    assert_eq!(
        drift_hint["fix_command"], "vein pre-commit --fix",
        "{drift_hint:#}"
    );
    assert_eq!(drift_hint["blocking"], true, "{drift_hint:#}");

    let leak_hint = remediation
        .iter()
        .find(|h| h["kind"] == "effect-leak")
        .expect("effect-leak remediation hint");
    assert_eq!(leak_hint["auto_fixable"], false, "{leak_hint:#}");
    assert!(leak_hint.get("fix_command").is_none(), "{leak_hint:#}");
    assert_eq!(leak_hint["blocking"], true, "{leak_hint:#}");

    // Verify per-finding enrichment inside `files[].findings[]` matches top-level hints.
    let files = json["files"].as_array().expect("files array");
    let weaker_file = files
        .iter()
        .find(|f| f["rel_path"] == "src/a_weaker.rs")
        .expect("src/a_weaker.rs entry");
    assert_eq!(weaker_file["findings"][0]["auto_fixable"], true);
    assert_eq!(
        weaker_file["findings"][0]["fix_command"],
        "vein pre-commit --fix"
    );
    let leak_file = files
        .iter()
        .find(|f| f["rel_path"] == "crates/demo-core/src/lib.rs")
        .expect("demo-core entry");
    assert_eq!(leak_file["findings"][0]["auto_fixable"], false);
    assert!(leak_file["findings"][0].get("fix_command").is_none());
}

#[test]
fn pre_commit_fails_closed_on_missing_env_mneme_guards_and_daemon_conflict() {
    let temp = TempDir::new("env-mneme-fail-closed");
    let repo = temp.path().join("repo");
    let env_dir = temp.path().join("env");
    fs::create_dir_all(repo.join("src")).expect("mkdir src");
    fs::create_dir_all(env_dir.join(".cache/vein")).expect("mkdir .cache/vein");
    git(&repo, &["init", "-q"]);

    fs::write(
        repo.join("src/clean.rs"),
        "pub fn add(a: u32, b: u32) -> u32 { a.wrapping_add(b) }\n",
    )
    .expect("write clean.rs");
    git(&repo, &["add", "src/clean.rs"]);

    // Seed a valid ambient pack so a buggy fallthrough would silently succeed.
    fs::write(
        env_dir.join(".cache/vein/mneme-compiled-guards.json"),
        serde_json::json!({
            "schema": "mneme-compiled-guards.v1",
            "compiled_blake3": "0000",
            "source_playbook_entries": 0,
            "rules": []
        })
        .to_string(),
    )
    .expect("write ambient pack");

    let missing_pack = temp.path().join("does-not-exist-guards.json");

    // 1. VEIN_MNEME_GUARDS pointing to a nonexistent file MUST fail closed instead of falling back to ambient.
    let missing_out = vein_isolated_cmd(&env_dir)
        .env("VEIN_MNEME_GUARDS", &missing_pack)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .args(["--no-fleet-index", "--json"])
        .output()
        .expect("run pre-commit with missing VEIN_MNEME_GUARDS");
    assert!(
        !missing_out.status.success(),
        "missing VEIN_MNEME_GUARDS must fail closed: stdout={} stderr={}",
        String::from_utf8_lossy(&missing_out.stdout),
        String::from_utf8_lossy(&missing_out.stderr),
    );
    let missing_stderr = String::from_utf8_lossy(&missing_out.stderr);
    assert!(
        missing_stderr.contains("VEIN_MNEME_GUARDS"),
        "expected VEIN_MNEME_GUARDS in error output, got: {missing_stderr}"
    );

    // 2. Non-empty VEIN_MNEME_GUARDS combined with explicit --daemon-socket MUST fail closed.
    let sock_path = temp.path().join("explicit.sock");
    let conflict_out = vein_isolated_cmd(&env_dir)
        .env("VEIN_MNEME_GUARDS", &missing_pack)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .arg("--daemon-socket")
        .arg(&sock_path)
        .arg("--json")
        .output()
        .expect("run pre-commit with --daemon-socket and VEIN_MNEME_GUARDS");
    assert!(
        !conflict_out.status.success(),
        "explicit --daemon-socket + VEIN_MNEME_GUARDS must fail closed"
    );
    let conflict_stderr = String::from_utf8_lossy(&conflict_out.stderr);
    assert!(
        conflict_stderr.contains("--daemon-socket") && conflict_stderr.contains("VEIN_MNEME_GUARDS"),
        "expected conflict diagnostic naming --daemon-socket and VEIN_MNEME_GUARDS, got: {conflict_stderr}"
    );
}

#[cfg(unix)]
#[test]
fn guard_cli_matches_daemon_on_ambient_mneme_guards_and_honors_override_flags() {
    let temp = TempDir::new("guard-mneme-parity");
    let repo = temp.path().join("repo");
    let env_dir = temp.path().join("env");
    fs::create_dir_all(repo.join("src")).expect("mkdir src");
    fs::create_dir_all(env_dir.join(".cache/vein")).expect("mkdir .cache/vein");
    git(&repo, &["init", "-q"]);

    let target_file = repo.join("src/exec.rs");
    fs::write(
        &target_file,
        "pub fn run() { let _ = legacy_exec_call(\"id\"); }\n",
    )
    .expect("write exec.rs");

    let ambient_guards = env_dir.join(".cache/vein/mneme-compiled-guards.json");
    fs::write(
        &ambient_guards,
        serde_json::json!({
            "schema": "mneme-compiled-guards.v1",
            "compiled_blake3": "aaaa",
            "source_playbook_entries": 1,
            "rules": [{
                "rule_id": "ban.legacy_exec_call",
                "rule_blake3": "9999",
                "kind": "forbidden_call_pattern",
                "match_pattern": "legacy_exec_call(",
                "scope_glob": "src/**/*.rs",
                "replacement_hint": "Use SafeExecutable",
                "severity": "error",
                "rationale": "Disallow legacy_exec_call"
            }]
        })
        .to_string(),
    )
    .expect("write ambient mneme guards");

    // 1. Local `vein guard` auto-discovers ambient ~/.cache/vein/mneme-compiled-guards.json.
    let local_out = vein_isolated_cmd(&env_dir)
        .args(["guard"])
        .arg(&target_file)
        .args(["--repo"])
        .arg(&repo)
        .arg("--json")
        .output()
        .expect("run local vein guard");
    assert!(
        local_out.status.success(),
        "local vein guard failed: stderr={}",
        String::from_utf8_lossy(&local_out.stderr)
    );
    let local_json: serde_json::Value =
        serde_json::from_slice(&local_out.stdout).expect("valid local guard json");
    assert_eq!(local_json["mneme_guard_count"], 1, "{local_json:#}");
    assert_eq!(
        local_json["findings"][0]["mneme_rule_id"],
        "ban.legacy_exec_call"
    );

    // 2. Resident `vein daemon` returns the exact same mneme_guard_count and rule_id.
    let sock_path = temp.path().join("guard-parity.sock");
    let child = vein_isolated_cmd(&env_dir)
        .args(["daemon", "--socket"])
        .arg(&sock_path)
        .spawn()
        .expect("spawn vein daemon");
    let mut daemon_guard = ChildGuard(Some(child));
    wait_for_daemon_ready(&sock_path);

    let daemon_out = vein_isolated_cmd(&env_dir)
        .args(["guard"])
        .arg(&target_file)
        .args(["--repo"])
        .arg(&repo)
        .args(["--daemon-socket"])
        .arg(&sock_path)
        .arg("--json")
        .output()
        .expect("run daemon vein guard");
    assert!(
        daemon_out.status.success(),
        "daemon vein guard failed: stderr={}",
        String::from_utf8_lossy(&daemon_out.stderr)
    );
    let daemon_json: serde_json::Value =
        serde_json::from_slice(&daemon_out.stdout).expect("valid daemon guard json");
    assert_eq!(
        daemon_json["mneme_guard_count"], local_json["mneme_guard_count"],
        "local and daemon vein guard must agree: local={local_json:#} daemon={daemon_json:#}"
    );
    assert_eq!(
        daemon_json["findings"][0]["mneme_rule_id"],
        local_json["findings"][0]["mneme_rule_id"]
    );

    // 3. `--no-mneme-guards` disables ambient discovery cleanly.
    let no_guards_out = vein_isolated_cmd(&env_dir)
        .args(["guard"])
        .arg(&target_file)
        .args(["--repo"])
        .arg(&repo)
        .args(["--no-mneme-guards", "--json"])
        .output()
        .expect("run vein guard --no-mneme-guards");
    assert!(no_guards_out.status.success());
    let no_guards_json: serde_json::Value =
        serde_json::from_slice(&no_guards_out.stdout).expect("valid json");
    assert_eq!(no_guards_json["mneme_guard_count"], 0, "{no_guards_json:#}");

    // 4. Explicit `--mneme-guards` overrides ambient pack; missing VEIN_MNEME_GUARDS fails closed.
    let custom_guards = temp.path().join("custom-guards.json");
    fs::write(
        &custom_guards,
        serde_json::json!({
            "schema": "mneme-compiled-guards.v1",
            "compiled_blake3": "bbbb",
            "source_playbook_entries": 1,
            "rules": [{
                "rule_id": "custom.rule",
                "rule_blake3": "7777",
                "kind": "forbidden_call_pattern",
                "match_pattern": "legacy_exec_call(",
                "severity": "warning",
                "rationale": "Custom pack override"
            }]
        })
        .to_string(),
    )
    .expect("write custom guards");
    let custom_out = vein_isolated_cmd(&env_dir)
        .args(["guard"])
        .arg(&target_file)
        .args(["--repo"])
        .arg(&repo)
        .args(["--mneme-guards"])
        .arg(&custom_guards)
        .arg("--json")
        .output()
        .expect("run vein guard --mneme-guards");
    assert!(custom_out.status.success());
    let custom_json: serde_json::Value =
        serde_json::from_slice(&custom_out.stdout).expect("valid json");
    assert_eq!(custom_json["mneme_guard_count"], 1, "{custom_json:#}");
    assert_eq!(custom_json["findings"][0]["mneme_rule_id"], "custom.rule");

    let missing_env = temp.path().join("nonexistent-env-guards.json");
    let missing_guard_out = vein_isolated_cmd(&env_dir)
        .env("VEIN_MNEME_GUARDS", &missing_env)
        .args(["guard"])
        .arg(&target_file)
        .args(["--repo"])
        .arg(&repo)
        .arg("--json")
        .output()
        .expect("run vein guard with missing VEIN_MNEME_GUARDS");
    assert!(
        !missing_guard_out.status.success(),
        "vein guard must fail closed when VEIN_MNEME_GUARDS points to nonexistent file"
    );

    let _ = send_unix_rpc(&sock_path, &serde_json::json!({"op": "shutdown"}));
    if let Some(mut c) = daemon_guard.0.take() {
        let _ = c.wait();
    }
}
