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

fn vein_isolated_cmd(empty_env_dir: &Path) -> Command {
    let mut cmd = Command::new(vein_bin());
    cmd.env_remove("VEIN_DAEMON_SOCKET")
        .env_remove("VEIN_FLEET_INDEX")
        .env_remove("VEIN_VALENCE_CACHE")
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
    let status = Command::new("git")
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
        let out = Command::new(vein_bin())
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
        .args(["--no-fleet-index", "--json"])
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
    assert_eq!(stale_json["files_checked"], 1);

    // 2. Missing explicit --daemon-socket also falls back cleanly to in-process evaluation.
    let missing_sock = temp.path().join("does-not-exist.sock");
    let missing_out = vein_isolated_cmd(&env_dir)
        .args(["pre-commit", "--repo"])
        .arg(&repo)
        .arg("--daemon-socket")
        .arg(&missing_sock)
        .args(["--no-fleet-index", "--json"])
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
