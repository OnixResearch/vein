use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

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

fn vein_bin() -> &'static str {
    env!("CARGO_BIN_EXE_vein")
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

    let clean_out = Command::new(vein_bin())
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
    assert_eq!(clean_json["files_checked"], 1);
    assert_eq!(clean_json["blocking_count"], 0);

    // 2. Now stage the effect leak in `*-core/src/` -> must BLOCK commit.
    git(repo, &["add", "crates/demo-core/src/lib.rs"]);
    let leak_out = Command::new(vein_bin())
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
