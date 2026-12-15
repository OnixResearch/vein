//! Wave 37 real end-to-end CLI + real-compiler (`rustc` / `cargo check`) + real-Lean-4-kernel
//! dogfood regression tests.
//!
//! Unlike unit tests that construct synthetic intermediate findings, every test in this file
//! invokes the compiled `vein` binary end-to-end against real temporary repositories and verifies
//! the resulting code with the real Lean 4 kernel and real Rust/Nickel toolchains:
//!
//! 1. `--find-semantic-drift --fix-semantic-drift --apply` on an asymmetric non-empty guard
//!    (`!s.is_empty()` + `s.len() >= 1` vs unconstrained `s.bytes().all(...)`) -> real Lean 4
//!    verification -> compile repaired Rust with `rustc --edition 2024 --crate-type lib
//!    --emit=metadata -D warnings` -> Pass 2 `--find-semantic-drift --fail-on-weaker-drift`
//!    exits 0.
//! 2. `--consolidate-algo-equiv --apply` on a real Cargo workspace with a `const fn` and a
//!    non-`const fn` equivalent helper plus a `const` call site (`const X: u8 = hex_nibble(b'a');`)
//!    -> real Lean 4 proof verification -> real `cargo check --workspace --all-targets` proving
//!    zero `E0015` errors and zero warnings.
//! 3. `--check-rust-nickel-drift --fix-rust-nickel-drift --apply` on multi-branch `||` hex
//!    (`[0-9a-fA-F]`), `m%"..."%` multiline regex, and `strip_prefix().unwrap_or()` -> real
//!    Lean 4 verification -> `nickel typecheck` (when `nickel` is on `PATH`) -> Pass 2
//!    `--check-rust-nickel-drift --fail-on-weaker-rust-nickel-drift` exits 0.
//! 4. `--diff-base HEAD` on a real git repo covering BOTH default structural scan AND
//!    `--consolidate-algo-equiv` (untouched clones filtered out, touched clones included,
//!    non-git directory exits non-zero).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("vein-w37-e2e-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn put(&self, rel: &str, body: &str) -> PathBuf {
        let p = self.0.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(&p, body).unwrap();
        p
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn vein_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_vein"))
}

fn find_real_lean_binary() -> Option<PathBuf> {
    if let Some(home) = std::env::var_os("HOME") {
        let elan_lean = PathBuf::from(home).join(".elan/bin/lean");
        if elan_lean.is_file() {
            return Some(elan_lean);
        }
    }
    find_binary_on_path("lean")
}

fn find_binary_on_path(name: &str) -> Option<PathBuf> {
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let candidate = dir.join(name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn run_git(dir: &Path, args: &[&str]) {
    let out = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(args)
        .output()
        .expect("run git");
    assert!(
        out.status.success(),
        "git {args:?} failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn wave37_e2e_semantic_drift_non_empty_guard_repair_compiles_with_rustc() {
    let _lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 37 E2E test");
    let scratch = ScratchDir::new("semantic-drift-non-empty");
    let repo = scratch.0.join("id_repo");
    fs::create_dir_all(repo.join("src")).unwrap();

    fs::write(
        repo.join("src/strict.rs"),
        concat!(
            "pub fn is_stable_id_a(s: &str) -> bool {\n",
            "    !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')\n",
            "}\n\n",
            "pub fn is_stable_id_b(v: &str) -> bool {\n",
            "    v.len() >= 1 && v.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')\n",
            "}\n",
        ),
    )
    .unwrap();
    let weak_rs = repo.join("src/weak.rs");
    fs::write(
        &weak_rs,
        concat!(
            "pub fn is_stable_id_weak(s: &str) -> bool {\n",
            "    s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')\n",
            "}\n",
        ),
    )
    .unwrap();

    // Pass 1: real CLI semantic drift detection + Lean-4-verified auto-repair apply.
    let pass1 = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--find-semantic-drift",
            "--fix-semantic-drift",
            "--apply",
            "--json",
        ])
        .arg(&repo)
        .output()
        .expect("run vein --find-semantic-drift --fix-semantic-drift --apply");
    let p1_stdout = String::from_utf8_lossy(&pass1.stdout);
    let p1_stderr = String::from_utf8_lossy(&pass1.stderr);
    assert!(
        pass1.status.success(),
        "Pass 1 --fix-semantic-drift --apply failed:\nstdout:\n{p1_stdout}\nstderr:\n{p1_stderr}"
    );
    let p1_json: Value = serde_json::from_str(&p1_stdout).expect("valid Pass 1 JSON");
    assert_eq!(p1_json["applied"], Value::Bool(true), "{p1_json:#}");
    assert_eq!(
        p1_json["planned_repairs"].as_array().map(Vec::len),
        Some(1),
        "expected exactly 1 Lean-verified repair: {p1_json:#}"
    );

    let repaired_src = fs::read_to_string(&weak_rs).unwrap();
    assert!(
        repaired_src.contains("!s.is_empty() && s.bytes().all("),
        "repaired weak.rs must include non-empty guard without redundant outer parens:\n{repaired_src}"
    );

    // Compile the repaired Rust file with real rustc (edition 2024, -D warnings).
    let rmeta_out = scratch.0.join("libweak.rmeta");
    let rustc = Command::new("rustc")
        .args([
            "--edition",
            "2024",
            "--crate-type",
            "lib",
            "--emit=metadata",
            "-D",
            "warnings",
            "-o",
        ])
        .arg(&rmeta_out)
        .arg(&weak_rs)
        .output()
        .expect("run rustc on repaired weak.rs");
    assert!(
        rustc.status.success(),
        "rustc failed on repaired weak.rs:\nsource:\n{repaired_src}\nstderr:\n{}",
        String::from_utf8_lossy(&rustc.stderr)
    );

    // Pass 2: re-run --find-semantic-drift --fail-on-weaker-drift; must exit 0.
    let pass2 = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--find-semantic-drift",
            "--fail-on-weaker-drift",
            "--json",
        ])
        .arg(&repo)
        .output()
        .expect("run Pass 2 --find-semantic-drift --fail-on-weaker-drift");
    let p2_stdout = String::from_utf8_lossy(&pass2.stdout);
    let p2_stderr = String::from_utf8_lossy(&pass2.stderr);
    assert!(
        pass2.status.success(),
        "Pass 2 --fail-on-weaker-drift must exit 0:\nstdout:\n{p2_stdout}\nstderr:\n{p2_stderr}"
    );
    let p2_json: Value = serde_json::from_str(&p2_stdout).expect("valid Pass 2 JSON");
    assert_eq!(
        p2_json["high_confidence_weaker_count"].as_u64(),
        Some(0),
        "{p2_json:#}"
    );
    assert_eq!(
        p2_json["strictly_weaker_count"].as_u64(),
        Some(0),
        "{p2_json:#}"
    );
}

#[test]
fn wave37_e2e_consolidate_const_fn_and_non_const_compiles_without_e0015() {
    let _lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 37 E2E test");
    let scratch = ScratchDir::new("consolidate-const-fn");
    let ws = scratch.0.join("hex_ws");
    let target_dir = scratch.0.join("cargo-target");

    scratch.put(
        "hex_ws/Cargo.toml",
        concat!(
            "[workspace]\n",
            "resolver = \"2\"\n",
            "members = [\n",
            "  \"crates/alpha\",\n",
            "  \"crates/beta\",\n",
            "]\n\n",
            "[workspace.package]\n",
            "version = \"0.1.0\"\n",
            "edition = \"2024\"\n",
            "license = \"MIT\"\n",
        ),
    );
    scratch.put(
        "hex_ws/crates/alpha/Cargo.toml",
        "[package]\nname = \"alpha\"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\n\n[dependencies]\n",
    );
    scratch.put(
        "hex_ws/crates/alpha/src/lib.rs",
        concat!(
            "pub const fn hex_nibble(byte: u8) -> u8 {\n",
            "    match byte {\n",
            "        b'0'..=b'9' => byte - b'0',\n",
            "        b'a'..=b'f' => byte - b'a' + 10,\n",
            "        b'A'..=b'F' => byte - b'A' + 10,\n",
            "        _ => 0xff,\n",
            "    }\n",
            "}\n\n",
            "pub const X: u8 = hex_nibble(b'a');\n",
        ),
    );
    scratch.put(
        "hex_ws/crates/beta/Cargo.toml",
        "[package]\nname = \"beta\"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\n\n[dependencies]\n",
    );
    scratch.put(
        "hex_ws/crates/beta/src/lib.rs",
        concat!(
            "pub fn decode_hex_nibble(b: u8) -> u8 {\n",
            "    match b {\n",
            "        b'0'..=b'9' => b - b'0',\n",
            "        b'a'..=b'f' => b - b'a' + 10,\n",
            "        b'A'..=b'F' => b - b'A' + 10,\n",
            "        _ => 0xff,\n",
            "    }\n",
            "}\n",
        ),
    );

    // Run real `--consolidate-algo-equiv --apply` with real Lean 4 proof verification.
    let out = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--consolidate-algo-equiv",
            "--shared-crate-name",
            "hex-core",
            "--apply",
        ])
        .arg(&ws)
        .env("CARGO_BUILD_RUSTC_WRAPPER", "")
        .env("RUSTC_WRAPPER", "")
        .env("CARGO_TARGET_DIR", &target_dir)
        .output()
        .expect("run vein --consolidate-algo-equiv --apply");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "--consolidate-algo-equiv --apply failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let json: Value = serde_json::from_str(&stdout).expect("valid consolidation JSON");
    assert_eq!(json["applied"], Value::Bool(true), "{json:#}");
    assert_eq!(
        json["consolidated_classes"].as_u64(),
        Some(1),
        "expected 1 Lean-proven equivalence class: {json:#}"
    );
    assert_eq!(
        json["lean_verified_members"].as_u64(),
        Some(2),
        "expected 2 Lean-verified members: {json:#}"
    );

    let shared_src = fs::read_to_string(ws.join("crates/hex-core/src/lib.rs")).unwrap();
    assert!(
        shared_src.contains("pub const fn "),
        "shared crate must preserve `pub const fn` to prevent E0015:\n{shared_src}"
    );
    let alpha_src = fs::read_to_string(ws.join("crates/alpha/src/lib.rs")).unwrap();
    assert!(
        alpha_src.contains("hex_core::")
            && alpha_src.contains("pub const X: u8 = hex_nibble(b'a');"),
        "alpha must delegate inside const fn and preserve const call site:\n{alpha_src}"
    );
    let beta_src = fs::read_to_string(ws.join("crates/beta/src/lib.rs")).unwrap();
    assert!(
        beta_src.contains("hex_core::"),
        "beta must delegate to hex_core::*:\n{beta_src}"
    );

    // Real `cargo check --workspace --all-targets` proving zero E0015 errors and zero warnings.
    let check = Command::new("cargo")
        .args(["check", "--workspace", "--all-targets"])
        .current_dir(&ws)
        .env("CARGO_BUILD_RUSTC_WRAPPER", "")
        .env("RUSTC_WRAPPER", "")
        .env("CARGO_TARGET_DIR", &target_dir)
        .env("RUSTFLAGS", "-D warnings")
        .output()
        .expect("run cargo check --workspace --all-targets");
    let check_stderr = String::from_utf8_lossy(&check.stderr);
    assert!(
        check.status.success(),
        "cargo check failed (must have zero E0015 errors and zero warnings):\n{check_stderr}"
    );
    assert!(
        !check_stderr.contains("E0015"),
        "unexpected E0015 diagnostic:\n{check_stderr}"
    );
}

#[test]
fn wave37_e2e_rust_nickel_drift_multi_branch_multiline_and_strip_prefix() {
    let _lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 37 E2E test");
    let scratch = ScratchDir::new("rust-nickel-multiline-multi-branch");
    let repo = scratch.0.join("rn_repo");
    fs::create_dir_all(&repo).unwrap();

    scratch.put(
        "rn_repo/src/digest.rs",
        concat!(
            "pub fn is_blake3_digest_text(value: &str) -> bool {\n",
            "    let hex = value.strip_prefix(\"b3:\").unwrap_or(value);\n",
            "    hex.len() == 64 && hex.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
            "}\n\n",
            "pub fn is_sha256_hex(value: &str) -> bool {\n",
            "    value.len() == 64 && value.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))\n",
            "}\n",
        ),
    );
    let ncl_path = scratch.put(
        "rn_repo/contracts/schemas.ncl",
        concat!(
            "{\n",
            "  blake3_digest_text_contract = std.contract.from_predicate (fun value =>\n",
            "    std.is_string value\n",
            "      && (std.string.is_match \"^[0-9a-fA-F]{64}$\" value\n",
            "        || std.string.is_match \"^b3:[0-9a-fA-F]{64}$\" value)\n",
            "  ),\n",
            "  Sha256Hex = std.contract.from_predicate (fun s =>\n",
            "    std.is_string s && std.string.is_match m%\"^[0-9a-fA-F]{64}$\"% s\n",
            "  ),\n",
            "}\n",
        ),
    );

    // Pass 1: real CLI `--check-rust-nickel-drift --fix-rust-nickel-drift --apply` with Lean 4.
    let pass1 = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--check-rust-nickel-drift",
            "--fix-rust-nickel-drift",
            "--apply",
        ])
        .arg(&repo)
        .output()
        .expect("run vein --check-rust-nickel-drift --fix-rust-nickel-drift --apply");
    let p1_stdout = String::from_utf8_lossy(&pass1.stdout);
    let p1_stderr = String::from_utf8_lossy(&pass1.stderr);
    assert!(
        pass1.status.success(),
        "Pass 1 --fix-rust-nickel-drift --apply failed:\nstdout:\n{p1_stdout}\nstderr:\n{p1_stderr}"
    );
    let p1_json: Value = serde_json::from_str(&p1_stdout).expect("valid Pass 1 JSON");
    assert_eq!(p1_json["applied"], Value::Bool(true), "{p1_json:#}");
    assert_eq!(
        p1_json["planned_fixes"].as_array().map(Vec::len),
        Some(2),
        "expected both multi-branch and multiline Nickel contracts tightened: {p1_json:#}"
    );

    let updated_ncl = fs::read_to_string(&ncl_path).unwrap();
    assert!(
        !updated_ncl.contains("[0-9a-fA-F]"),
        "all uppercase hex classes must be tightened to lowercase:\n{updated_ncl}"
    );
    assert!(
        updated_ncl.contains("\"^[0-9a-f]{64}$\"") && updated_ncl.contains("\"^b3:[0-9a-f]{64}$\""),
        "both || branches must be tightened:\n{updated_ncl}"
    );
    assert!(
        updated_ncl.contains("m%\"^[0-9a-f]{64}$\"%"),
        "multiline m%\"...\"% regex must be tightened in place:\n{updated_ncl}"
    );

    // Run real `nickel typecheck` when `nickel` is available on PATH.
    if let Some(nickel_bin) = find_binary_on_path("nickel") {
        let tc = Command::new(nickel_bin)
            .args(["typecheck"])
            .arg(&ncl_path)
            .output()
            .expect("run nickel typecheck");
        assert!(
            tc.status.success(),
            "nickel typecheck failed on tightened contract:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&tc.stdout),
            String::from_utf8_lossy(&tc.stderr)
        );
    }

    // Pass 2: `--check-rust-nickel-drift --fail-on-weaker-rust-nickel-drift` must exit 0.
    let pass2 = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--check-rust-nickel-drift",
            "--fail-on-weaker-rust-nickel-drift",
        ])
        .arg(&repo)
        .output()
        .expect("run Pass 2 --check-rust-nickel-drift --fail-on-weaker-rust-nickel-drift");
    let p2_stdout = String::from_utf8_lossy(&pass2.stdout);
    let p2_stderr = String::from_utf8_lossy(&pass2.stderr);
    assert!(
        pass2.status.success(),
        "Pass 2 --fail-on-weaker-rust-nickel-drift must exit 0:\nstdout:\n{p2_stdout}\nstderr:\n{p2_stderr}"
    );
    let p2_json: Value = serde_json::from_str(&p2_stdout).expect("valid Pass 2 JSON");
    assert_eq!(p2_json["drifted_count"].as_u64(), Some(0), "{p2_json:#}");
    assert_eq!(
        p2_json["proven_equivalent_count"].as_u64(),
        Some(2),
        "{p2_json:#}"
    );
}

#[test]
fn wave37_e2e_diff_base_head_gates_default_scan_and_consolidate_algo_equiv() {
    let _lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 37 E2E test");
    let scratch = ScratchDir::new("diff-base-head-e2e");

    // 1. Non-git directory must fail non-zero for BOTH default scan and --consolidate-algo-equiv.
    let non_git = scratch.0.join("non_git_ws");
    scratch.put(
        "non_git_ws/Cargo.toml",
        "[workspace]\nresolver = \"2\"\nmembers = [\"crates/a\", \"crates/b\"]\n",
    );
    scratch.put(
        "non_git_ws/crates/a/Cargo.toml",
        "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    scratch.put(
        "non_git_ws/crates/a/src/lib.rs",
        "pub fn is_hex(s: &str) -> bool { s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) }\n",
    );
    scratch.put(
        "non_git_ws/crates/b/Cargo.toml",
        "[package]\nname = \"b\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    scratch.put(
        "non_git_ws/crates/b/src/lib.rs",
        "pub fn valid_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }\n",
    );

    let non_git_scan = Command::new(vein_bin())
        .args(["--no-cache", "--diff-base", "HEAD", "--json"])
        .arg(&non_git)
        .output()
        .expect("run default scan with --diff-base HEAD on non-git dir");
    assert!(
        !non_git_scan.status.success(),
        "default scan --diff-base HEAD on non-git dir must exit non-zero"
    );

    let non_git_cons = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--consolidate-algo-equiv",
            "--diff-base",
            "HEAD",
            "--json",
        ])
        .arg(&non_git)
        .output()
        .expect("run --consolidate-algo-equiv --diff-base HEAD on non-git dir");
    assert!(
        !non_git_cons.status.success(),
        "--consolidate-algo-equiv --diff-base HEAD on non-git dir must exit non-zero"
    );

    // 2. Real git repo with a Cargo workspace containing an untouched clone pair in HEAD.
    let git_ws = scratch.0.join("git_ws");
    scratch.put(
        "git_ws/Cargo.toml",
        concat!(
            "[workspace]\n",
            "resolver = \"2\"\n",
            "members = [\n",
            "  \"crates/alpha\",\n",
            "  \"crates/beta\",\n",
            "]\n\n",
            "[workspace.package]\n",
            "version = \"0.1.0\"\n",
            "edition = \"2024\"\n",
            "license = \"MIT\"\n",
        ),
    );
    scratch.put(
        "git_ws/crates/alpha/Cargo.toml",
        "[package]\nname = \"alpha\"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\n",
    );
    scratch.put(
        "git_ws/crates/alpha/src/lib.rs",
        concat!(
            "pub fn is_blake3_alpha(s: &str) -> bool {\n",
            "    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
            "}\n",
        ),
    );
    scratch.put(
        "git_ws/crates/beta/Cargo.toml",
        "[package]\nname = \"beta\"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\n",
    );
    scratch.put(
        "git_ws/crates/beta/src/lib.rs",
        concat!(
            "pub fn is_blake3_beta(s: &str) -> bool {\n",
            "    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
            "}\n",
        ),
    );
    run_git(&git_ws, &["init", "-q"]);
    run_git(&git_ws, &["config", "user.email", "vein-e2e@example.com"]);
    run_git(&git_ws, &["config", "user.name", "Vein E2E"]);
    run_git(&git_ws, &["add", "-A"]);
    run_git(&git_ws, &["commit", "-q", "-m", "base"]);

    // Clean working tree against HEAD: untouched clones must be filtered out in BOTH modes.
    let clean_scan = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--include-same-repo",
            "--min-tokens",
            "5",
            "--diff-base",
            "HEAD",
            "--json",
        ])
        .arg(&git_ws)
        .output()
        .expect("run clean default scan --diff-base HEAD");
    assert!(
        clean_scan.status.success(),
        "clean default scan failed:\n{}",
        String::from_utf8_lossy(&clean_scan.stderr)
    );
    let clean_scan_json: Value = serde_json::from_slice(&clean_scan.stdout).expect("valid JSON");
    assert_eq!(
        clean_scan_json["matches"].as_array().map(Vec::len),
        Some(0),
        "untouched clones must be filtered out of default scan: {clean_scan_json:#}"
    );

    let clean_cons = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--consolidate-algo-equiv",
            "--diff-base",
            "HEAD",
            "--json",
        ])
        .arg(&git_ws)
        .output()
        .expect("run clean --consolidate-algo-equiv --diff-base HEAD");
    assert!(
        clean_cons.status.success(),
        "clean --consolidate-algo-equiv failed:\n{}",
        String::from_utf8_lossy(&clean_cons.stderr)
    );
    let clean_cons_json: Value = serde_json::from_slice(&clean_cons.stdout).expect("valid JSON");
    assert_eq!(
        clean_cons_json["consolidated_classes"].as_u64(),
        Some(0),
        "untouched clones must be filtered out of --consolidate-algo-equiv: {clean_cons_json:#}"
    );

    // Touch `crates/beta/src/lib.rs` in the working tree: now BOTH modes must include the clone.
    scratch.put(
        "git_ws/crates/beta/src/lib.rs",
        concat!(
            "pub fn is_blake3_beta(v: &str) -> bool {\n",
            "    v.len() == 64 && v.bytes().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())\n",
            "}\n",
        ),
    );

    let dirty_scan = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--include-same-repo",
            "--min-tokens",
            "5",
            "--diff-base",
            "HEAD",
            "--json",
        ])
        .arg(&git_ws)
        .output()
        .expect("run dirty default scan --diff-base HEAD");
    assert!(
        dirty_scan.status.success(),
        "dirty default scan failed:\n{}",
        String::from_utf8_lossy(&dirty_scan.stderr)
    );
    let dirty_scan_json: Value = serde_json::from_slice(&dirty_scan.stdout).expect("valid JSON");
    assert_eq!(
        dirty_scan_json["matches"].as_array().map(Vec::len),
        Some(1),
        "touched clone must appear in default scan under --diff-base HEAD: {dirty_scan_json:#}"
    );

    let dirty_cons = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--consolidate-algo-equiv",
            "--diff-base",
            "HEAD",
            "--json",
        ])
        .arg(&git_ws)
        .output()
        .expect("run dirty --consolidate-algo-equiv --diff-base HEAD");
    assert!(
        dirty_cons.status.success(),
        "dirty --consolidate-algo-equiv failed:\n{}",
        String::from_utf8_lossy(&dirty_cons.stderr)
    );
    let dirty_cons_json: Value = serde_json::from_slice(&dirty_cons.stdout).expect("valid JSON");
    assert_eq!(
        dirty_cons_json["consolidated_classes"].as_u64(),
        Some(1),
        "touched clone must appear in --consolidate-algo-equiv under --diff-base HEAD: {dirty_cons_json:#}"
    );
}
