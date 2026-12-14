//! End-to-end Wave 21 integration tests:
//! 1. `--consolidate-algo-equiv --inline-private --apply --verify`:
//!    - auto-gates test-only private `const`s with `#[cfg(test)]` (zero `dead_code` warnings
//!      under `RUSTFLAGS="-D warnings"`!)
//!    - inlines direct call sites to private wrappers and deletes the dead wrappers
//!    - hierarchically factors specialized helpers inside the generated shared crate
//! 2. `--consolidate-algo-equiv --into-crate <NAME> --apply --verify`:
//!    - incrementally reuses existing `pub fn` helpers in `crates/<NAME>/src/lib.rs` and
//!      appends new canonical `pub fn` helpers without re-creating the crate
//! 3. `--find-semantic-drift --fail-on-weaker-drift`:
//!    - fails non-zero on high-confidence `strictly-weaker` drift with full-string witness
//!    - exits zero when only an intentional length-constant-only difference (40 vs 64) exists.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("vein-w21-cli-{tag}-{}-{seq}", std::process::id()));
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

fn populate_factoring_and_inline_workspace(root: &ScratchDir) {
    root.put(
        "Cargo.toml",
        concat!(
            "[workspace]\n",
            "resolver = \"2\"\n",
            "members = [\n",
            "  \"crates/core-a\",\n",
            "  \"crates/core-b\",\n",
            "]\n\n",
            "[workspace.package]\n",
            "version = \"0.1.0\"\n",
            "edition = \"2021\"\n",
            "license = \"MIT\"\n",
        ),
    );
    root.put(
        "crates/core-a/Cargo.toml",
        "[package]\nname = \"core-a\"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\n\n[dependencies]\n",
    );
    root.put(
        "crates/core-a/src/lib.rs",
        concat!(
            "const BLAKE3_HEX_CHARS: usize = 64;\n\n",
            "pub fn is_lower_hex(s: &str, expected_len: usize) -> bool {\n",
            "    s.len() == expected_len && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))\n",
            "}\n\n",
            "fn valid_digest(value: &str) -> bool {\n",
            "    value.len() == BLAKE3_HEX_CHARS && value.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
            "}\n\n",
            "pub fn check_digest_a(value: &str) -> bool {\n",
            "    valid_digest(value)\n",
            "}\n\n",
            "pub fn record_digest(value: &str) -> bool {\n",
            "    value.len() == 64 && value.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) && value.bytes().any(|b| b != b'0')\n",
            "}\n\n",
            "#[cfg(test)]\n",
            "mod tests {\n",
            "    use super::*;\n",
            "    #[test]\n",
            "    fn checks_digest_length() {\n",
            "        let good = \"a\".repeat(BLAKE3_HEX_CHARS);\n",
            "        assert!(valid_digest(&good));\n",
            "        assert!(check_digest_a(&good));\n",
            "        assert!(record_digest(&good));\n",
            "    }\n",
            "}\n",
        ),
    );
    root.put(
        "crates/core-b/Cargo.toml",
        "[package]\nname = \"core-b\"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\n\n[dependencies]\n",
    );
    root.put(
        "crates/core-b/src/lib.rs",
        concat!(
            "pub fn is_lower_hex(s: &str, expected_len: usize) -> bool {\n",
            "    s.len() == expected_len && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))\n",
            "}\n\n",
            "fn is_blake3_hex(v: &str) -> bool {\n",
            "    v.len() == 64 && v.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
            "}\n\n",
            "pub fn check_digest_b(v: &str) -> bool {\n",
            "    is_blake3_hex(v)\n",
            "}\n\n",
            "pub fn valid_record_digest(s: &str) -> bool {\n",
            "    s.len() == 64 && s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) && s.bytes().any(|c| c != b'0')\n",
            "}\n",
        ),
    );
}

#[test]
fn wave21_inline_private_cfg_test_gating_factoring_and_incremental_into_crate() {
    let dir = ScratchDir::new("inline-factor-into");
    populate_factoring_and_inline_workspace(&dir);

    // Phase 1: Consolidate with `--inline-private` + default hierarchical factoring + `--verify`.
    let out = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--consolidate-algo-equiv",
            "--shared-crate-name",
            "digest-core",
            "--inline-private",
            "--apply",
            "--verify",
        ])
        .arg(&dir.0)
        .output()
        .expect("run vein --consolidate-algo-equiv --inline-private");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "consolidate failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let json: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json["applied"], Value::Bool(true));
    assert!(
        json["inlined_wrappers"].as_u64().unwrap_or(0) >= 2,
        "expected >=2 private wrappers inlined & deleted: {json:#}"
    );
    assert!(
        json["factored_classes"].as_u64().unwrap_or(0) >= 1,
        "expected hierarchical factoring inside shared crate: {json:#}"
    );

    let core_a_src = fs::read_to_string(dir.0.join("crates/core-a/src/lib.rs")).unwrap();
    assert!(
        core_a_src.contains("#[cfg(test)]\nconst BLAKE3_HEX_CHARS"),
        "test-only private const must be gated with #[cfg(test)]:\n{core_a_src}"
    );
    assert!(
        !core_a_src.contains("fn valid_digest("),
        "private wrapper should be inlined and deleted:\n{core_a_src}"
    );
    assert!(
        core_a_src.contains("digest_core::"),
        "call sites should be rewritten directly to digest_core::*:\n{core_a_src}"
    );

    let shared_src = fs::read_to_string(dir.0.join("crates/digest-core/src/lib.rs")).unwrap();
    assert!(
        shared_src.contains("is_lower_hex("),
        "shared crate should hierarchically factor helpers onto is_lower_hex:\n{shared_src}"
    );

    // Zero-warning cargo check + cargo test on the consolidated workspace!
    let check_warn = Command::new("cargo")
        .args(["check", "--workspace", "--all-targets"])
        .current_dir(&dir.0)
        .env("RUSTFLAGS", "-D warnings")
        .output()
        .expect("cargo check -D warnings");
    assert!(
        check_warn.status.success(),
        "consolidated workspace must compile with zero warnings:\n{}",
        String::from_utf8_lossy(&check_warn.stderr)
    );
    let test_out = Command::new("cargo")
        .args(["test", "--workspace", "--lib"])
        .current_dir(&dir.0)
        .output()
        .expect("cargo test");
    assert!(
        test_out.status.success(),
        "consolidated workspace tests must pass:\n{}",
        String::from_utf8_lossy(&test_out.stderr)
    );

    // Phase 2: Add a 3rd crate `crates/core-c` (with one existing-helper duplicate AND one
    // brand-new duplicate shared with `core-b`) and run incremental `--into-crate digest-core`.
    let root_toml = fs::read_to_string(dir.0.join("Cargo.toml")).unwrap();
    let updated_root = root_toml.replace(
        "\"crates/core-b\",",
        "\"crates/core-b\",\n  \"crates/core-c\",",
    );
    dir.put("Cargo.toml", &updated_root);
    dir.put(
        "crates/core-c/Cargo.toml",
        "[package]\nname = \"core-c\"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\n\n[dependencies]\n",
    );
    dir.put(
        "crates/core-c/src/lib.rs",
        concat!(
            "pub fn check_digest_c(s: &str) -> bool {\n",
            "    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
            "}\n\n",
            "pub fn is_prefixed_b3(s: &str) -> bool {\n",
            "    s.strip_prefix(\"b3:\").is_some_and(|rest| rest.len() == 64 && rest.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)))\n",
            "}\n",
        ),
    );
    let core_b_src = fs::read_to_string(dir.0.join("crates/core-b/src/lib.rs")).unwrap();
    dir.put(
        "crates/core-b/src/lib.rs",
        &format!(
            "{core_b_src}\npub fn is_canonical_b3(v: &str) -> bool {{\n    v.strip_prefix(\"b3:\").is_some_and(|h| h.len() == 64 && h.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()))\n}}\n"
        ),
    );

    let out2 = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--consolidate-algo-equiv",
            "--into-crate",
            "digest-core",
            "--apply",
            "--verify",
        ])
        .arg(&dir.0)
        .output()
        .expect("run incremental --into-crate");
    let stdout2 = String::from_utf8_lossy(&out2.stdout);
    let stderr2 = String::from_utf8_lossy(&out2.stderr);
    assert!(
        out2.status.success(),
        "incremental --into-crate failed:\nstdout:\n{stdout2}\nstderr:\n{stderr2}"
    );
    let json2: Value = serde_json::from_str(&stdout2).expect("valid JSON");
    assert_eq!(json2["into_existing_crate"], Value::Bool(true));
    assert!(
        json2["reused_existing_classes"].as_u64().unwrap_or(0) >= 1,
        "expected >=1 reused existing class from digest-core: {json2:#}"
    );
    assert!(
        json2["rewritten_functions"].as_u64().unwrap_or(0) >= 3,
        "expected check_digest_c + both prefixed_b3 functions rewritten: {json2:#}"
    );

    let core_c_src = fs::read_to_string(dir.0.join("crates/core-c/src/lib.rs")).unwrap();
    assert!(
        core_c_src.contains("digest_core::"),
        "core-c should delegate to existing digest-core:\n{core_c_src}"
    );
    let check2 = Command::new("cargo")
        .args(["check", "--workspace", "--all-targets"])
        .current_dir(&dir.0)
        .env("RUSTFLAGS", "-D warnings")
        .output()
        .expect("cargo check phase 2");
    assert!(
        check2.status.success(),
        "workspace after incremental --into-crate must compile with 0 warnings:\n{}",
        String::from_utf8_lossy(&check2.stderr)
    );
}

#[test]
fn wave21_fail_on_weaker_drift_ci_gate_and_full_witness() {
    // Case A: Real uppercase-hex drift -> `--fail-on-weaker-drift` MUST fail non-zero and
    // synthesize a 64-char full-string witness!
    let buggy = ScratchDir::new("drift-fail");
    buggy.put(
        "crates/a/src/lib.rs",
        "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) }\n",
    );
    buggy.put(
        "crates/b/src/lib.rs",
        "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }\n",
    );
    buggy.put(
        "crates/c/src/lib.rs",
        "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit()) }\n",
    );

    let out_fail = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--find-semantic-drift",
            "--fail-on-weaker-drift",
        ])
        .arg(&buggy.0)
        .output()
        .expect("run --find-semantic-drift --fail-on-weaker-drift");
    let stdout = String::from_utf8_lossy(&out_fail.stdout);
    let stderr = String::from_utf8_lossy(&out_fail.stderr);
    assert!(
        !out_fail.status.success(),
        "--fail-on-weaker-drift must exit non-zero on high-confidence weaker drift:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let json: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert!(
        json["high_confidence_weaker_count"].as_u64().unwrap_or(0) >= 1,
        "expected high_confidence_weaker_count >= 1: {json:#}"
    );
    let witness = json["findings"][0]["full_input_witness"]
        .as_str()
        .expect("full_input_witness must be synthesized");
    assert_eq!(witness.len(), 64, "witness should be 64 chars: {witness:?}");
    assert!(
        witness
            .bytes()
            .all(|b| b.is_ascii_uppercase() && b.is_ascii_hexdigit()),
        "witness should be uppercase hex rejecting strict validator: {witness:?}"
    );

    // Case B: Intentional length-constant-only difference (SHA-1 40 vs BLAKE3 64) ->
    // `--fail-on-weaker-drift` MUST exit ZERO!
    let clean = ScratchDir::new("drift-length-only");
    clean.put(
        "crates/a/src/lib.rs",
        "pub fn is_sha1_hex(v: &str) -> bool { v.len() == 40 && v.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }\n",
    );
    clean.put(
        "crates/b/src/lib.rs",
        "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }\n",
    );

    let out_ok = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--find-semantic-drift",
            "--fail-on-weaker-drift",
        ])
        .arg(&clean.0)
        .output()
        .expect("run --find-semantic-drift --fail-on-weaker-drift on length-only diff");
    let stdout_ok = String::from_utf8_lossy(&out_ok.stdout);
    let stderr_ok = String::from_utf8_lossy(&out_ok.stderr);
    assert!(
        out_ok.status.success(),
        "length-constant-only diff must NOT fail --fail-on-weaker-drift:\nstdout:\n{stdout_ok}\nstderr:\n{stderr_ok}"
    );
    let json_ok: Value = serde_json::from_str(&stdout_ok).expect("valid JSON");
    assert_eq!(
        json_ok["high_confidence_weaker_count"].as_u64(),
        Some(0),
        "expected 0 high-confidence weaker findings: {json_ok:#}"
    );
}
