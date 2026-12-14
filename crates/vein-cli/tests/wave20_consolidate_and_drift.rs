//! End-to-end Wave 20 integration tests for:
//! 1. `--find-semantic-drift`: Lean 4 `bv_decide` counterexample extraction and
//!    `strictly-weaker` / `strictly-stronger` classification across crates.
//! 2. `--consolidate-algo-equiv`: Lean 4 proof-carrying algorithmic consolidation into a
//!    `#![no_std]` zero-dependency shared crate, with dead-`const` pruning and `cargo check`
//!    verification.
//! 3. `--consolidate-algo-equiv --adopt-drift`: opt-in consolidation of Lean-certified
//!    `strictly-weaker` same-named drift sites (fixing uppercase-hex policy drift).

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
        let dir = std::env::temp_dir().join(format!(
            "vein-w20-consolidate-{tag}-{}-{seq}",
            std::process::id()
        ));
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

fn populate_workspace(root: &ScratchDir) {
    root.put(
        "Cargo.toml",
        concat!(
            "[workspace]\n",
            "resolver = \"2\"\n",
            "members = [\n",
            "  \"crates/core-a\",\n",
            "  \"crates/core-b\",\n",
            "  \"crates/app-c\",\n",
            "]\n\n",
            "[workspace.package]\n",
            "version = \"0.1.0\"\n",
            "edition = \"2021\"\n",
            "license = \"MIT\"\n\n",
            "[package]\n",
            "name = \"demo-root\"\n",
            "version.workspace = true\n",
            "edition.workspace = true\n",
            "license.workspace = true\n\n",
            "[dependencies]\n",
        ),
    );
    root.put(
        "crates/core-a/Cargo.toml",
        "[package]\nname = \"core-a\"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\n\n[dependencies]\n",
    );
    root.put(
        "crates/core-a/src/lib.rs",
        concat!(
            "#![no_std]\n",
            "const BLAKE3_HEX_CHARS: usize = 64;\n",
            "pub fn is_blake3_hex(value: &str) -> bool {\n",
            "    value.len() == BLAKE3_HEX_CHARS && value.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
            "}\n",
            "pub fn valid_record_blake3(value: &str) -> bool {\n",
            "    value.len() == 64 && value.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) && value.bytes().any(|b| b != b'0')\n",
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
            "#![no_std]\n",
            "const BLAKE3_HEX_LENGTH: usize = 64;\n",
            "pub fn valid_digest(v: &str) -> bool {\n",
            "    v.len() == BLAKE3_HEX_LENGTH && v.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))\n",
            "}\n",
            "pub fn record_digest(s: &str) -> bool {\n",
            "    s.len() == 64 && s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) && s.bytes().any(|c| c != b'0')\n",
            "}\n",
        ),
    );
    root.put(
        "crates/app-c/Cargo.toml",
        "[package]\nname = \"app-c\"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\n\n[dependencies]\n",
    );
    root.put(
        "crates/app-c/src/lib.rs",
        concat!(
            "pub fn check_digest(s: &str) -> bool {\n",
            "    if s.len() != 64 {\n",
            "        return false;\n",
            "    }\n",
            "    for b in s.bytes() {\n",
            "        if !matches!(b, b'0'..=b'9' | b'a'..=b'f') {\n",
            "            return false;\n",
            "        }\n",
            "    }\n",
            "    true\n",
            "}\n",
        ),
    );
    // Root crate contains a semantic-drift bug: same name `is_blake3_hex`, forgets `!is_ascii_uppercase()`.
    root.put(
        "src/lib.rs",
        concat!(
            "pub fn is_blake3_hex(value: &str) -> bool {\n",
            "    value.len() == 64 && value.bytes().all(|b| b.is_ascii_hexdigit())\n",
            "}\n",
        ),
    );
}

fn parse_stdout_json(out: &std::process::Output) -> Value {
    assert!(
        out.status.success(),
        "vein failed (status={}):\nstdout: {}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    serde_json::from_slice(&out.stdout).expect("valid JSON stdout")
}

#[test]
fn find_semantic_drift_detects_strictly_weaker_uppercase_hex_with_bv_decide_counterexample() {
    let root = ScratchDir::new("drift");
    populate_workspace(&root);

    let out = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args([
            "--no-cache",
            "--json",
            "--find-semantic-drift",
            root.0.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let payload = parse_stdout_json(&out);
    assert_eq!(payload["mode"], "semantic-drift");
    assert!(
        payload["strictly_weaker_count"].as_u64().unwrap() >= 1,
        "expected >=1 strictly-weaker finding: {payload}"
    );
    assert!(
        payload["strictly_stronger_count"].as_u64().unwrap() >= 1,
        "expected >=1 strictly-stronger finding (record blake3): {payload}"
    );

    let findings = payload["findings"].as_array().unwrap();
    let weaker = findings
        .iter()
        .find(|f| {
            f["relation"] == "strictly-weaker"
                && f["shared_names"]
                    .as_array()
                    .is_some_and(|a| a.iter().any(|v| v == "is_blake3_hex"))
        })
        .unwrap_or_else(|| panic!("missing strictly-weaker is_blake3_hex finding: {payload}"));
    let cex = weaker["counterexample"]
        .as_str()
        .expect("expected concrete bv_decide byte counterexample");
    // Counterexample byte must be an uppercase ASCII hex letter 'A'..'F' (65..=70).
    assert!(
        ['A', 'B', 'C', 'D', 'E', 'F']
            .iter()
            .any(|ch| cex.contains(&format!("'{ch}'"))),
        "expected uppercase hex counterexample byte in `{cex}`"
    );
}

#[test]
fn consolidate_algo_equiv_verifies_in_lean_rewrites_workspace_and_optionally_adopts_drift() {
    // 1. Default `--consolidate-algo-equiv --apply`: consolidates ONLY Lean-proven equivalent
    //    functions (3 lowercase BLAKE3 + 2 non-zero record BLAKE3 = 5 fns), leaves the drifting
    //    `src/lib.rs::is_blake3_hex` untouched, and passes `cargo check --workspace`.
    let ws_strict = ScratchDir::new("strict");
    populate_workspace(&ws_strict);

    let out_strict = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args([
            "--no-cache",
            "--json",
            "--consolidate-algo-equiv",
            "--shared-crate-name",
            "digest-core",
            "--apply",
            "--verify",
            ws_strict.0.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let strict_json = parse_stdout_json(&out_strict);
    assert_eq!(strict_json["mode"], "consolidate-algo-equiv");
    assert_eq!(strict_json["applied"], true);
    assert_eq!(strict_json["consolidated_classes"], 2, "{strict_json}");
    assert_eq!(strict_json["rewritten_functions"], 5, "{strict_json}");
    assert_eq!(strict_json["adopted_drift_functions"], 0, "{strict_json}");
    assert!(
        strict_json["pruned_dead_items"].as_u64().unwrap() >= 2,
        "dead BLAKE3_HEX_* consts should be pruned: {strict_json}"
    );
    let root_lib_strict = fs::read_to_string(ws_strict.0.join("src/lib.rs")).unwrap();
    assert!(
        root_lib_strict.contains("is_ascii_hexdigit()"),
        "default mode must not silently alter semantics of drifting site:\n{root_lib_strict}"
    );
    let shared_lib = fs::read_to_string(ws_strict.0.join("crates/digest-core/src/lib.rs")).unwrap();
    assert!(shared_lib.contains("#![no_std]"), "{shared_lib}");

    // 2. Opt-in `--adopt-drift --apply --verify`: ALSO fixes `src/lib.rs::is_blake3_hex` to
    //    delegate to the canonical lowercase validator and passes `cargo check --workspace`!
    let ws_adopt = ScratchDir::new("adopt");
    populate_workspace(&ws_adopt);

    let out_adopt = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args([
            "--no-cache",
            "--json",
            "--consolidate-algo-equiv",
            "--adopt-drift",
            "--shared-crate-name",
            "digest-core",
            "--apply",
            "--verify",
            ws_adopt.0.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let adopt_json = parse_stdout_json(&out_adopt);
    assert_eq!(adopt_json["applied"], true);
    assert_eq!(adopt_json["consolidated_classes"], 2, "{adopt_json}");
    assert_eq!(adopt_json["rewritten_functions"], 6, "{adopt_json}");
    assert_eq!(adopt_json["adopted_drift_functions"], 1, "{adopt_json}");

    let root_lib_adopt = fs::read_to_string(ws_adopt.0.join("src/lib.rs")).unwrap();
    assert!(
        root_lib_adopt.contains("digest_core::"),
        "adopted drift site must delegate to canonical digest_core helper:\n{root_lib_adopt}"
    );
}
