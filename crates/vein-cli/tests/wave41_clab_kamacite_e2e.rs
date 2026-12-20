//! Wave 41 Phase 2 Slice A: Real cross-binary E2E tests wiring `vein` directly into
//! Wave 41 `compiler-lab` (whole-crate Cargo MIR + `--serve` persistent Lean 4 worker)
//! and Wave 41 `kamacite-validate` (zero-config NixOS Nickel resolution + hybrid
//! `std.contract.from_predicate` evaluation).
//!
//! 1. `--find-algo-equiv --use-compiler-lab-mir --json` on a real multi-module Cargo crate
//!    (`mod sub; use crate::sub::*;`) extracts whole-crate MIR via `compiler-lab` and finds
//!    MIR-level equivalence (`mir_equivalences` non-empty); `--use-compiler-lab-mir` fails
//!    closed on `--audit-arch`.
//! 2. `--check-rust-nickel-drift --use-kamacite-nickel --json` on a Nickel file with
//!    `let base = import "./base.ncl" in { Blake3Digest = std.contract.from_predicate (fun s => std.string.is_match base.hex_pat s) }`
//!    with `PATH` stripped of `nickel` proves `ProvenEquivalent` in Lean 4.
//! 3. `compiler-lab validate vein-equiv --serve` round-trip over a single persistent process
//!    auditing 2 sequential `vein`-synthesized Lean 4 certs (strict 3-axiom pass + rejected
//!    `sorry` fail).

use std::env;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vein_core::extract::synthesize_lean_equiv_theorem_from_str;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "vein-w41-clab-kamacite-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create scratch dir");
        Self(dir)
    }

    fn put(&self, rel: &str, body: &str) -> PathBuf {
        let path = self.0.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create parent dir");
        }
        fs::write(&path, body).expect("write scratch file");
        path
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

fn w41_compiler_lab_bin() -> Option<PathBuf> {
    let home = env::var_os("HOME").filter(|v| !v.is_empty())?;
    let p = PathBuf::from(home).join(".cache/compiler-lab-target-w41/debug/compiler-lab");
    p.is_file().then_some(p)
}

fn w41_kamacite_bin() -> Option<PathBuf> {
    let home = env::var_os("HOME").filter(|v| !v.is_empty())?;
    let p = PathBuf::from(home).join(".cache/kamacite-target-w41/debug/kamacite-validate");
    p.is_file().then_some(p)
}

fn path_without_nickel() -> String {
    let Some(path_var) = env::var_os("PATH") else {
        return String::new();
    };
    let kept: Vec<PathBuf> = env::split_paths(&path_var)
        .filter(|dir| !dir.join("nickel").is_file())
        .collect();
    env::join_paths(kept)
        .expect("join filtered PATH")
        .to_string_lossy()
        .into_owned()
}

#[test]
fn wave41_use_compiler_lab_mir_finds_multi_module_cargo_mir_equiv_and_fails_closed() {
    let Some(_clab) = w41_compiler_lab_bin() else {
        eprintln!("skipping test: w41 compiler-lab binary absent");
        return;
    };

    let work = ScratchDir::new("cargo-mir");
    work.put(
        "Cargo.toml",
        "[package]\nname = \"w41_multi_mod\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    work.put(
        "src/sub.rs",
        concat!(
            "pub fn helper_sum(x: u32, y: u32) -> u32 {\n",
            "    let total = x.wrapping_add(y);\n",
            "    total\n",
            "}\n",
        ),
    );
    work.put(
        "src/lib.rs",
        concat!(
            "mod sub;\n",
            "pub use crate::sub::*;\n\n",
            "pub fn direct_sum(left: u32, right: u32) -> u32 {\n",
            "    left.wrapping_add(right)\n",
            "}\n",
        ),
    );

    let out = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--find-algo-equiv",
            "--use-compiler-lab-mir",
        ])
        .arg(&work.0)
        .env("CARGO_BUILD_RUSTC_WRAPPER", "")
        .env("RUSTC_WRAPPER", "")
        .output()
        .expect("run vein --find-algo-equiv --use-compiler-lab-mir");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "vein --find-algo-equiv --use-compiler-lab-mir failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );

    let json: Value = serde_json::from_str(&stdout).expect("parse vein JSON output");
    assert_eq!(json["mode"], "algo-equiv");
    let mir_matches = json["mir_equivalences"]
        .as_array()
        .expect("mir_equivalences must be a non-empty array");
    assert!(
        !mir_matches.is_empty(),
        "expected non-empty mir_equivalences: {json:#}"
    );
    assert!(
        mir_matches.iter().any(|m| {
            let l = m["left_symbol"].as_str().unwrap_or("");
            let r = m["right_symbol"].as_str().unwrap_or("");
            (l == "direct_sum" && r == "helper_sum") || (l == "helper_sum" && r == "direct_sum")
        }),
        "expected MIR equivalence between direct_sum and helper_sum: {json:#}"
    );

    // Fail-closed check: `--use-compiler-lab-mir` must be rejected on `--audit-arch`.
    let bad = Command::new(vein_bin())
        .args(["--audit-arch", "--use-compiler-lab-mir"])
        .arg(&work.0)
        .output()
        .expect("run vein --audit-arch --use-compiler-lab-mir");
    assert!(
        !bad.status.success(),
        "expected --use-compiler-lab-mir to fail closed on --audit-arch"
    );
    let bad_stderr = String::from_utf8_lossy(&bad.stderr);
    assert!(
        bad_stderr.contains("--use-compiler-lab-mir is only supported with --find-algo-equiv"),
        "unexpected stderr for --audit-arch --use-compiler-lab-mir: {bad_stderr}"
    );
}

#[test]
fn wave41_use_kamacite_nickel_zero_config_hybrid_from_predicate_proves_equivalent() {
    let Some(_kamacite) = w41_kamacite_bin() else {
        eprintln!("skipping test: w41 kamacite-validate binary absent");
        return;
    };

    let work = ScratchDir::new("kamacite-hybrid-nickel");
    work.put(
        "src/lib.rs",
        "pub fn is_blake3_digest(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }\n",
    );
    work.put("contracts/base.ncl", "{ hex_pat = \"^[0-9a-f]{64}$\" }\n");
    work.put(
        "contracts/digest.ncl",
        "let base = import \"./base.ncl\" in { Blake3Digest = std.contract.from_predicate (fun s => std.string.is_match base.hex_pat s) }\n",
    );

    let stripped_path = path_without_nickel();
    let out = Command::new(vein_bin())
        .args([
            "--no-cache",
            "--json",
            "--check-rust-nickel-drift",
            "--use-kamacite-nickel",
            "--fail-on-rust-nickel-drift",
        ])
        .arg(&work.0)
        .env("PATH", &stripped_path)
        .output()
        .expect("run vein --check-rust-nickel-drift --use-kamacite-nickel");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "zero-config hybrid Kamacite Nickel check failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );

    let json: Value = serde_json::from_str(&stdout).expect("parse vein JSON output");
    assert_eq!(
        json["proven_equivalent_count"].as_u64(),
        Some(1),
        "expected ProvenEquivalent count == 1: {json:#}"
    );
    assert_eq!(
        json["drifted_count"].as_u64(),
        Some(0),
        "expected drifted_count == 0: {json:#}"
    );
    let findings = json["findings"].as_array().expect("findings array");
    assert!(
        findings.iter().any(|f| {
            f["relation"] == "proven-equivalent" && f["nickel_site"]["symbol"] == "Blake3Digest"
        }),
        "expected proven-equivalent finding for Blake3Digest: {json:#}"
    );
}

#[test]
fn wave41_compiler_lab_serve_round_trip_passes_strict_cert_and_rejects_sorry() {
    let Some(clab) = w41_compiler_lab_bin() else {
        eprintln!("skipping test: w41 compiler-lab binary absent");
        return;
    };

    let cert_pass_src = synthesize_lean_equiv_theorem_from_str(
        "pub fn in_range_a(x: u32, lo: u32, hi: u32) -> bool { !(x < lo || x > hi) }",
        "pub fn in_range_b(v: u32, min: u32, max: u32) -> bool { v >= min && v <= max }",
    )
    .expect("vein must synthesize Lean 4 equivalence cert");

    let cert_fail_src = format!(
        "{cert_pass_src}\ntheorem vein_sorry_canary (x : UInt32) : x = x + 1 := by\n  sorry\n"
    );

    let work = ScratchDir::new("clab-serve");
    let pass_path = work.put("PassCert.lean", &cert_pass_src);
    let fail_path = work.put("FailCert.lean", &cert_fail_src);
    let serve_out = work.0.join("serve-out");

    let mut child = Command::new(&clab)
        .args([
            "validate",
            "vein-equiv",
            "--serve",
            "--out",
            serve_out.to_str().expect("utf8"),
            "--min-free-mib",
            "0",
            "--timeout-ms",
            "60000",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn compiler-lab --serve");

    let mut stdin = child.stdin.take().expect("stdin pipe");
    let stdout = child.stdout.take().expect("stdout pipe");
    let mut reader = BufReader::new(stdout);

    // Request 1: strict 3-axiom pass.
    let req1 = serde_json::json!({ "cert_path": pass_path.to_string_lossy() });
    writeln!(stdin, "{req1}").expect("write req1");
    stdin.flush().expect("flush req1");
    let mut line1 = String::new();
    let n1 = reader.read_line(&mut line1).expect("read resp1");
    assert!(n1 > 0, "expected JSONL response for req1");
    let resp1: Value = serde_json::from_str(line1.trim()).expect("parse resp1 JSON");
    assert_eq!(resp1["passed"], true, "cert 1 must pass: {resp1:#}");
    assert_eq!(
        resp1["axiom_audit_passed"], true,
        "cert 1 must pass strict 3-axiom audit: {resp1:#}"
    );
    assert_eq!(resp1["lean_passed"], true, "cert 1 lean_passed: {resp1:#}");
    assert_eq!(
        resp1["unapproved_axioms"].as_array().map(Vec::len),
        Some(0),
        "cert 1 must have 0 unapproved axioms: {resp1:#}"
    );

    // Request 2: same persistent server rejects `sorry` cert.
    let req2 = serde_json::json!({ "cert_path": fail_path.to_string_lossy() });
    writeln!(stdin, "{req2}").expect("write req2");
    stdin.flush().expect("flush req2");
    let mut line2 = String::new();
    let n2 = reader.read_line(&mut line2).expect("read resp2");
    assert!(n2 > 0, "expected JSONL response for req2");
    let resp2: Value = serde_json::from_str(line2.trim()).expect("parse resp2 JSON");
    assert_eq!(resp2["passed"], false, "sorry cert must fail: {resp2:#}");
    let forbidden = resp2["forbidden_token_findings"]
        .as_array()
        .expect("forbidden_token_findings array");
    assert!(
        forbidden.iter().any(|f| f["token"] == "sorry"),
        "expected `sorry` in forbidden_token_findings: {resp2:#}"
    );

    drop(stdin);
    let status = child.wait().expect("wait for compiler-lab --serve");
    assert!(
        status.success(),
        "persistent compiler-lab --serve should exit 0 after stdin EOF, got {status}"
    );
}
