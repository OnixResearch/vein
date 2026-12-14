//! End-to-end Wave 14 Lean 4 equivalence proof synthesizer & `--emit-lean-proofs` CLI tests:
//! - Direct Rust -> Lean 4 equivalence theorem synthesis & kernel verification with real Lean 4
//! - `--find-algo-equiv --emit-lean-proofs <DIR> --verify-lake` (including `$HOME/.elan/bin/lean` fallback)
//! - Deterministic `.lean` and `.verus.rs` emission, JSON schema stability, and zero-`sorry`/`axiom` checks
//! - Bundled multi-theorem collision-free Lean 4 module verification (`synthesize_lean_equiv_bundle`)
//! - Soundness negative test: non-equivalent functions are rejected by the Lean 4 kernel

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vein_core::algo_equiv::find_algorithmic_equivalences;
use vein_core::extract::{
    check_lean_proof_soundness_tokens, synthesize_lean_equiv_bundle,
    synthesize_lean_equiv_theorem_from_str,
};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vein-w14-lean-equiv-{tag}-{}-{seq}",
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

fn find_real_lean_binary() -> Option<PathBuf> {
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join("lean");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.is_file())
}

fn run_lean_check(lean_bin: &Path, lean_file: &Path) -> std::process::Output {
    Command::new(lean_bin).arg(lean_file).output().unwrap()
}

fn exec_vein(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_vein"))
        .arg("--no-cache")
        .args(args)
        .output()
        .unwrap()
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
fn cli_find_algo_equiv_emits_and_kernel_verifies_lean_proofs_with_elan_fallback() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 14 kernel test");
    assert!(lean_bin.is_file());

    let root = ScratchDir::new("cli-verify");
    root.put(
        "src/lib.rs",
        concat!(
            "pub fn in_range_a(x: u32, lo: u32, hi: u32) -> bool {\n",
            "    !(x < lo || x > hi)\n",
            "}\n\n",
            "pub fn in_range_b(v: u32, min: u32, max: u32) -> bool {\n",
            "    v >= min && v <= max\n",
            "}\n\n",
            "pub fn sum_scaled_a(a: i64, b: i64, c: i64) -> i64 {\n",
            "    let step = a + b;\n",
            "    let scale = c + 1;\n",
            "    step * scale\n",
            "}\n\n",
            "pub fn sum_scaled_b(x: i64, y: i64, z: i64) -> i64 {\n",
            "    let scale = 1 + z;\n",
            "    let step = y + x;\n",
            "    scale * step\n",
            "}\n\n",
            "pub fn bitwise_a(a: u64, b: u64, c: u64) -> u64 {\n",
            "    (a & b) | (c ^ a)\n",
            "}\n\n",
            "pub fn bitwise_b(x: u64, y: u64, z: u64) -> u64 {\n",
            "    (x ^ z) | (y & x)\n",
            "}\n\n",
            "pub fn digit_guard(b: u8) -> bool {\n",
            "    if b < 48 {\n",
            "        return false;\n",
            "    }\n",
            "    if b > 57 {\n",
            "        return false;\n",
            "    }\n",
            "    true\n",
            "}\n\n",
            "pub fn digit_expr(x: u8) -> bool {\n",
            "    x >= 48 && x <= 57\n",
            "}\n",
        ),
    );

    let proof_dir = root.0.join("out-proofs");

    // Strip any `.elan/bin` entry from PATH so we exercise the `$HOME/.elan/bin/lean` fallback.
    let stripped_path = std::env::var_os("PATH")
        .map(|p| {
            let kept: Vec<PathBuf> = std::env::split_paths(&p)
                .filter(|d| !d.to_string_lossy().contains(".elan"))
                .collect();
            std::env::join_paths(kept).unwrap()
        })
        .unwrap_or_default();

    let out = Command::new(env!("CARGO_BIN_EXE_vein"))
        .env("PATH", stripped_path)
        .args([
            "--no-cache",
            "--json",
            "--min-tokens",
            "4",
            "--find-algo-equiv",
            "--emit-lean-proofs",
            proof_dir.to_str().unwrap(),
            "--verify-lake",
            root.0.to_str().unwrap(),
        ])
        .output()
        .unwrap();

    let payload = parse_stdout_json(&out);
    assert_eq!(payload["mode"], "algo-equiv");
    let match_count = payload["match_count"].as_u64().unwrap();
    assert!(match_count >= 4, "expected >=4 equiv pairs: {payload}");
    assert!(
        payload["non_syntactic_count"].as_u64().unwrap() >= 4,
        "{payload}"
    );

    let emitted = payload["emitted_proofs"]
        .as_array()
        .expect("emitted_proofs array in JSON");
    assert_eq!(emitted.len() as u64, match_count, "{payload}");
    assert_eq!(
        payload["verified_count"].as_u64().unwrap(),
        match_count,
        "every emitted Lean proof must verify cleanly: {payload}"
    );

    for rec in emitted {
        assert_eq!(rec["verified"], Value::Bool(true), "{rec}");
        assert!(rec.get("error").is_none(), "{rec}");
        let lean_path = Path::new(rec["lean_path"].as_str().unwrap());
        assert!(lean_path.is_file(), "missing {}", lean_path.display());
        let src = fs::read_to_string(lean_path).unwrap();
        assert!(
            check_lean_proof_soundness_tokens(&src).is_ok(),
            "unsound token in {}",
            lean_path.display()
        );
    }

    // At least one pair also emits a `.verus.rs` harness alongside `.lean`.
    assert!(
        emitted.iter().any(|r| {
            r["verus_path"]
                .as_str()
                .is_some_and(|p| Path::new(p).is_file())
        }),
        "expected .verus.rs harness alongside .lean proof: {payload}"
    );
}

#[test]
fn real_lean_kernel_verifies_all_scalar_types_ops_casts_match_and_bundle() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 14 kernel test");
    let scratch = ScratchDir::new("all-constructs");

    let pairs: &[(&str, &str, &str)] = &[
        (
            "demorgan_u32",
            "pub fn f(x: u32, lo: u32, hi: u32) -> bool { !(x < lo || x > hi) }",
            "pub fn g(v: u32, min: u32, max: u32) -> bool { v >= min && v <= max }",
        ),
        (
            "comm_add_i64",
            "pub fn f(a: i64, b: i64) -> i64 { a + b }",
            "pub fn g(x: i64, y: i64) -> i64 { y + x }",
        ),
        (
            "bitmask_shift_u32",
            "pub fn f(x: u32) -> u32 { (x >> 8u8) & 0xFF }",
            "pub fn g(v: u32) -> u32 { (v & 0xFF00) >> 8 }",
        ),
        (
            "if_branch_invert_i32",
            "pub fn f(x: i32, y: i32) -> i32 { if !(x < y) { x } else { y } }",
            "pub fn g(a: i32, b: i32) -> i32 { if a < b { b } else { a } }",
        ),
        (
            "let_norm_u64",
            "pub fn f(x: u64, y: u64) -> u64 { let a = x ^ y; let b = a ^ y; b }",
            "pub fn g(p: u64, q: u64) -> u64 { p }",
        ),
        (
            "casts_i8_u32_i16",
            "pub fn f(x: i8) -> u32 { x as u32 }",
            "pub fn g(y: i8) -> u32 { ((y as i16) as i32) as u32 }",
        ),
        (
            "bool_cast_and_match_usize",
            "pub fn f(flag: bool, x: usize) -> usize { let next = x + 1; match flag { true => next, false => x } }",
            "pub fn g(b: bool, v: usize) -> usize { v + (b as usize) }",
        ),
        (
            "match_int_ranges_isize",
            "pub fn f(x: isize) -> isize { match x { -1 => 0, 1 | 2 => 10, 3..=5 => 20, _ => x } }",
            "pub fn g(y: isize) -> isize { if y == -1 { 0 } else if y == 2 || y == 1 { 10 } else if y >= 3 && y <= 5 { 20 } else { y } }",
        ),
        (
            "div_rem_u16_comm",
            "pub fn f(a: u16, b: u16) -> u16 { (a / b) + (a % b) }",
            "pub fn g(x: u16, y: u16) -> u16 { (x % y) + (x / y) }",
        ),
        (
            "bitnot_and_neg_i8",
            "pub fn f(x: i8) -> i8 { !x }",
            "pub fn g(y: i8) -> i8 { (-y) - 1 }",
        ),
        (
            "keyword_params_u8",
            "pub fn f(end: u8, r#match: u8) -> u8 { !(end & r#match) }",
            "pub fn g(a: u8, b: u8) -> u8 { (!a) | (!b) }",
        ),
    ];

    for (tag, left_src, right_src) in pairs {
        let lean_src = synthesize_lean_equiv_theorem_from_str(left_src, right_src)
            .unwrap_or_else(|| panic!("synthesis failed for `{tag}`"));
        assert!(
            check_lean_proof_soundness_tokens(&lean_src).is_ok(),
            "unsound token in `{tag}`"
        );
        let lean_file = scratch.put(&format!("{tag}.lean"), &lean_src);
        let output = run_lean_check(&lean_bin, &lean_file);
        assert!(
            output.status.success(),
            "Lean 4 kernel rejected `{tag}`:\n--- source ---\n{lean_src}\n--- stderr ---\n{}\n--- stdout ---\n{}",
            String::from_utf8_lossy(&output.stderr),
            String::from_utf8_lossy(&output.stdout),
        );
        assert!(
            output.stderr.is_empty() && output.stdout.is_empty(),
            "expected zero warnings/output from Lean 4 for `{tag}`:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
    }

    // Also verify `synthesize_lean_equiv_bundle` compiles cleanly as a single module
    // containing multiple equivalence proofs without name collisions.
    let sources = vec![(
        "demo".to_owned(),
        "src/lib.rs".to_owned(),
        concat!(
            "pub fn add_a(a: u32, b: u32) -> u32 { a + b + 1 }\n",
            "pub fn add_b(x: u32, y: u32) -> u32 { 1 + (y + x) }\n",
            "pub fn range_a(x: u32, lo: u32, hi: u32) -> bool { !(x < lo || x > hi) }\n",
            "pub fn range_b(v: u32, min: u32, max: u32) -> bool { v >= min && v <= max }\n",
        )
        .to_owned(),
    )];
    let matches = find_algorithmic_equivalences(&sources, 3);
    assert!(matches.len() >= 2, "expected >=2 matches for bundle");
    let bundle_src = synthesize_lean_equiv_bundle(&matches);
    assert!(check_lean_proof_soundness_tokens(&bundle_src).is_ok());
    let bundle_file = scratch.put("Bundle.lean", &bundle_src);
    let bundle_out = run_lean_check(&lean_bin, &bundle_file);
    assert!(
        bundle_out.status.success(),
        "Lean 4 kernel rejected bundle:\n--- source ---\n{bundle_src}\n--- stderr ---\n{}\n--- stdout ---\n{}",
        String::from_utf8_lossy(&bundle_out.stderr),
        String::from_utf8_lossy(&bundle_out.stdout),
    );
}

#[test]
fn real_lean_kernel_rejects_non_equivalent_functions() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 14 negative test");
    let scratch = ScratchDir::new("negative");
    let lean_src = synthesize_lean_equiv_theorem_from_str(
        "pub fn sub_ab(a: i32, b: i32) -> i32 { a - b }",
        "pub fn sub_ba(a: i32, b: i32) -> i32 { b - a }",
    )
    .unwrap();
    assert!(check_lean_proof_soundness_tokens(&lean_src).is_ok());
    let lean_file = scratch.put("NonEquiv.lean", &lean_src);
    let out = run_lean_check(&lean_bin, &lean_file);
    assert!(
        !out.status.success(),
        "Lean 4 kernel MUST reject non-equivalent `a - b = b - a`:\n{lean_src}"
    );
}

#[test]
fn cli_emit_without_verify_and_verify_without_emit_error_handling() {
    let root = ScratchDir::new("cli-modes");
    root.put(
        "src/lib.rs",
        concat!(
            "pub fn f(x: u32, lo: u32, hi: u32) -> bool { !(x < lo || x > hi) }\n",
            "pub fn g(v: u32, min: u32, max: u32) -> bool { v >= min && v <= max }\n",
            "pub fn str_a(s: &str) -> bool { s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) }\n",
            "pub fn str_b(t: &str) -> bool { !t.bytes().any(|c| !matches!(c, b'0'..=b'9' | b'a'..=b'f')) }\n",
            "pub fn io_a(msg: &str) -> std::io::Error { std::io::Error::new(std::io::ErrorKind::InvalidData, if msg.is_empty() { \"empty\" } else { msg }) }\n",
            "pub fn io_b(err: &str) -> std::io::Error { std::io::Error::new(std::io::ErrorKind::InvalidData, if err.len() == 0 { \"empty\" } else { err }) }\n",
        ),
    );

    // 1. `--find-algo-equiv --verify-lake` without `--emit-lean-proofs` returns clear error.
    let err_out = exec_vein(&[
        "--json",
        "--find-algo-equiv",
        "--verify-lake",
        root.0.to_str().unwrap(),
    ]);
    assert!(!err_out.status.success());
    let stderr = String::from_utf8_lossy(&err_out.stderr);
    assert!(stderr.contains("--emit-lean-proofs"), "{stderr}");

    // 2. `--find-algo-equiv --emit-lean-proofs <DIR>` without `--verify-lake` writes files cleanly,
    //    emitting Lean proofs for scalar and `&str` matches while failing closed on `std::io::Error`.
    let out_dir = root.0.join("emitted-only");
    let report = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "4",
        "--find-algo-equiv",
        "--emit-lean-proofs",
        out_dir.to_str().unwrap(),
        root.0.to_str().unwrap(),
    ]));
    assert_eq!(report["mode"], "algo-equiv");
    assert_eq!(report["verified_count"], 0);
    let matches = report["matches"].as_array().unwrap();
    assert!(
        matches
            .iter()
            .any(|m| m["left_symbol"] == "f" && m["lean_proof"].is_string()),
        "scalar pair should carry lean_proof: {report}"
    );
    assert!(
        matches
            .iter()
            .any(|m| m["left_symbol"] == "str_a" && m["lean_proof"].is_string()),
        "&str byte-iterator pair should carry lean_proof: {report}"
    );
    assert!(
        matches
            .iter()
            .any(|m| m["left_symbol"] == "io_a" && m.get("lean_proof").is_none()),
        "impure std::io::Error pair must fail-closed and omit lean_proof: {report}"
    );
    let emitted = report["emitted_proofs"].as_array().unwrap();
    assert_eq!(emitted.len(), 2, "{report}");
    assert!(Path::new(emitted[0]["lean_path"].as_str().unwrap()).is_file());
    assert!(emitted[0].get("verified").is_none());
}
