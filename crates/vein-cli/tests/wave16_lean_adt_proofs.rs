//! End-to-end Wave 16 Lean 4 ADT equivalence proof synthesizer tests:
//! - Live Lean 4.36.0 kernel verification (zero errors, zero warnings, zero `sorry`/`axiom`)
//!   for `Option<T>`, `Result<T, E>`, `?` propagation, tuples `(T1, T2, ...)`, nested ADTs
//!   like `Option<(u32, bool)>`, `char`, `()`, and pure Rust std methods (`is_some`, `is_none`,
//!   `unwrap_or`, `unwrap_or_else`, `ok_or`, `is_ok`, `is_err`, `ok`, `err`, `min`, `max`,
//!   `clamp`, `saturating_add`, `saturating_sub`, `checked_add`, `checked_sub`).
//! - Negative soundness tests: non-equivalent `Option`/`Result`/tuple functions MUST be
//!   rejected by the real Lean 4 kernel.
//! - Full CLI `--find-algo-equiv --emit-lean-proofs <DIR> --verify-lake` test on an ADT
//!   Rust fixture.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vein_core::extract::{
    check_lean_proof_soundness_tokens, synthesize_lean_equiv_theorem_from_str,
};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vein-w16-lean-adt-{tag}-{}-{seq}",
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

fn assert_lean_kernel_accepts_pair(
    lean_bin: &Path,
    scratch: &ScratchDir,
    tag: &str,
    left_src: &str,
    right_src: &str,
) {
    let lean_src = synthesize_lean_equiv_theorem_from_str(left_src, right_src)
        .unwrap_or_else(|| panic!("synthesis failed for `{tag}`"));
    assert!(
        check_lean_proof_soundness_tokens(&lean_src).is_ok(),
        "unsound token in `{tag}`:\n{lean_src}"
    );
    let lean_file = scratch.put(&format!("{tag}.lean"), &lean_src);
    let output = run_lean_check(lean_bin, &lean_file);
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

#[test]
fn real_lean_kernel_verifies_option_and_result_equivalences() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 16 ADT tests");
    let scratch = ScratchDir::new("option-result");

    let pairs: &[(&str, &str, &str)] = &[
        (
            "opt_if_let_vs_unwrap_or",
            "pub fn f(x: Option<u32>, d: u32) -> u32 { if let Some(v) = x { v } else { d } }",
            "pub fn g(x: Option<u32>, d: u32) -> u32 { x.unwrap_or(d) }",
        ),
        (
            "opt_let_else_vs_unwrap_or_else",
            "pub fn f(x: Option<u32>, d: u32) -> u32 { let Some(v) = x else { return d + 1; }; v }",
            "pub fn g(x: Option<u32>, d: u32) -> u32 { x.unwrap_or_else(|| 1 + d) }",
        ),
        (
            "opt_is_some_vs_not_is_none",
            "pub fn f(x: Option<u32>) -> bool { x.is_some() }",
            "pub fn g(x: Option<u32>) -> bool { !x.is_none() }",
        ),
        (
            "opt_is_some_vs_match",
            "pub fn f(x: Option<u32>) -> bool { x.is_some() }",
            "pub fn g(x: Option<u32>) -> bool { match x { Some(_) => true, None => false } }",
        ),
        (
            "opt_ok_or_vs_match",
            "pub fn f(x: Option<u32>, e: u8) -> Result<u32, u8> { x.ok_or(e) }",
            "pub fn g(x: Option<u32>, e: u8) -> Result<u32, u8> { match x { Some(v) => Ok(v), None => Err(e) } }",
        ),
        (
            "res_match_vs_ok",
            "pub fn f(r: Result<u32, bool>) -> Option<u32> { match r { Ok(v) => Some(v), Err(_) => None } }",
            "pub fn g(r: Result<u32, bool>) -> Option<u32> { r.ok() }",
        ),
        (
            "res_if_let_err_vs_err",
            "pub fn f(r: Result<u32, bool>) -> Option<bool> { if let Err(e) = r { Some(e) } else { None } }",
            "pub fn g(r: Result<u32, bool>) -> Option<bool> { r.err() }",
        ),
        (
            "res_is_ok_vs_not_is_err",
            "pub fn f(r: Result<u32, u8>) -> bool { r.is_ok() }",
            "pub fn g(r: Result<u32, u8>) -> bool { !r.is_err() }",
        ),
        (
            "res_if_let_ok_vs_unwrap_or",
            "pub fn f(r: Result<u32, u8>, d: u32) -> u32 { if let Ok(v) = r { v } else { d } }",
            "pub fn g(r: Result<u32, u8>, d: u32) -> u32 { r.unwrap_or(d) }",
        ),
        (
            "res_try_propagation_vs_explicit_match",
            "pub fn f(a: Result<u32, u8>, b: Result<u32, u8>) -> Result<u32, u8> { let x = a?; let y = b?; Ok(x + y) }",
            "pub fn g(a: Result<u32, u8>, b: Result<u32, u8>) -> Result<u32, u8> { match a { Ok(x) => match b { Ok(y) => Ok(y + x), Err(e) => Err(e) }, Err(e) => Err(e) } }",
        ),
        (
            "res_try_inline_expr_vs_explicit_match",
            "pub fn f(a: Result<u32, u8>, b: Result<u32, u8>) -> Result<u32, u8> { Ok(a? ^ b?) }",
            "pub fn g(a: Result<u32, u8>, b: Result<u32, u8>) -> Result<u32, u8> { match a { Err(e) => Err(e), Ok(x) => match b { Err(e) => Err(e), Ok(y) => Ok(y ^ x) } } }",
        ),
        (
            "opt_try_propagation_vs_match",
            "pub fn f(a: Option<u32>, b: Option<u32>) -> Option<u32> { Some(a? + b?) }",
            "pub fn g(a: Option<u32>, b: Option<u32>) -> Option<u32> { match a { Some(x) => match b { Some(y) => Some(y + x), None => None }, None => None } }",
        ),
    ];

    for (tag, left_src, right_src) in pairs {
        assert_lean_kernel_accepts_pair(&lean_bin, &scratch, tag, left_src, right_src);
    }
}

#[test]
fn real_lean_kernel_verifies_tuples_nested_adts_and_pure_scalar_methods() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 16 ADT tests");
    let scratch = ScratchDir::new("tuples-methods");

    let pairs: &[(&str, &str, &str)] = &[
        (
            "tuple_swap_destructure_vs_proj",
            "pub fn f(p: (u32, u32)) -> (u32, u32) { let (a, b) = p; (b, a) }",
            "pub fn g(p: (u32, u32)) -> (u32, u32) { (p.1, p.0) }",
        ),
        (
            "triple_reorder",
            "pub fn f(t: (u32, u16, bool)) -> (bool, u32, u16) { let (a, b, c) = t; (c, a, b) }",
            "pub fn g(t: (u32, u16, bool)) -> (bool, u32, u16) { (t.2, t.0, t.1) }",
        ),
        (
            "tuple_match_with_xor",
            "pub fn f(p: (u32, u32)) -> (u32, u32) { match p { (a, b) => (a ^ b, b & a) } }",
            "pub fn g(p: (u32, u32)) -> (u32, u32) { (p.1 ^ p.0, p.0 & p.1) }",
        ),
        (
            "nested_option_tuple",
            "pub fn f(x: Option<(u32, bool)>) -> Option<(u32, bool)> { match x { Some((v, flag)) => Some((v ^ 1, !flag)), None => None } }",
            "pub fn g(x: Option<(u32, bool)>) -> Option<(u32, bool)> { if let Some(p) = x { Some((1 ^ p.0, if p.1 { false } else { true })) } else { None } }",
        ),
        (
            "scalar_min_vs_if",
            "pub fn f(a: u32, b: u32) -> u32 { a.min(b) }",
            "pub fn g(a: u32, b: u32) -> u32 { if a <= b { a } else { b } }",
        ),
        (
            "scalar_max_comm_i32",
            "pub fn f(a: i32, b: i32) -> i32 { a.max(b) }",
            "pub fn g(a: i32, b: i32) -> i32 { if a < b { b } else { a } }",
        ),
        (
            "scalar_clamp_vs_if_chain",
            "pub fn f(x: i32, lo: i32, hi: i32) -> i32 { x.clamp(lo, hi) }",
            "pub fn g(x: i32, lo: i32, hi: i32) -> i32 { if x < lo { lo } else if x > hi { hi } else { x } }",
        ),
        (
            "u32_saturating_add_comm",
            "pub fn f(a: u32, b: u32) -> u32 { a.saturating_add(b) }",
            "pub fn g(a: u32, b: u32) -> u32 { b.saturating_add(a) }",
        ),
        (
            "u32_saturating_add_vs_manual_overflow_guard",
            "pub fn f(a: u32, b: u32) -> u32 { a.saturating_add(b) }",
            "pub fn g(a: u32, b: u32) -> u32 { if a > u32::MAX - b { u32::MAX } else { a + b } }",
        ),
        (
            "u32_saturating_sub_vs_if",
            "pub fn f(a: u32, b: u32) -> u32 { a.saturating_sub(b) }",
            "pub fn g(a: u32, b: u32) -> u32 { if a < b { 0 } else { a - b } }",
        ),
        (
            "i32_saturating_add_comm",
            "pub fn f(a: i32, b: i32) -> i32 { a.saturating_add(b) }",
            "pub fn g(a: i32, b: i32) -> i32 { b.saturating_add(a) }",
        ),
        (
            "i32_saturating_sub_zero_identity",
            "pub fn f(a: i32) -> i32 { a.saturating_sub(0) }",
            "pub fn g(a: i32) -> i32 { a }",
        ),
        (
            "u32_checked_add_comm",
            "pub fn f(a: u32, b: u32) -> Option<u32> { a.checked_add(b) }",
            "pub fn g(a: u32, b: u32) -> Option<u32> { b.checked_add(a) }",
        ),
        (
            "u32_checked_sub_vs_if",
            "pub fn f(a: u32, b: u32) -> Option<u32> { a.checked_sub(b) }",
            "pub fn g(a: u32, b: u32) -> Option<u32> { if a >= b { Some(a - b) } else { None } }",
        ),
        (
            "i32_checked_add_comm",
            "pub fn f(a: i32, b: i32) -> Option<i32> { a.checked_add(b) }",
            "pub fn g(a: i32, b: i32) -> Option<i32> { b.checked_add(a) }",
        ),
        (
            "i16_checked_sub_zero_is_some",
            "pub fn f(a: i16) -> Option<i16> { a.checked_sub(0) }",
            "pub fn g(a: i16) -> Option<i16> { Some(a) }",
        ),
        (
            "char_ascii_lower_demorgan",
            "pub fn f(c: char) -> bool { !(c < 'a' || c > 'z') }",
            "pub fn g(c: char) -> bool { c >= 'a' && c <= 'z' }",
        ),
        (
            "unit_identity",
            "pub fn f(u: ()) -> () { u }",
            "pub fn g(_: ()) -> () { () }",
        ),
    ];

    for (tag, left_src, right_src) in pairs {
        assert_lean_kernel_accepts_pair(&lean_bin, &scratch, tag, left_src, right_src);
    }
}

#[test]
fn real_lean_kernel_rejects_non_equivalent_adt_functions() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 16 negative test");
    let scratch = ScratchDir::new("negative");

    let bad_pairs: &[(&str, &str, &str)] = &[
        (
            "non_equiv_option_unwrap_or",
            "pub fn f(x: Option<u32>, d: u32) -> u32 { x.unwrap_or(d) }",
            "pub fn g(x: Option<u32>, d: u32) -> u32 { x.unwrap_or(d + 1) }",
        ),
        (
            "non_equiv_option_is_some_vs_is_none",
            "pub fn f(x: Option<u32>) -> bool { x.is_some() }",
            "pub fn g(x: Option<u32>) -> bool { x.is_none() }",
        ),
        (
            "non_equiv_result_ok_vs_none",
            "pub fn f(r: Result<u32, bool>) -> Option<u32> { r.ok() }",
            "pub fn g(_r: Result<u32, bool>) -> Option<u32> { None }",
        ),
        (
            "non_equiv_tuple_swap_vs_id",
            "pub fn f(p: (u32, u32)) -> (u32, u32) { (p.1, p.0) }",
            "pub fn g(p: (u32, u32)) -> (u32, u32) { (p.0, p.1) }",
        ),
        (
            "non_equiv_checked_sub_order",
            "pub fn f(a: u32, b: u32) -> Option<u32> { a.checked_sub(b) }",
            "pub fn g(a: u32, b: u32) -> Option<u32> { b.checked_sub(a) }",
        ),
    ];

    for (tag, left_src, right_src) in bad_pairs {
        let lean_src = synthesize_lean_equiv_theorem_from_str(left_src, right_src)
            .unwrap_or_else(|| panic!("expected Lean theorem synthesis for negative `{tag}`"));
        assert!(check_lean_proof_soundness_tokens(&lean_src).is_ok());
        let lean_file = scratch.put(&format!("{tag}.lean"), &lean_src);
        let out = run_lean_check(&lean_bin, &lean_file);
        assert!(
            !out.status.success(),
            "Lean 4 kernel MUST reject non-equivalent ADT pair `{tag}`:\n{lean_src}"
        );
    }
}

#[test]
fn cli_find_algo_equiv_emits_and_kernel_verifies_adt_rust_fixture() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 16 CLI test");
    assert!(lean_bin.is_file());

    let root = ScratchDir::new("cli-adt");
    root.put(
        "src/lib.rs",
        concat!(
            "pub fn unwrap_if_let(x: Option<u32>, d: u32) -> u32 {\n",
            "    if let Some(v) = x {\n",
            "        v\n",
            "    } else {\n",
            "        d\n",
            "    }\n",
            "}\n\n",
            "pub fn unwrap_method(opt: Option<u32>, fallback: u32) -> u32 {\n",
            "    opt.unwrap_or(fallback)\n",
            "}\n\n",
            "pub fn unwrap_match(val: Option<u32>, def: u32) -> u32 {\n",
            "    match val {\n",
            "        Some(n) => n,\n",
            "        None => def,\n",
            "    }\n",
            "}\n\n",
            "pub fn positive_opt_match(x: Option<u32>) -> bool {\n",
            "    match x {\n",
            "        Some(v) => v > 10,\n",
            "        None => false,\n",
            "    }\n",
            "}\n\n",
            "pub fn positive_opt_combinator(opt: Option<u32>) -> bool {\n",
            "    opt.is_some_and(|n| !(n <= 10))\n",
            "}\n",
        ),
    );

    let proof_dir = root.0.join("adt-proofs");
    let out = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args([
            "--no-cache",
            "--json",
            "--min-tokens",
            "3",
            "--find-algo-equiv",
            "--emit-lean-proofs",
            proof_dir.to_str().unwrap(),
            "--verify-lake",
            root.0.to_str().unwrap(),
        ])
        .output()
        .unwrap();

    assert!(
        out.status.success(),
        "vein CLI failed (status={}):\nstdout: {}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );

    let payload: Value = serde_json::from_slice(&out.stdout).expect("valid JSON stdout");
    assert_eq!(payload["mode"], "algo-equiv");
    let match_count = payload["match_count"].as_u64().unwrap();
    assert!(
        match_count >= 2,
        "expected >=2 ADT algorithmic equivalence pairs: {payload}"
    );

    let emitted = payload["emitted_proofs"]
        .as_array()
        .expect("emitted_proofs array in JSON");
    assert_eq!(emitted.len() as u64, match_count, "{payload}");
    assert_eq!(
        payload["verified_count"].as_u64().unwrap(),
        match_count,
        "every emitted ADT Lean proof must verify cleanly: {payload}"
    );

    for rec in emitted {
        assert_eq!(rec["verified"], Value::Bool(true), "{rec}");
        assert!(rec.get("error").is_none(), "{rec}");
        let lean_path = Path::new(rec["lean_path"].as_str().unwrap());
        assert!(lean_path.is_file(), "missing {}", lean_path.display());
        let src = fs::read_to_string(lean_path).unwrap();
        assert!(
            src.contains("(Option UInt32)"),
            "expected ADT Lean type in emitted proof:\n{src}"
        );
        assert!(
            check_lean_proof_soundness_tokens(&src).is_ok(),
            "unsound token in {}",
            lean_path.display()
        );
    }
}
