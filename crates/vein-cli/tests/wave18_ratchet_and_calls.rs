//! Wave 18 formal verification & conservative indirect-call guard tests:
//! - Pure zero-I/O soundness token audit (`vein_core::extract::check_lean_proof_soundness`)
//!   on `proofs/VeinRatchetAndCalls.lean`.
//! - Real Lean 4 kernel typecheck (`lean proofs/VeinRatchetAndCalls.lean`) verifying exit 0
//!   with zero warnings and zero errors when Lean 4 is installed.
//! - Compiled `.olean` import + `#print axioms` verification for every theorem in
//!   `VeinRatchetAndCalls`, asserting zero `sorryAx` and only standard Lean 4 kernel axioms
//!   (`propext`, `Classical.choice`, `Quot.sound`).
//! - End-to-end Rust CLI tests of the conservative indirect-call / address-taken guard in
//!   `planner.rs` (safe flip, fail-closed `ManualExtractionPlan`, transitive address-taken
//!   ancestors, and zero false positives on direct-call functions).
//! - Executable Rust ratchet determinism & monotonicity checks matching Part A of
//!   `proofs/VeinRatchetAndCalls.lean`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vein_core::Analyzer;
use vein_core::config::RatchetPolicy;
use vein_core::extract::check_lean_proof_soundness;
use vein_core::index::{AnalysisConfig, CrossRepoPolicy};
use vein_core::ratchet::{BaselineSnapshot, diff_against_baseline};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

const ALLOWED_STANDARD_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

const CHECKED_THEOREMS: &[&str] = &[
    "VeinRatchetAndCalls.snapshot_from_list_perm_invariant",
    "VeinRatchetAndCalls.ratchet_passed_perm_invariant",
    "VeinRatchetAndCalls.ratchet_rejects_new_seam",
    "VeinRatchetAndCalls.ratchet_rejects_cluster_growth",
    "VeinRatchetAndCalls.ratchet_rejects_new_type_cluster",
    "VeinRatchetAndCalls.ratchet_monotone_under_resolution",
    "VeinRatchetAndCalls.ratchet_reflexive",
    "VeinRatchetAndCalls.delegation_preserves_acyclic",
    "VeinRatchetAndCalls.reach_run_to_syn_of_no_indirect_from",
    "VeinRatchetAndCalls.reach_run_to_syn_of_no_addr_taken_to",
    "VeinRatchetAndCalls.conservative_indirect_call_no_runtime_reach",
    "VeinRatchetAndCalls.conservative_indirect_call_preserves_runtime_acyclic",
    "VeinRatchetAndCalls.conservative_indirect_call_no_callers_preserves_runtime_acyclic",
    "VeinRatchetAndCalls.indirect_call_guard_symmetric_flip",
];

const MINIMAL_CARGO_TOML: &str = r#"[package]
name = "vein-wave18-fixture"
version = "0.1.0"
edition = "2024"
"#;

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vein-w18-ratchet-calls-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create scratch dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonicalize workspace root")
}

fn proof_file_path() -> PathBuf {
    repo_root().join("proofs/VeinRatchetAndCalls.lean")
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

fn build_lean_path(extra_dir: &Path) -> std::ffi::OsString {
    let mut entries = vec![extra_dir.to_path_buf()];
    if let Some(existing) = std::env::var_os("LEAN_PATH") {
        entries.extend(std::env::split_paths(&existing));
    }
    std::env::join_paths(entries).expect("join LEAN_PATH entries")
}

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent dirs");
    }
    fs::write(path, content).expect("write fixture file");
}

fn run_vein_json(args: &[&str]) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args(["--json", "--no-cache"])
        .args(args)
        .output()
        .expect("run vein binary");
    assert!(
        output.status.success(),
        "vein failed: stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).expect("parse vein JSON output")
}

fn run_cargo_test(dir: &Path) {
    let target_dir = dir.join("target-test");
    let output = Command::new("cargo")
        .arg("test")
        .current_dir(dir)
        .env("CARGO_TARGET_DIR", &target_dir)
        .output()
        .expect("run cargo test");
    assert!(
        output.status.success(),
        "cargo test failed in {}:\nstdout:\n{}\nstderr:\n{}",
        dir.display(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

/// Group `#print axioms` output into one normalized record per theorem, joining any
/// multi-line wrapped axiom lists (`[propext,\n Classical.choice,\n Quot.sound]`).
fn parse_axiom_records(stdout: &str) -> Vec<String> {
    let mut records: Vec<String> = Vec::new();
    for raw_line in stdout.lines() {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with('\'') {
            records.push(trimmed.to_owned());
        } else if let Some(last) = records.last_mut() {
            last.push(' ');
            last.push_str(trimmed);
        } else {
            records.push(trimmed.to_owned());
        }
    }
    records
}

// ---------------------------------------------------------------------------
// 1. Formal Lean 4 proof soundness token audit + kernel typecheck + axiom audit
// ---------------------------------------------------------------------------

#[test]
fn vein_ratchet_and_calls_proof_passes_soundness_token_guard() {
    let proof_path = proof_file_path();
    assert!(
        proof_path.is_file(),
        "missing formal proof file at {}",
        proof_path.display()
    );
    let src = fs::read_to_string(&proof_path).expect("read proofs/VeinRatchetAndCalls.lean");

    assert!(
        check_lean_proof_soundness(None, &src).is_ok(),
        "proofs/VeinRatchetAndCalls.lean failed check_lean_proof_soundness: {:?}",
        check_lean_proof_soundness(None, &src)
    );

    for required in [
        "namespace VeinRatchetAndCalls",
        "theorem snapshot_from_list_perm_invariant",
        "theorem ratchet_passed_perm_invariant",
        "theorem ratchet_rejects_new_seam",
        "theorem ratchet_rejects_cluster_growth",
        "theorem ratchet_monotone_under_resolution",
        "theorem conservative_indirect_call_no_runtime_reach",
        "theorem conservative_indirect_call_preserves_runtime_acyclic",
        "theorem indirect_call_guard_symmetric_flip",
    ] {
        assert!(
            src.contains(required),
            "expected `{required}` in {}",
            proof_path.display()
        );
    }
}

#[test]
fn vein_ratchet_and_calls_proof_typechecks_and_uses_only_standard_axioms() {
    let Some(lean_bin) = find_real_lean_binary() else {
        // Lean 4 is optional on machines without elan; soundness token test above still runs.
        return;
    };

    let proof_path = proof_file_path();
    let check_out = Command::new(&lean_bin)
        .arg(&proof_path)
        .output()
        .expect("invoke lean on proofs/VeinRatchetAndCalls.lean");
    let check_stdout = String::from_utf8_lossy(&check_out.stdout);
    let check_stderr = String::from_utf8_lossy(&check_out.stderr);
    assert!(
        check_out.status.success(),
        "lean failed on {} (status={}):\nstdout:\n{check_stdout}\nstderr:\n{check_stderr}",
        proof_path.display(),
        check_out.status
    );
    assert!(
        check_stdout.trim().is_empty(),
        "expected empty stdout when typechecking {}, got:\n{check_stdout}",
        proof_path.display()
    );
    assert!(
        check_stderr.trim().is_empty(),
        "expected zero warnings/errors on stderr when typechecking {}, got:\n{check_stderr}",
        proof_path.display()
    );

    let scratch = ScratchDir::new("axioms");
    let olean_path = scratch.path().join("VeinRatchetAndCalls.olean");
    let proofs_dir = proof_path.parent().expect("proofs parent dir");
    let compile_out = Command::new(&lean_bin)
        .arg("--root")
        .arg(proofs_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&proof_path)
        .output()
        .expect("compile VeinRatchetAndCalls.olean");
    assert!(
        compile_out.status.success(),
        "lean -o failed (status={}):\nstdout:\n{}\nstderr:\n{}",
        compile_out.status,
        String::from_utf8_lossy(&compile_out.stdout),
        String::from_utf8_lossy(&compile_out.stderr),
    );
    assert!(olean_path.is_file(), "expected {}", olean_path.display());

    let mut wrapper = String::from("import VeinRatchetAndCalls\n");
    for theorem in CHECKED_THEOREMS {
        wrapper.push_str("#print axioms ");
        wrapper.push_str(theorem);
        wrapper.push('\n');
    }
    let wrapper_path = scratch.path().join("CheckAxioms.lean");
    fs::write(&wrapper_path, &wrapper).expect("write CheckAxioms.lean");

    let axioms_out = Command::new(&lean_bin)
        .env("LEAN_PATH", build_lean_path(scratch.path()))
        .arg(&wrapper_path)
        .output()
        .expect("run lean #print axioms wrapper");
    let axioms_stdout = String::from_utf8_lossy(&axioms_out.stdout);
    let axioms_stderr = String::from_utf8_lossy(&axioms_out.stderr);
    assert!(
        axioms_out.status.success(),
        "axiom audit wrapper failed (status={}):\nstdout:\n{axioms_stdout}\nstderr:\n{axioms_stderr}",
        axioms_out.status
    );
    assert!(
        axioms_stderr.trim().is_empty(),
        "unexpected stderr from axiom audit:\n{axioms_stderr}"
    );
    assert!(
        !axioms_stdout.contains("sorryAx"),
        "forbidden `sorryAx` detected in #print axioms output:\n{axioms_stdout}"
    );

    let records = parse_axiom_records(&axioms_stdout);
    assert_eq!(
        records.len(),
        CHECKED_THEOREMS.len(),
        "expected one #print axioms record per theorem, got:\n{axioms_stdout}"
    );

    for (theorem, record) in CHECKED_THEOREMS.iter().zip(records.iter()) {
        let prefix = format!("'{theorem}' ");
        assert!(
            record.starts_with(&prefix),
            "expected axiom record for {theorem}, got: {record}"
        );
        if let Some(rest) = record.strip_prefix(&format!("'{theorem}' depends on axioms: [")) {
            let axioms_str = rest
                .strip_suffix(']')
                .unwrap_or_else(|| panic!("malformed axiom list record: {record}"));
            for axiom in axioms_str
                .split(',')
                .map(str::trim)
                .filter(|a| !a.is_empty())
            {
                assert!(
                    ALLOWED_STANDARD_AXIOMS.contains(&axiom),
                    "theorem {theorem} depends on non-standard axiom `{axiom}` in: {record}"
                );
            }
        } else {
            assert_eq!(
                *record,
                format!("'{theorem}' does not depend on any axioms"),
                "unexpected #print axioms format for {theorem}: {record}"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// 2. End-to-end Rust CLI tests for the conservative indirect-call guard
// ---------------------------------------------------------------------------

#[test]
fn rust_indirect_call_guard_fails_closed_when_both_fns_are_address_taken() {
    let scratch = ScratchDir::new("indirect-fail-closed");
    let crate_dir = scratch.path().join("indirect-crate");
    write_file(&crate_dir.join("Cargo.toml"), MINIMAL_CARGO_TOML);

    let lib_rs = r#"pub fn canon(x: u32, cb: fn(u32) -> u32) -> u32 {
    if x == 0 {
        return 1;
    }
    let mut acc = x.wrapping_mul(31);
    acc = acc.wrapping_add(7);
    cb(x - 1).wrapping_add(acc)
}

pub fn dup(n: u32, cb: fn(u32) -> u32) -> u32 {
    if n == 0 {
        return 1;
    }
    let mut total = n.wrapping_mul(31);
    total = total.wrapping_add(7);
    cb(n - 1).wrapping_add(total)
}

pub fn dispatch_table() -> [fn(u32, fn(u32) -> u32) -> u32; 2] {
    [canon, dup]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bump(v: u32) -> u32 {
        v.wrapping_add(1)
    }

    #[test]
    fn both_table_entries_work() {
        let fns = dispatch_table();
        assert_eq!(fns[0](4, bump), fns[1](4, bump));
    }
}
"#;
    write_file(&crate_dir.join("src/lib.rs"), lib_rs);

    let out = run_vein_json(&[
        "--min-tokens",
        "10",
        "--extract",
        crate_dir.to_str().expect("utf8 path"),
    ]);

    assert!(
        out["plan"]["actions"]
            .as_array()
            .expect("actions array")
            .is_empty(),
        "expected fail-closed 0 actions when both canon and dup are address-taken + indirect call:\n{out}"
    );
    let manual_plans = out["plan"]["manual_plans"]
        .as_array()
        .expect("manual_plans array");
    assert!(
        manual_plans.iter().any(|p| {
            p["reason"]["detail"]
                .as_str()
                .is_some_and(|d| d.contains("indirect-call") && d.contains("cycle"))
        }),
        "expected manual plan mentioning potential indirect-call cycle, got:\n{out}"
    );

    run_cargo_test(&crate_dir);
}

#[test]
fn rust_indirect_call_guard_flips_direction_when_only_dup_is_address_taken() {
    let scratch = ScratchDir::new("indirect-flip");
    let crate_dir = scratch.path().join("flip-crate");
    write_file(&crate_dir.join("Cargo.toml"), MINIMAL_CARGO_TOML);

    // `canon` and `dup` both call a fn-pointer parameter `cb(x)` and ONLY `dup` has its
    // address taken (`let f: fn(u32, fn(u32) -> u32) -> u32 = dup;`).
    // Vein refuses to delegate `dup -> canon` (which could close `dup -> canon -> cb(=dup)`)
    // and safely flips to `canon -> dup` (Theorem B4 `indirect_call_guard_symmetric_flip`).
    let lib_rs = r#"pub fn canon(x: u32, cb: fn(u32) -> u32) -> u32 {
    if x == 0 {
        return 1;
    }
    let mut acc = x.wrapping_mul(19);
    acc = acc.wrapping_add(5);
    cb(x - 1).wrapping_add(acc)
}

pub fn dup(n: u32, cb: fn(u32) -> u32) -> u32 {
    if n == 0 {
        return 1;
    }
    let mut total = n.wrapping_mul(19);
    total = total.wrapping_add(5);
    cb(n - 1).wrapping_add(total)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bump(v: u32) -> u32 {
        v.wrapping_add(2)
    }

    #[test]
    fn dup_fn_pointer_and_canon_agree() {
        let f: fn(u32, fn(u32) -> u32) -> u32 = dup;
        assert_eq!(canon(5, bump), f(5, bump));
    }
}
"#;
    write_file(&crate_dir.join("src/lib.rs"), lib_rs);

    let out = run_vein_json(&[
        "--min-tokens",
        "10",
        "--extract",
        "--apply",
        "--verify",
        crate_dir.to_str().expect("utf8 path"),
    ]);

    let actions = out["plan"]["actions"].as_array().expect("actions array");
    assert_eq!(actions.len(), 1, "{out}");
    assert_eq!(actions[0]["canonical"]["symbol"], "dup", "{out}");
    assert_eq!(actions[0]["duplicate"]["symbol"], "canon", "{out}");
    assert_eq!(out["outcomes"][0]["status"], "applied", "{out}");
    assert_eq!(out["outcomes"][0]["verified"], true, "{out}");

    let rewritten = fs::read_to_string(crate_dir.join("src/lib.rs")).expect("read rewritten lib");
    assert!(rewritten.contains("self::dup(x, cb)"), "{rewritten}");
    assert!(!rewritten.contains("self::canon"), "{rewritten}");

    run_cargo_test(&crate_dir);
}

// ---------------------------------------------------------------------------
// 3. Executable Rust ratchet determinism & monotonicity checks (Part A)
// ---------------------------------------------------------------------------

#[test]
fn ratchet_snapshot_and_verdict_satisfy_formal_determinism_and_monotonicity() {
    let fn_a = r#"pub fn compute_a(x: u32, y: u32) -> u32 {
    let mut acc = x.wrapping_mul(13).wrapping_add(y);
    for i in 0..4u32 {
        acc = acc.wrapping_add(i.wrapping_mul(3));
    }
    acc ^ y.rotate_left(1)
}
"#;
    let fn_b = r#"pub fn classify_words(words: &[&str]) -> usize {
    let mut score = 0usize;
    for word in words {
        if word.len() > 4 && word.starts_with('a') {
            score = score.saturating_add(word.len() * 2);
        } else if word.is_empty() {
            score = score.saturating_sub(1);
        } else {
            score = score.saturating_add(1);
        }
    }
    score
}
"#;

    let run_report = |files: &[(&str, &str, &str)]| {
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 10,
            min_shared_shingles: 2,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..AnalysisConfig::default()
        });
        for (repo, path, src) in files {
            analyzer.ingest_source(repo, path, src);
        }
        analyzer.finish()
    };

    let base_report = run_report(&[("r1", "src/lib.rs", fn_a), ("r2", "src/lib.rs", fn_a)]);
    let mut reversed_report = base_report.clone();
    reversed_report.matches.reverse();
    reversed_report.clusters.reverse();
    for c in &mut reversed_report.clusters {
        c.members.reverse();
    }

    // Theorem A1: permutation invariance of BaselineSnapshot.
    let base_snap = BaselineSnapshot::from_report(&base_report);
    let rev_snap = BaselineSnapshot::from_report(&reversed_report);
    assert_eq!(base_snap, rev_snap);

    // Theorem A2: new seam rejected under zero budget.
    let both = format!("{fn_a}\n{fn_b}");
    let regressed_seam = run_report(&[("r1", "src/lib.rs", &both), ("r2", "src/lib.rs", &both)]);
    let diff_new = diff_against_baseline(&base_snap, &regressed_seam, &RatchetPolicy::default());
    assert!(!diff_new.passed, "{}", diff_new.summary);
    assert!(!diff_new.new_matches.is_empty());

    // Theorem A3: cluster growth rejected when fail_on_cluster_growth = true.
    let grown_cluster = run_report(&[
        ("r1", "src/lib.rs", fn_a),
        ("r2", "src/lib.rs", fn_a),
        ("r3", "src/lib.rs", fn_a),
    ]);
    let diff_growth = diff_against_baseline(&base_snap, &grown_cluster, &RatchetPolicy::default());
    assert!(!diff_growth.passed, "{}", diff_growth.summary);
    assert!(!diff_growth.grown_clusters.is_empty());

    // Theorem A4: monotonicity under resolution.
    let resolved = run_report(&[("r1", "src/lib.rs", fn_a), ("r2", "src/lib.rs", fn_b)]);
    let diff_resolved = diff_against_baseline(&base_snap, &resolved, &RatchetPolicy::default());
    assert!(diff_resolved.passed, "{}", diff_resolved.summary);
    assert!(diff_resolved.new_matches.is_empty());
    assert!(diff_resolved.grown_clusters.is_empty());
    assert!(diff_resolved.resolved_match_count > 0);
}

#[test]
fn cli_scorecard_enforces_line_integrity_and_non_ws_bytes_ceilings() {
    let vein = env!("CARGO_BIN_EXE_vein");
    let scratch = ScratchDir::new("line-integrity");
    let repo = scratch.path().join("demo");
    fs::create_dir_all(repo.join("src")).unwrap();
    fs::write(repo.join("Cargo.toml"), MINIMAL_CARGO_TOML).unwrap();

    let clean_src = r#"/// Long doc comment over 120 characters explaining why this module exists and intentionally containing pub struct Fake1 {} pub struct Fake2 {}.
#[doc = "```compile_fail\npub struct FakeA {} pub struct FakeB {}\n```"]
pub fn add(a: u64, b: u64) -> u64 {
    a.wrapping_add(b)
}
"#;
    fs::write(repo.join("src/lib.rs"), clean_src).unwrap();
    let cfg_path = scratch.path().join(".vein.toml");
    fs::write(
        &cfg_path,
        r#"[ratchet]
max_code_line_length = 100
max_items_per_line = 1
max_non_ws_bytes = 500
"#,
    )
    .unwrap();

    // 1. Clean code passes both JSON and human --scorecard.
    let ok_json = Command::new(vein)
        .args(["--no-cache", "--config"])
        .arg(&cfg_path)
        .args(["--scorecard", "--json"])
        .arg(&repo)
        .output()
        .expect("run vein --scorecard --json");
    assert!(
        ok_json.status.success(),
        "clean repo should pass: stdout={} stderr={}",
        String::from_utf8_lossy(&ok_json.stdout),
        String::from_utf8_lossy(&ok_json.stderr)
    );
    let card: Value = serde_json::from_slice(&ok_json.stdout).expect("valid scorecard JSON");
    assert_eq!(card["ratchet_passed"], true);
    assert_eq!(card["line_packing_violations"], 0);
    assert!(card["non_ws_bytes"].as_u64().unwrap() > 0);
    assert!(card["max_code_line_length_observed"].as_u64().unwrap() <= 100);

    let ok_human = Command::new(vein)
        .args(["--no-cache", "--config"])
        .arg(&cfg_path)
        .arg("--scorecard")
        .arg(&repo)
        .output()
        .expect("run vein --scorecard");
    assert!(ok_human.status.success());
    let human_stdout = String::from_utf8_lossy(&ok_human.stdout);
    assert!(human_stdout.contains("non_ws_bytes="), "{human_stdout}");
    assert!(
        human_stdout.contains("max_code_line_length_observed="),
        "{human_stdout}"
    );
    assert!(
        human_stdout.contains("line_packing_violations=0"),
        "{human_stdout}"
    );

    // 2. Horizontally minified long code line fails with E_VEIN_LINE_PACKING.
    let long_src = "pub fn compute(a: u64, b: u64, c: u64, d: u64) -> u64 { let x = a.wrapping_add(b); let y = c.wrapping_mul(d); x.wrapping_sub(y) }\n";
    fs::write(repo.join("src/lib.rs"), long_src).unwrap();
    let fail_long = Command::new(vein)
        .args(["--no-cache", "--config"])
        .arg(&cfg_path)
        .args(["--scorecard", "--json"])
        .arg(&repo)
        .output()
        .expect("run vein long line");
    assert!(!fail_long.status.success(), "long code line must fail");
    let stderr = String::from_utf8_lossy(&fail_long.stderr);
    assert!(stderr.contains("E_VEIN_LINE_PACKING"), "{stderr}");
    let long_card: Value = serde_json::from_slice(&fail_long.stdout).unwrap();
    assert_eq!(long_card["ratchet_passed"], false);
    assert_eq!(long_card["line_packing_violations"], 1);

    // 3. Multi-item single line fails with E_VEIN_MULTI_ITEM_LINE.
    fs::write(repo.join("src/lib.rs"), "pub struct A {} pub struct B {}\n").unwrap();
    let fail_multi = Command::new(vein)
        .args(["--no-cache", "--config"])
        .arg(&cfg_path)
        .args(["--scorecard", "--json"])
        .arg(&repo)
        .output()
        .expect("run vein multi-item");
    assert!(!fail_multi.status.success(), "multi-item line must fail");
    let stderr_multi = String::from_utf8_lossy(&fail_multi.stderr);
    assert!(
        stderr_multi.contains("E_VEIN_MULTI_ITEM_LINE"),
        "{stderr_multi}"
    );

    // 4. Exceeding max_non_ws_bytes fails with E_VEIN_NON_WS_BYTES_CEILING.
    fs::write(repo.join("src/lib.rs"), clean_src).unwrap();
    fs::write(&cfg_path, "[ratchet]\nmax_non_ws_bytes = 10\n").unwrap();
    let fail_bytes = Command::new(vein)
        .args(["--no-cache", "--config"])
        .arg(&cfg_path)
        .args(["--scorecard", "--json"])
        .arg(&repo)
        .output()
        .expect("run vein max_non_ws_bytes");
    assert!(
        !fail_bytes.status.success(),
        "exceeding max_non_ws_bytes must fail"
    );
    let stderr_bytes = String::from_utf8_lossy(&fail_bytes.stderr);
    assert!(
        stderr_bytes.contains("E_VEIN_NON_WS_BYTES_CEILING"),
        "{stderr_bytes}"
    );
}
