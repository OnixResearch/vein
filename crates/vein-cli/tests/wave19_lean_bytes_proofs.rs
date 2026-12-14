//! End-to-end Wave 19 Lean 4 equivalence proof tests for `&str`/`&[u8]` byte-slice
//! predicates, same-file `const` resolution, pure helper inlining, `strip_prefix`,
//! `u32::try_from` + `.map_or`, and fast bundle kernel verification on real Lean 4.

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
            "vein-w19-lean-bytes-{tag}-{}-{seq}",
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
fn real_lean_kernel_verifies_str_bytes_strip_prefix_for_loop_and_try_from() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 19 kernel test");
    let scratch = ScratchDir::new("bytes-direct");

    let pairs: &[(&str, &str, &str)] = &[
        (
            "blake3_hexdigit_vs_range_contains",
            "pub fn a(value: &str) -> bool { value.len() == 64 && value.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) }",
            "pub fn b(v: &str) -> bool { v.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) && 64 == v.len() }",
        ),
        (
            "blake3_for_loop_vs_matches_macro",
            "pub fn a(s: &str) -> bool { if s.len() != 64 { return false; } for b in s.bytes() { if !(b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) { return false; } } true }",
            "pub fn b(t: &str) -> bool { t.len() == 64 && t.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')) }",
        ),
        (
            "all_vs_not_any_not",
            "pub fn a(s: &str) -> bool { s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }",
            "pub fn b(t: &str) -> bool { !t.bytes().any(|c| !(c.is_ascii_hexdigit() && !c.is_ascii_uppercase())) }",
        ),
        (
            "strip_prefix_is_some_and_vs_match",
            "pub fn a(value: &str, prefix: &str) -> bool { value.strip_prefix(prefix).is_some_and(|d| d.len() == 64 && d.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))) }",
            "pub fn b(s: &str, p: &str) -> bool { match s.strip_prefix(p) { Some(d) => d.len() == 64 && d.bytes().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()), None => false } }",
        ),
        (
            "nonzero_blake3_record",
            "pub fn a(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) && v.bytes().any(|b| b != b'0') }",
            "pub fn b(s: &str) -> bool { s.len() == 64 && s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) && s.bytes().any(|c| c != b'0') }",
        ),
        (
            "slice_is_empty_vs_len_zero",
            "pub fn a(xs: &[u8]) -> bool { xs.is_empty() }",
            "pub fn b(ys: &[u8]) -> bool { ys.len() == 0 }",
        ),
        (
            "u32_try_from_map_or",
            "pub fn a(count: usize, limit: u32) -> bool { u32::try_from(count).map_or(true, |v| v > limit) }",
            "pub fn b(n: usize, max: u32) -> bool { n > (max as usize) }",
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
    }

    // Negative soundness check: uppercase-allowing hex != lowercase-only hex MUST fail Lean 4 kernel!
    let unsound_src = synthesize_lean_equiv_theorem_from_str(
        "pub fn any_hex(s: &str) -> bool { s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()) }",
        "pub fn lower_hex(s: &str) -> bool { s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) }",
    )
    .expect("should synthesize candidate theorem");
    let bad_file = scratch.put("BadHex.lean", &unsound_src);
    let bad_out = run_lean_check(&lean_bin, &bad_file);
    assert!(
        !bad_out.status.success(),
        "Lean 4 kernel MUST reject non-equivalent hex predicates:\n{unsound_src}"
    );
}

#[test]
fn cli_unifies_consts_and_helpers_across_files_and_verifies_bundle_in_lean() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 19 CLI test");
    assert!(lean_bin.is_file());

    let root = ScratchDir::new("cli-mantle-style");
    root.put(
        "crates/a/src/lib.rs",
        concat!(
            "const BLAKE3_HEX_CHARS: usize = 64;\n",
            "pub fn valid_digest(value: &str) -> bool {\n",
            "    value.len() == BLAKE3_HEX_CHARS && value.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
            "}\n",
        ),
    );
    root.put(
        "crates/b/src/lib.rs",
        concat!(
            "const BLAKE3_HEX_LENGTH_CHARS: usize = 64;\n",
            "pub fn is_lower_blake3(value: &str) -> bool {\n",
            "    value.len() == BLAKE3_HEX_LENGTH_CHARS && value.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))\n",
            "}\n",
        ),
    );
    root.put(
        "crates/c/src/lib.rs",
        concat!(
            "const BLAKE3_HEX_LENGTH: usize = 64;\n",
            "fn is_lower_hex(value: &str, length: usize) -> bool {\n",
            "    value.len() == length && value.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))\n",
            "}\n",
            "pub fn is_blake3(value: &str) -> bool {\n",
            "    is_lower_hex(value, BLAKE3_HEX_LENGTH)\n",
            "}\n",
        ),
    );
    root.put(
        "crates/d/src/lib.rs",
        concat!(
            "pub fn literal_digest(s: &str) -> bool {\n",
            "    if s.len() != 64 {\n",
            "        return false;\n",
            "    }\n",
            "    for b in s.bytes() {\n",
            "        if !(b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) {\n",
            "            return false;\n",
            "        }\n",
            "    }\n",
            "    true\n",
            "}\n",
        ),
    );

    let proof_dir = root.0.join("lean-proofs");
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

    let payload = parse_stdout_json(&out);
    assert_eq!(payload["mode"], "algo-equiv");
    // All 4 distinct crates (4 choose 2 = 6 pairs) must unify into one equivalence class!
    let match_count = payload["match_count"].as_u64().unwrap();
    assert_eq!(
        match_count, 6,
        "expected all 4 crates (6 pairs) unified: {payload}"
    );
    assert_eq!(
        payload["verified_count"].as_u64().unwrap(),
        6,
        "all 6 cross-crate Lean 4 proofs must verify with zero sorry: {payload}"
    );
    let emitted = payload["emitted_proofs"].as_array().unwrap();
    assert_eq!(emitted.len(), 6, "{payload}");
    for rec in emitted {
        assert_eq!(rec["verified"], Value::Bool(true), "{rec}");
        let lean_path = Path::new(rec["lean_path"].as_str().unwrap());
        assert!(lean_path.is_file(), "missing {}", lean_path.display());
    }
    // Verify no temporary bundle file was left behind in `proof_dir`.
    let entries: Vec<String> = fs::read_dir(&proof_dir)
        .unwrap()
        .filter_map(|e| e.ok())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();
    assert!(
        entries
            .iter()
            .all(|name| !name.starts_with(".vein_bundle_verify")),
        "temp bundle file leaked: {entries:?}"
    );
}
