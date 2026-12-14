//! End-to-end Wave 21 live Lean 4.36.0 integration tests for:
//! 1. Path-component & identifier validators (`is_ascii_*`, byte-slice `.contains(&b)`,
//!    `s.split('/')` + `.all`/`.any`/early-return `for`, guarded slice first/tail checks,
//!    and fail-closed unguarded indexing).
//! 2. Overflow & checked-arithmetic lowering (`u32::try_from` + `.map_or` vs `match` / `.ok()`,
//!    `checked_add`, `checked_sub`, `saturating_add`, `saturating_sub`).
//! 3. Single-file flat `struct` + `enum` admission functions (`NarSummaryFacts<'_> ->
//!    Result<(), OutputBlocker>`, enum `match`, 1-field tuple variants, negative soundness check
//!    rejecting a dropped blocker check, and fail-closed mismatched ADT definitions).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use vein_core::algo_equiv::find_algorithmic_equivalences;
use vein_core::extract::{
    LeanSynthesisContext, check_lean_proof_soundness_tokens, synthesize_lean_equiv_theorem_from_str,
};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vein-w21-path-adt-{tag}-{}-{seq}",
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

fn assert_lean_verifies(lean_bin: &Path, scratch: &ScratchDir, tag: &str, lean_src: &str) {
    assert!(
        check_lean_proof_soundness_tokens(lean_src).is_ok(),
        "unsound token (sorry/admit/axiom) in `{tag}`:\n{lean_src}"
    );
    let lean_file = scratch.put(&format!("{tag}.lean"), lean_src);
    let output = run_lean_check(lean_bin, &lean_file);
    assert!(
        output.status.success(),
        "Lean 4 kernel rejected `{tag}`:\n--- source ---\n{lean_src}\n--- stderr ---\n{}\n--- stdout ---\n{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout),
    );
}

fn assert_lean_rejects(lean_bin: &Path, scratch: &ScratchDir, tag: &str, lean_src: &str) {
    assert!(
        check_lean_proof_soundness_tokens(lean_src).is_ok(),
        "unsound token in negative probe `{tag}`:\n{lean_src}"
    );
    let lean_file = scratch.put(&format!("{tag}.lean"), lean_src);
    let output = run_lean_check(lean_bin, &lean_file);
    assert!(
        !output.status.success(),
        "Lean 4 kernel MUST reject non-equivalent `{tag}`:\n{lean_src}"
    );
}

#[test]
fn real_lean_verifies_path_component_split_ascii_contains_and_slice_checks() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 21 test");
    let scratch = ScratchDir::new("path-validators");

    // 1. Path-component validator: `.split('/').all(...)` vs `!.split('/').any(...)` vs multi-guard `for` loop.
    let path_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            r#"
            pub fn is_rel_path_all(s: &str) -> bool {
                s.split('/').all(|p| !p.is_empty() && p != "." && p != "..")
            }
            "#
            .to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            r#"
            pub fn is_rel_path_not_any(path: &str) -> bool {
                !path.split('/').any(|part| part.is_empty() || part == "." || part == "..")
            }
            "#
            .to_owned(),
        ),
        (
            "repo-c".to_owned(),
            "src/c.rs".to_owned(),
            r#"
            pub fn is_rel_path_loop(p: &str) -> bool {
                for seg in p.split('/') {
                    if seg.is_empty() {
                        return false;
                    }
                    if seg == "." || seg == ".." {
                        return false;
                    }
                }
                true
            }
            "#
            .to_owned(),
        ),
    ];
    let path_matches = find_algorithmic_equivalences(&path_sources, 3);
    assert_eq!(
        path_matches.len(),
        3,
        "expected all 3 path-component validators unified (3 pairs), got: {path_matches:?}"
    );
    for (idx, m) in path_matches.iter().enumerate() {
        let lean_src = m.lean_proof.as_deref().unwrap_or_else(|| {
            panic!(
                "expected Lean proof for {} == {}",
                m.left_symbol, m.right_symbol
            )
        });
        assert!(
            lean_src.contains("def __vein_splitByte"),
            "expected __vein_splitByte helper:\n{lean_src}"
        );
        assert_lean_verifies(&lean_bin, &scratch, &format!("path_split_{idx}"), lean_src);
    }

    // 2. Nested `s.split('/')` + `is_ascii_alphanumeric` + byte-slice `.contains(&b)` equivalence.
    let nested_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            r#"
            pub fn valid_ident_path_a(s: &str) -> bool {
                s.split('/').all(|p| {
                    !p.is_empty()
                        && p != "."
                        && p != ".."
                        && p.bytes().all(|b| b.is_ascii_alphanumeric() || b"_.-".contains(&b))
                })
            }
            "#
            .to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            r#"
            pub fn valid_ident_path_b(path: &str) -> bool {
                for seg in path.split('/') {
                    if seg.is_empty() || seg == "." || seg == ".." {
                        return false;
                    }
                    if !seg.bytes().all(|c| {
                        c.is_ascii_alphabetic()
                            || c.is_ascii_digit()
                            || matches!(c, b'-' | b'.' | b'_')
                    }) {
                        return false;
                    }
                }
                true
            }
            "#
            .to_owned(),
        ),
    ];
    let nested_matches = find_algorithmic_equivalences(&nested_sources, 3);
    assert_eq!(
        nested_matches.len(),
        1,
        "expected nested split+ascii+contains validators unified: {nested_matches:?}"
    );
    let nested_lean = nested_matches[0]
        .lean_proof
        .as_deref()
        .expect("expected Lean proof for nested path validator");
    assert_lean_verifies(&lean_bin, &scratch, "nested_path_ident", nested_lean);

    // 3. Byte-slice literal `.contains(&b)` + `is_ascii_lowercase` + guarded slice checks.
    let ident_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            r#"
            pub fn is_nix_ident_a(s: &str) -> bool {
                let bytes = s.as_bytes();
                if bytes.is_empty() {
                    return false;
                }
                bytes.first().copied().is_some_and(|b| b.is_ascii_lowercase())
                    && bytes[1..].iter().all(|&b| b.is_ascii_lowercase() || b.is_ascii_digit() || b"_/.-[]$".contains(&b))
            }
            "#
            .to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            r#"
            pub fn is_nix_ident_b(v: &str) -> bool {
                let bs = v.as_bytes();
                bs.len() >= 1
                    && bs.get(0).copied().is_some_and(|c| (b'a'..=b'z').contains(&c))
                    && bs[1..].iter().copied().all(|c| (b'a'..=b'z').contains(&c) || (b'0'..=b'9').contains(&c) || b"$[]-./_".contains(&c))
            }
            "#
            .to_owned(),
        ),
    ];
    let ident_matches = find_algorithmic_equivalences(&ident_sources, 3);
    assert_eq!(
        ident_matches.len(),
        1,
        "expected guarded slice first/tail + byte-set ident validators unified: {ident_matches:?}"
    );
    let ident_lean = ident_matches[0]
        .lean_proof
        .as_deref()
        .expect("expected Lean proof for guarded slice ident validator");
    assert_lean_verifies(&lean_bin, &scratch, "guarded_slice_ident", ident_lean);

    // 4. `bytes.get(1..)` vs guarded `if !bytes.is_empty() { Some(&bytes[1..]) } else { None }` on Lean 4.
    let get_tail_lean = synthesize_lean_equiv_theorem_from_str(
        "pub fn tail_a(bytes: &[u8]) -> bool { bytes.get(1..).is_some_and(|t| t.iter().all(|&b| b.is_ascii_alphanumeric())) }",
        "pub fn tail_b(xs: &[u8]) -> bool { if !xs.is_empty() { xs[1..].iter().all(|c| c.is_ascii_alphabetic() || c.is_ascii_digit()) } else { false } }",
    )
    .expect("expected Lean proof for bytes.get(1..) vs guarded bytes[1..]");
    assert_lean_verifies(
        &lean_bin,
        &scratch,
        "bytes_get_tail_vs_guarded",
        &get_tail_lean,
    );

    // 5. Fail-closed on unguarded indexing and non-ASCII split separators.
    let unguarded_tail_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            "pub fn bad_tail_a(bytes: &[u8]) -> bool { bytes[1..].is_empty() }".to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            "pub fn bad_tail_b(bytes: &[u8]) -> bool { bytes[1..].is_empty() }".to_owned(),
        ),
    ];
    assert!(
        find_algorithmic_equivalences(&unguarded_tail_sources, 1).is_empty(),
        "unguarded bytes[1..] must fail closed in algo_equiv"
    );
    assert!(
        synthesize_lean_equiv_theorem_from_str(
            "pub fn bad_tail(bytes: &[u8]) -> bool { bytes[1..].is_empty() }",
            "pub fn bad_tail(bytes: &[u8]) -> bool { bytes[1..].is_empty() }",
        )
        .is_none(),
        "unguarded bytes[1..] must fail closed in lean_proof"
    );
    let unguarded_head_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            "pub fn bad_head_a(bytes: &[u8]) -> bool { bytes[0] == b'a' }".to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            "pub fn bad_head_b(bytes: &[u8]) -> bool { bytes[0] == b'a' }".to_owned(),
        ),
    ];
    assert!(
        find_algorithmic_equivalences(&unguarded_head_sources, 1).is_empty(),
        "unguarded bytes[0] must fail closed in algo_equiv"
    );
    assert!(
        synthesize_lean_equiv_theorem_from_str(
            "pub fn bad_head(bytes: &[u8]) -> bool { bytes[0] == b'a' }",
            "pub fn bad_head(bytes: &[u8]) -> bool { bytes[0] == b'a' }",
        )
        .is_none(),
        "unguarded bytes[0] must fail closed in lean_proof"
    );
    assert!(
        synthesize_lean_equiv_theorem_from_str(
            "pub fn bad_split(s: &str) -> bool { s.split('é').all(|p| !p.is_empty()) }",
            "pub fn bad_split(s: &str) -> bool { s.split('é').all(|p| !p.is_empty()) }",
        )
        .is_none(),
        "non-ASCII split separator must fail closed in lean_proof"
    );

    // 6. Negative soundness test: omitting `p != ".."` MUST fail Lean 4 kernel!
    let bad_path_lean = synthesize_lean_equiv_theorem_from_str(
        "pub fn strict_path(s: &str) -> bool { s.split('/').all(|p| !p.is_empty() && p != \".\" && p != \"..\") }",
        "pub fn weak_path(s: &str) -> bool { s.split('/').all(|p| !p.is_empty() && p != \".\") }",
    )
    .expect("candidate theorem should synthesize");
    assert_lean_rejects(
        &lean_bin,
        &scratch,
        "bad_path_missing_dotdot",
        &bad_path_lean,
    );
}

#[test]
fn real_lean_verifies_overflow_try_from_map_or_and_checked_arith() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 21 test");
    let scratch = ScratchDir::new("overflow-arith");

    // 1. `u32::try_from(count).map_or(true, |v| v > limit)` vs `match`, `.ok().map_or`, and `let Ok(v) = ... else`.
    let try_from_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            r#"
            pub fn exceeds_u32_map_or(count: usize, limit: u32) -> bool {
                u32::try_from(count).map_or(true, |v| v > limit)
            }
            "#
            .to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            r#"
            pub fn exceeds_u32_match(count: usize, limit: u32) -> bool {
                match u32::try_from(count) {
                    Ok(v) => v > limit,
                    Err(_) => true,
                }
            }
            "#
            .to_owned(),
        ),
        (
            "repo-c".to_owned(),
            "src/c.rs".to_owned(),
            r#"
            pub fn exceeds_u32_ok_map_or(n: usize, max: u32) -> bool {
                u32::try_from(n).ok().map_or(true, |v| max < v)
            }
            "#
            .to_owned(),
        ),
        (
            "repo-d".to_owned(),
            "src/d.rs".to_owned(),
            r#"
            pub fn exceeds_u32_let_else(n: usize, max: u32) -> bool {
                let Ok(v) = u32::try_from(n) else {
                    return true;
                };
                v > max
            }
            "#
            .to_owned(),
        ),
    ];
    let matches = find_algorithmic_equivalences(&try_from_sources, 3);
    assert_eq!(
        matches.len(),
        6,
        "expected all 4 try_from/map_or/match/let-else forms unified (6 pairs): {matches:?}"
    );
    for (idx, m) in matches.iter().enumerate() {
        let lean_src = m.lean_proof.as_deref().unwrap_or_else(|| {
            panic!(
                "expected Lean proof for {} == {}",
                m.left_symbol, m.right_symbol
            )
        });
        assert_lean_verifies(
            &lean_bin,
            &scratch,
            &format!("try_from_map_or_{idx}"),
            lean_src,
        );
    }

    // 2. Checked & saturating arithmetic discovery + Lean 4 verification.
    let arith_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            r#"
            pub fn checked_sum_a(a: u64, b: u64) -> u64 {
                a.checked_add(b).map_or(u64::MAX, |s| s)
            }
            pub fn sat_diff_a(a: u32, b: u32, c: u32) -> u32 {
                a.saturating_add(b).saturating_sub(c)
            }
            pub fn checked_sub_a(a: u32, b: u32) -> bool {
                a.checked_sub(b).is_some_and(|d| d > 0)
            }
            "#
            .to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            r#"
            pub fn checked_sum_b(x: u64, y: u64) -> u64 {
                match y.checked_add(x) {
                    Some(v) => v,
                    None => u64::MAX,
                }
            }
            pub fn sat_diff_b(x: u32, y: u32, z: u32) -> u32 {
                y.saturating_add(x).saturating_sub(z)
            }
            pub fn checked_sub_b(x: u32, y: u32) -> bool {
                match x.checked_sub(y) {
                    Some(rem) => 0 < rem,
                    None => false,
                }
            }
            "#
            .to_owned(),
        ),
    ];
    let arith_matches = find_algorithmic_equivalences(&arith_sources, 3);
    assert_eq!(
        arith_matches.len(),
        3,
        "expected all 3 checked/saturating arithmetic pairs unified: {arith_matches:?}"
    );
    for (idx, m) in arith_matches.iter().enumerate() {
        let lean_src = m.lean_proof.as_deref().unwrap_or_else(|| {
            panic!(
                "expected Lean proof for {} == {}",
                m.left_symbol, m.right_symbol
            )
        });
        assert_lean_verifies(
            &lean_bin,
            &scratch,
            &format!("checked_sat_arith_{idx}"),
            lean_src,
        );
    }
}

#[test]
fn real_lean_verifies_flat_struct_and_enum_admission_and_rejects_dropped_blocker() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 21 test");
    let scratch = ScratchDir::new("flat-adt");

    // 1. End-to-end `find_algorithmic_equivalences` discovery + Lean 4 verification on
    //    `admit_nar_summary(facts: NarSummaryFacts<'_>) -> Result<(), OutputBlocker>`.
    let file_a = r#"
        pub struct NarSummaryFacts<'a> {
            pub nar_digest: &'a str,
            pub nar_size: Option<u64>,
            pub has_references: bool,
        }

        pub enum OutputBlocker {
            NarDigestInvalid,
            MissingSize,
            ZeroSize,
        }

        pub fn admit_nar_summary(facts: NarSummaryFacts<'_>) -> Result<(), OutputBlocker> {
            if facts.nar_digest.len() != 64
                || !facts
                    .nar_digest
                    .bytes()
                    .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
            {
                return Err(OutputBlocker::NarDigestInvalid);
            }
            let Some(size) = facts.nar_size else {
                return Err(OutputBlocker::MissingSize);
            };
            if size == 0 {
                return Err(OutputBlocker::ZeroSize);
            }
            Ok(())
        }
    "#;
    let file_b = r#"
        pub struct NarSummaryFacts<'a> {
            pub nar_digest: &'a str,
            pub nar_size: Option<u64>,
            pub has_references: bool,
        }

        pub enum OutputBlocker {
            NarDigestInvalid,
            MissingSize,
            ZeroSize,
        }

        pub fn verify_nar_summary(f: NarSummaryFacts<'_>) -> Result<(), OutputBlocker> {
            if f.nar_digest.len() == 64
                && f.nar_digest
                    .bytes()
                    .all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
            {
                match f.nar_size {
                    Some(n) => {
                        if n != 0 {
                            Ok(())
                        } else {
                            Err(OutputBlocker::ZeroSize)
                        }
                    }
                    None => Err(OutputBlocker::MissingSize),
                }
            } else {
                Err(OutputBlocker::NarDigestInvalid)
            }
        }
    "#;
    let adt_sources = vec![
        (
            "repo-a".to_owned(),
            "src/admit_a.rs".to_owned(),
            file_a.to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/admit_b.rs".to_owned(),
            file_b.to_owned(),
        ),
    ];
    let adt_matches = find_algorithmic_equivalences(&adt_sources, 3);
    assert_eq!(
        adt_matches.len(),
        1,
        "expected admit_nar_summary == verify_nar_summary match: {adt_matches:?}"
    );
    let admit_lean = adt_matches[0]
        .lean_proof
        .as_deref()
        .expect("expected synthesized Lean 4 proof for flat struct+enum admission fn");
    assert!(
        admit_lean.contains("structure NarSummaryFacts where"),
        "missing structure decl:\n{admit_lean}"
    );
    assert!(
        admit_lean.contains("inductive OutputBlocker where"),
        "missing inductive decl:\n{admit_lean}"
    );
    assert!(
        admit_lean.contains("deriving BEq, DecidableEq"),
        "missing deriving clause:\n{admit_lean}"
    );
    assert_lean_verifies(&lean_bin, &scratch, "admit_nar_summary", admit_lean);

    // 2. Enum `match` + 1-field tuple variant + nested flat struct.
    let enum_match_types = r#"
        pub enum GateError {
            EmptyDigest,
            SizeExceeded(u64),
        }

        pub struct GateInput<'a> {
            pub digest: &'a str,
            pub err_hint: GateError,
        }
    "#;
    let fn_a_src = r#"
        pub fn score_error_a(input: GateInput<'_>) -> u64 {
            match input.err_hint {
                GateError::EmptyDigest => 0u64,
                GateError::SizeExceeded(n) => n.saturating_add(1u64),
            }
        }
    "#;
    let fn_b_src = r#"
        pub fn score_error_b(g: GateInput<'_>) -> u64 {
            if let GateError::SizeExceeded(v) = g.err_hint {
                1u64.saturating_add(v)
            } else {
                0u64
            }
        }
    "#;
    let ctx = LeanSynthesisContext::from_rust_source(enum_match_types).unwrap();
    let enum_match_lean = ctx
        .synthesize_equiv_from_str(fn_a_src, fn_b_src, &ctx)
        .expect("expected Lean proof for nested struct + 1-field tuple enum match");
    assert_lean_verifies(
        &lean_bin,
        &scratch,
        "nested_struct_tuple_enum_match",
        &enum_match_lean,
    );

    // 3. Negative soundness test: removing the `size == 0` blocker check MUST be rejected by Lean 4!
    let neg_types = r#"
        pub struct NarSummaryFacts<'a> {
            pub nar_digest: &'a str,
            pub nar_size: Option<u64>,
        }

        pub enum OutputBlocker {
            NarDigestInvalid,
            MissingSize,
            ZeroSize,
        }
    "#;
    let strict_fn_src = r#"
        pub fn admit_strict(facts: NarSummaryFacts<'_>) -> Result<(), OutputBlocker> {
            if facts.nar_digest.len() != 64 {
                return Err(OutputBlocker::NarDigestInvalid);
            }
            let Some(size) = facts.nar_size else {
                return Err(OutputBlocker::MissingSize);
            };
            if size == 0 {
                return Err(OutputBlocker::ZeroSize);
            }
            Ok(())
        }
    "#;
    let weak_fn_src = r#"
        pub fn admit_missing_zero_check(facts: NarSummaryFacts<'_>) -> Result<(), OutputBlocker> {
            if facts.nar_digest.len() != 64 {
                return Err(OutputBlocker::NarDigestInvalid);
            }
            let Some(_size) = facts.nar_size else {
                return Err(OutputBlocker::MissingSize);
            };
            Ok(())
        }
    "#;
    let neg_ctx = LeanSynthesisContext::from_rust_source(neg_types).unwrap();
    let bad_admit_lean = neg_ctx
        .synthesize_equiv_from_str(strict_fn_src, weak_fn_src, &neg_ctx)
        .expect("candidate theorem should synthesize for negative soundness check");
    assert_lean_rejects(
        &lean_bin,
        &scratch,
        "admit_dropped_blocker",
        &bad_admit_lean,
    );

    // 4. Fail-closed on mismatched enum definitions across files.
    let mismatch_types = r#"
        pub struct NarSummaryFacts<'a> {
            pub nar_digest: &'a str,
            pub nar_size: Option<u64>,
        }
        pub enum OutputBlocker {
            NarDigestInvalid,
            MissingSize,
        }
    "#;
    let other_fn_src = r#"
        pub fn admit_other(facts: NarSummaryFacts<'_>) -> Result<(), OutputBlocker> {
            if facts.nar_digest.len() != 64 {
                return Err(OutputBlocker::NarDigestInvalid);
            }
            Ok(())
        }
    "#;
    let mismatch_ctx = LeanSynthesisContext::from_rust_source(mismatch_types).unwrap();
    assert!(
        neg_ctx
            .synthesize_equiv_from_str(strict_fn_src, other_fn_src, &mismatch_ctx)
            .is_none(),
        "mismatched OutputBlocker enum definitions across contexts must fail closed"
    );
}
