//! End-to-end Wave 22 live Lean 4.36.0 integration tests for:
//! 1. Pure inherent `&self` / `self` methods on flat `struct`s (including lifetime-only structs)
//!    matching both other `impl` methods (`if` early returns vs `match` vs `&&`) and equivalent
//!    free functions (`fn check_nar(s: &NarSummary) -> bool`).
//! 2. Single-field tuple struct newtypes (`struct Digest<'a>(&'a str)`, `struct ByteCount(usize)`)
//!    with `self.0`, `Wrapper(expr)` constructors, `let Wrapper(x) = ...` destructuring, and
//!    `impl TryFrom<&'a str> for Digest<'a>` — kernel-verified in real Lean 4.36.0 (0 `sorry`,
//!    0 `axiom`).
//! 3. Inherent associated functions (`impl PathRule { pub fn is_safe(s: &str) -> bool }`)
//!    matching free functions, exercised end-to-end through the `vein` CLI binary with
//!    `--no-cache --json --find-algo-equiv --emit-lean-proofs` and verified in real Lean 4.36.0.
//! 4. Negative soundness tests confirming dropped field checks or weakened byte predicates in
//!    `impl` methods neither match in `algo_equiv` nor verify in the Lean 4.36.0 kernel, and
//!    unsupported constructs (`&mut self`, generic `impl<T>`, multi-field tuple structs) fail
//!    closed.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use vein_core::algo_equiv::find_algorithmic_equivalences;
use vein_core::extract::{LeanSynthesisContext, check_lean_proof_soundness_tokens};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vein-w22-impl-lean-{tag}-{}-{seq}",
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
fn real_lean_verifies_inherent_self_methods_on_flat_struct_and_free_fn() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 22 test");
    let scratch = ScratchDir::new("case1-flat-struct");

    // Case 1: Inherent `&self` methods on a flat `struct` (`if` early returns vs `match` vs
    // free function `fn check_nar(s: &NarSummary) -> bool`).
    let sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            r#"
            pub struct NarSummary {
                pub size: u64,
                pub has_digest: bool,
                pub executable: bool,
            }

            impl NarSummary {
                pub fn is_admissible(&self) -> bool {
                    if self.size == 0 {
                        return false;
                    }
                    if !self.has_digest {
                        return false;
                    }
                    true
                }
            }
            "#
            .to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            r#"
            pub struct NarSummary {
                pub size: u64,
                pub has_digest: bool,
                pub executable: bool,
            }

            impl NarSummary {
                pub fn is_admissible_match(&self) -> bool {
                    match self.has_digest {
                        true => self.size != 0,
                        false => false,
                    }
                }
            }
            "#
            .to_owned(),
        ),
        (
            "repo-c".to_owned(),
            "src/c.rs".to_owned(),
            r#"
            pub struct NarSummary {
                pub size: u64,
                pub has_digest: bool,
                pub executable: bool,
            }

            pub fn check_nar(s: &NarSummary) -> bool {
                s.has_digest && s.size != 0
            }
            "#
            .to_owned(),
        ),
    ];

    let matches = find_algorithmic_equivalences(&sources, 3);
    assert_eq!(
        matches.len(),
        3,
        "expected all 3 NarSummary validators unified (3 pairs), got: {matches:?}"
    );
    assert!(
        matches
            .iter()
            .any(|m| m.left_symbol == "NarSummary::is_admissible" && m.right_symbol == "check_nar"),
        "expected NarSummary::is_admissible == check_nar pair, got: {matches:?}"
    );
    assert!(
        matches.iter().any(|m| {
            m.left_symbol == "NarSummary::is_admissible"
                && m.right_symbol == "NarSummary::is_admissible_match"
        }),
        "expected NarSummary::is_admissible == NarSummary::is_admissible_match pair, got: {matches:?}"
    );

    for (idx, m) in matches.iter().enumerate() {
        assert!(!m.syntactic_match);
        let lean_src = m.lean_proof.as_deref().unwrap_or_else(|| {
            panic!(
                "expected Lean 4 proof for {} == {}",
                m.left_symbol, m.right_symbol
            )
        });
        assert!(
            lean_src.contains("structure NarSummary where"),
            "expected NarSummary structure declaration:\n{lean_src}"
        );
        assert_lean_verifies(&lean_bin, &scratch, &format!("nar_summary_{idx}"), lean_src);
    }

    // Also verify lifetime-parameterized flat struct with `&self` method + `self` by-value
    // method returning `Self` via `Self { ... }` / `Self(...)`.
    let span_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            r#"
            pub struct Span<'a> {
                pub text: &'a str,
                pub max_len: usize,
            }

            impl<'a> Span<'a> {
                pub fn is_bounded(&self) -> bool {
                    if self.text.is_empty() {
                        return false;
                    }
                    self.text.len() <= self.max_len
                }
            }
            "#
            .to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            r#"
            pub struct Span<'a> {
                pub text: &'a str,
                pub max_len: usize,
            }

            pub fn check_span(sp: &Span<'_>) -> bool {
                sp.max_len >= sp.text.len() && sp.text.len() != 0
            }
            "#
            .to_owned(),
        ),
    ];
    let span_matches = find_algorithmic_equivalences(&span_sources, 3);
    assert_eq!(
        span_matches.len(),
        1,
        "expected lifetime struct Span::is_bounded == check_span: {span_matches:?}"
    );
    let span_lean = span_matches[0]
        .lean_proof
        .as_deref()
        .expect("expected Lean proof for Span::is_bounded == check_span");
    assert_lean_verifies(&lean_bin, &scratch, "span_lifetime_struct", span_lean);
}

#[test]
fn real_lean_verifies_newtype_tuple_struct_impl_and_try_from() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 22 test");
    let scratch = ScratchDir::new("case2-newtype-digest");

    // Case 2a: Newtype tuple struct `struct Digest<'a>(&'a str)` with `impl Digest<'_>`
    // (`for` loop vs `self.0.bytes().all(...)` vs free fn using `let Digest(raw) = d;`).
    let digest_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            r#"
            pub struct Digest<'a>(&'a str);

            impl Digest<'_> {
                pub fn is_valid(&self) -> bool {
                    if self.0.len() != 64 {
                        return false;
                    }
                    for b in self.0.bytes() {
                        if !(b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) {
                            return false;
                        }
                    }
                    true
                }
            }
            "#
            .to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            r#"
            pub struct Digest<'a>(&'a str);

            impl<'a> Digest<'a> {
                pub fn is_valid_all(&self) -> bool {
                    self.0.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
                        && 64 == self.0.len()
                }
            }
            "#
            .to_owned(),
        ),
        (
            "repo-c".to_owned(),
            "src/c.rs".to_owned(),
            r#"
            pub struct Digest<'a>(&'a str);

            pub fn check_digest(d: &Digest<'_>) -> bool {
                let Digest(raw) = d;
                raw.len() == 64 && !raw.bytes().any(|b| !matches!(b, b'0'..=b'9' | b'a'..=b'f'))
            }
            "#
            .to_owned(),
        ),
    ];

    let digest_matches = find_algorithmic_equivalences(&digest_sources, 3);
    assert_eq!(
        digest_matches.len(),
        3,
        "expected all 3 Digest newtype validators unified (3 pairs), got: {digest_matches:?}"
    );
    for (idx, m) in digest_matches.iter().enumerate() {
        let lean_src = m.lean_proof.as_deref().unwrap_or_else(|| {
            panic!(
                "expected Lean proof for {} == {}",
                m.left_symbol, m.right_symbol
            )
        });
        assert!(
            lean_src.contains("structure Digest where") && lean_src.contains("f0 : (List UInt8)"),
            "expected Digest tuple-struct Lean lowering:\n{lean_src}"
        );
        assert_lean_verifies(
            &lean_bin,
            &scratch,
            &format!("digest_newtype_{idx}"),
            lean_src,
        );
    }

    // Case 2b: Scalar newtype `struct ByteCount(usize)` with by-value `self` method returning
    // `Self` (`Self(self.0.wrapping_add(delta))`) matching a free function.
    let byte_count_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            r#"
            pub struct ByteCount(usize);

            impl ByteCount {
                pub fn add_bytes(self, delta: usize) -> Self {
                    Self(self.0.wrapping_add(delta))
                }
            }
            "#
            .to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            r#"
            pub struct ByteCount(usize);

            pub fn advance_count(c: ByteCount, n: usize) -> ByteCount {
                ByteCount(n.wrapping_add(c.0))
            }
            "#
            .to_owned(),
        ),
    ];
    let bc_matches = find_algorithmic_equivalences(&byte_count_sources, 2);
    assert_eq!(
        bc_matches.len(),
        1,
        "expected ByteCount::add_bytes == advance_count: {bc_matches:?}"
    );
    let bc_lean = bc_matches[0]
        .lean_proof
        .as_deref()
        .expect("expected Lean proof for ByteCount::add_bytes == advance_count");
    assert!(
        bc_lean.contains("structure ByteCount where") && bc_lean.contains("f0 : UInt64"),
        "expected ByteCount Lean lowering:\n{bc_lean}"
    );
    assert_lean_verifies(&lean_bin, &scratch, "byte_count_self_ctor", bc_lean);

    // Case 2c: `impl<'a> TryFrom<&'a str> for Digest<'a>` matching a free parser function.
    let try_from_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            r#"
            pub struct Digest<'a>(&'a str);
            pub enum DigestError {
                BadLength,
                BadHex,
            }

            impl<'a> TryFrom<&'a str> for Digest<'a> {
                type Error = DigestError;

                fn try_from(value: &'a str) -> Result<Self, Self::Error> {
                    if value.len() != 64 {
                        return Err(DigestError::BadLength);
                    }
                    if !value.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
                        return Err(DigestError::BadHex);
                    }
                    Ok(Self(value))
                }
            }
            "#
            .to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            r#"
            pub struct Digest<'a>(&'a str);
            pub enum DigestError {
                BadLength,
                BadHex,
            }

            pub fn parse_digest<'a>(s: &'a str) -> Result<Digest<'a>, DigestError> {
                if 64 != s.len() {
                    return Err(DigestError::BadLength);
                }
                if s.bytes().any(|c| !(c.is_ascii_hexdigit() && !c.is_ascii_uppercase())) {
                    return Err(DigestError::BadHex);
                }
                Ok(Digest(s))
            }
            "#
            .to_owned(),
        ),
    ];
    let tf_matches = find_algorithmic_equivalences(&try_from_sources, 3);
    assert_eq!(
        tf_matches.len(),
        1,
        "expected Digest::try_from == parse_digest: {tf_matches:?}"
    );
    assert_eq!(tf_matches[0].left_symbol, "Digest::try_from");
    assert_eq!(tf_matches[0].right_symbol, "parse_digest");
    let tf_lean = tf_matches[0]
        .lean_proof
        .as_deref()
        .expect("expected Lean proof for Digest::try_from == parse_digest");
    assert_lean_verifies(&lean_bin, &scratch, "digest_try_from", tf_lean);
}

#[test]
fn real_lean_and_cli_verify_associated_fn_matching_free_fn() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 22 test");
    let scratch = ScratchDir::new("case3-assoc-fn-cli");

    let ws = scratch.0.join("ws");
    scratch.put(
        "ws/crate_a/src/lib.rs",
        r#"
        pub struct PathRule;

        impl PathRule {
            pub fn is_safe(s: &str) -> bool {
                s.split('/').all(|p| !p.is_empty() && p != "." && p != "..")
            }
        }
        "#,
    );
    scratch.put(
        "ws/crate_b/src/lib.rs",
        r#"
        pub fn valid_segment(v: &str) -> bool {
            for part in v.split('/') {
                if part.is_empty() || part == "." || part == ".." {
                    return false;
                }
            }
            true
        }
        "#,
    );

    let proof_dir = scratch.0.join("lean_proofs");
    let vein_bin = env!("CARGO_BIN_EXE_vein");
    let output = Command::new(vein_bin)
        .args([
            "--no-cache",
            "--json",
            "--find-algo-equiv",
            "--emit-lean-proofs",
        ])
        .arg(&proof_dir)
        .arg(&ws)
        .output()
        .expect("vein binary should execute");

    assert!(
        output.status.success(),
        "vein CLI failed:\nstderr: {}\nstdout: {}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout),
    );

    let json: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("vein --json output should parse");
    assert_eq!(json["mode"], "algo-equiv");
    let algo_matches = json["matches"]
        .as_array()
        .expect("expected matches array in JSON");
    assert_eq!(
        algo_matches.len(),
        1,
        "expected PathRule::is_safe == valid_segment match, got: {algo_matches:?}"
    );
    assert_eq!(algo_matches[0]["left_symbol"], "PathRule::is_safe");
    assert_eq!(algo_matches[0]["right_symbol"], "valid_segment");
    assert_eq!(algo_matches[0]["syntactic_match"], false);
    assert!(
        algo_matches[0]["lean_proof"].is_string(),
        "expected inline lean_proof in JSON output"
    );

    // Verify every emitted `.lean` file on real Lean 4.36.0 with 0 sorry / 0 axiom.
    let mut lean_files = Vec::new();
    for entry in fs::read_dir(&proof_dir).expect("proof_dir should exist") {
        let path = entry.unwrap().path();
        if path.extension().and_then(|e| e.to_str()) == Some("lean") {
            lean_files.push(path);
        }
    }
    assert!(
        !lean_files.is_empty(),
        "expected at least one emitted .lean proof file in {}",
        proof_dir.display()
    );
    for lean_file in lean_files {
        let src = fs::read_to_string(&lean_file).unwrap();
        assert!(
            check_lean_proof_soundness_tokens(&src).is_ok(),
            "unsound token in emitted Lean file {}:\n{src}",
            lean_file.display()
        );
        let check = run_lean_check(&lean_bin, &lean_file);
        assert!(
            check.status.success(),
            "Lean 4.36.0 rejected emitted proof {}:\nstderr: {}\nstdout: {}\n--- src ---\n{src}",
            lean_file.display(),
            String::from_utf8_lossy(&check.stderr),
            String::from_utf8_lossy(&check.stdout),
        );
    }
}

#[test]
fn negative_soundness_and_fail_closed_impl_methods() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in PATH or $HOME/.elan/bin/lean for Wave 22 test");
    let scratch = ScratchDir::new("case4-negative");

    // 1. Dropping a field check in an `impl` method MUST NOT match in algo_equiv AND MUST BE
    //    rejected by the Lean 4.36.0 kernel!
    let strict_nar = r#"
        pub struct NarSummary {
            pub size: u64,
            pub has_digest: bool,
        }
        impl NarSummary {
            pub fn is_admissible(&self) -> bool {
                self.size != 0 && self.has_digest
            }
        }
    "#;
    let weak_nar = r#"
        pub struct NarSummary {
            pub size: u64,
            pub has_digest: bool,
        }
        impl NarSummary {
            pub fn is_admissible_weak(&self) -> bool {
                self.size != 0
            }
        }
    "#;
    let nar_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            strict_nar.to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            weak_nar.to_owned(),
        ),
    ];
    assert!(
        find_algorithmic_equivalences(&nar_sources, 1).is_empty(),
        "dropping `has_digest` check MUST NOT match in algo_equiv"
    );
    let bad_nar_lean = LeanSynthesisContext::synthesize_symbol_equiv_from_sources(
        strict_nar,
        "NarSummary::is_admissible",
        weak_nar,
        "NarSummary::is_admissible_weak",
    )
    .expect("candidate Lean theorem should synthesize for negative soundness probe");
    assert_lean_rejects(
        &lean_bin,
        &scratch,
        "neg_dropped_field_check",
        &bad_nar_lean,
    );

    // 2. Weakening a byte predicate in `impl Digest<'_>` (allowing uppercase hex) MUST NOT
    //    match in algo_equiv AND MUST BE rejected by the Lean 4.36.0 kernel!
    let strict_digest = r#"
        pub struct Digest<'a>(&'a str);
        impl Digest<'_> {
            pub fn is_valid(&self) -> bool {
                self.0.len() == 64 && self.0.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
            }
        }
    "#;
    let weak_digest = r#"
        pub struct Digest<'a>(&'a str);
        impl Digest<'_> {
            pub fn is_valid_any_case(&self) -> bool {
                self.0.len() == 64 && self.0.bytes().all(|b| b.is_ascii_hexdigit())
            }
        }
    "#;
    let digest_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            strict_digest.to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            weak_digest.to_owned(),
        ),
    ];
    assert!(
        find_algorithmic_equivalences(&digest_sources, 1).is_empty(),
        "weakening lowercase-hex predicate MUST NOT match in algo_equiv"
    );
    let bad_digest_lean = LeanSynthesisContext::synthesize_symbol_equiv_from_sources(
        strict_digest,
        "Digest::is_valid",
        weak_digest,
        "Digest::is_valid_any_case",
    )
    .expect("candidate Lean theorem should synthesize for negative byte-predicate probe");
    assert_lean_rejects(&lean_bin, &scratch, "neg_weak_byte_pred", &bad_digest_lean);

    // 3. Fail-closed on `&mut self`, generic `impl<T>`, and multi-field tuple structs.
    let mut_self_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            r#"
            pub struct Counter(u64);
            impl Counter {
                pub fn check(&mut self) -> bool { self.0 > 0 }
            }
            "#
            .to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            r#"
            pub struct Counter(u64);
            impl Counter {
                pub fn check(&mut self) -> bool { self.0 > 0 }
            }
            "#
            .to_owned(),
        ),
    ];
    assert!(
        find_algorithmic_equivalences(&mut_self_sources, 1).is_empty(),
        "&mut self methods must fail closed"
    );

    let generic_impl_sources = vec![
        (
            "repo-a".to_owned(),
            "src/a.rs".to_owned(),
            r#"
            pub struct Wrapper<T>(T);
            impl<T> Wrapper<T> {
                pub fn always(x: u32) -> bool { x > 0 && x < 10 }
            }
            "#
            .to_owned(),
        ),
        (
            "repo-b".to_owned(),
            "src/b.rs".to_owned(),
            r#"
            pub struct Wrapper<T>(T);
            impl<T> Wrapper<T> {
                pub fn always(x: u32) -> bool { x > 0 && x < 10 }
            }
            "#
            .to_owned(),
        ),
    ];
    assert!(
        find_algorithmic_equivalences(&generic_impl_sources, 1).is_empty(),
        "type-generic impl<T> must fail closed"
    );

    let multi_tuple_src = r#"
        pub struct Pair(pub u32, pub u32);
        impl Pair {
            pub fn sum_gt(&self) -> bool { self.0 > 0 && self.1 > 0 }
        }
    "#;
    assert!(
        LeanSynthesisContext::synthesize_symbol_equiv_from_sources(
            multi_tuple_src,
            "Pair::sum_gt",
            multi_tuple_src,
            "Pair::sum_gt",
        )
        .is_none(),
        "multi-field tuple structs must fail closed in Lean synthesis"
    );
}
