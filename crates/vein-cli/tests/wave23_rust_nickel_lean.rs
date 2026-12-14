//! End-to-end Wave 23 live Lean 4.36.0 integration tests for cross-language
//! **Rust <-> Nickel semantic equivalence and drift proofs**:
//!
//! 1. **Exact equivalence (`is_blake3_hex` ≡ `Blake3Hex`)**: Rust lowercase 64-hex validator
//!    vs Nickel `std.string.is_match "^[0-9a-f]{64}$" s` -> Lean 4 proves `ProvenEquivalent`.
//! 2. **Exact equivalence with prefix (`is_canonical_digest` ≡ `CanonicalDigest`)**: Rust
//!    `strip_prefix("b3:")` + 64 lowercase hex vs Nickel `^b3:[0-9a-f]{64}$` -> `ProvenEquivalent`.
//! 3. **Exact equivalence enum (`content_bound_requirement_mode_is_supported_borrowed` ≡
//!    `RequirementMode`)**: Rust `mode == "optional" || mode == "required"` vs Nickel
//!    `std.array.elem s ["optional", "required"]` -> `ProvenEquivalent`.
//! 4. **Drift bug caught (`is_blake3_hex` vs `Blake3Hex` `^[0-9a-fA-F]{64}$`)**: Lean 4 proves
//!    `equiv_probe_lean` FAILS, `rust_implies_nickel_lean` PASSES, `nickel_implies_rust_lean`
//!    FAILS (`StrictlyWeaker`), and `pointwise_cex_lean` produces an uppercase hex byte
//!    (`'A'..'F'`) lifted into a 64-character concrete witness.
//! 5. **Prefixed drift, string length/exclusion equivalence, and unsigned integer range
//!    equivalence & drift**: Verified in live Lean 4.36.0 with 0 `sorry` and 0 `axiom`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use vein_core::extract::check_lean_proof_soundness_tokens;
use vein_core::nickel_rust_equiv::{
    RustNickelDriftCandidate, RustNickelDriftFinding, build_rust_nickel_finding,
    extract_nickel_predicates, find_rust_nickel_candidates,
};
use vein_core::semantic_drift::DriftRelation;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vein-w23-rust-nickel-{tag}-{}-{seq}",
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
    if let Some(home) = std::env::var_os("HOME") {
        let elan_lean = PathBuf::from(home).join(".elan/bin/lean");
        if elan_lean.is_file() {
            return Some(elan_lean);
        }
    }
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join("lean");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    None
}

fn run_lean_probe(
    lean_bin: &Path,
    scratch: &ScratchDir,
    tag: &str,
    lean_src: &str,
) -> (bool, String) {
    assert!(
        check_lean_proof_soundness_tokens(lean_src).is_ok(),
        "unsound token (sorry/admit/axiom) in `{tag}`:\n{lean_src}"
    );
    let file = scratch.put(&format!("{tag}.lean"), lean_src);
    let out = Command::new(lean_bin).arg(&file).output().unwrap();
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.success(), combined)
}

fn verify_candidate_in_lean(
    lean_bin: &Path,
    scratch: &ScratchDir,
    tag: &str,
    cand: &RustNickelDriftCandidate,
) -> (bool, bool, bool, RustNickelDriftFinding) {
    let (equiv_ok, equiv_out) = run_lean_probe(
        lean_bin,
        scratch,
        &format!("{tag}_equiv"),
        &cand.equiv_probe_lean,
    );
    let (r2n_ok, r2n_out) = run_lean_probe(
        lean_bin,
        scratch,
        &format!("{tag}_r2n"),
        &cand.rust_implies_nickel_lean,
    );
    let (n2r_ok, n2r_out) = run_lean_probe(
        lean_bin,
        scratch,
        &format!("{tag}_n2r"),
        &cand.nickel_implies_rust_lean,
    );
    let cex_out = if !equiv_ok {
        cand.pointwise_cex_lean.as_deref().map(|cex_src| {
            let (_ok, output) = run_lean_probe(lean_bin, scratch, &format!("{tag}_cex"), cex_src);
            output
        })
    } else {
        None
    };
    let finding = build_rust_nickel_finding(cand, equiv_ok, r2n_ok, n2r_ok, cex_out.as_deref());
    let _ = (equiv_out, r2n_out, n2r_out);
    (equiv_ok, r2n_ok, n2r_ok, finding)
}

#[test]
fn real_lean_proves_exact_rust_nickel_equivalences_for_hex_prefix_and_enum() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 23 test");
    let scratch = ScratchDir::new("exact-equivs");

    let rust_sources = vec![(
        "mantle".to_owned(),
        "crates/core/src/validators.rs".to_owned(),
        r#"
pub fn is_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}

pub fn is_canonical_digest(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("b3:") else {
        return false;
    };
    rest.len() == 64 && rest.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

pub fn content_bound_requirement_mode_is_supported_borrowed(mode: &str) -> bool {
    mode == "optional" || mode == "required"
}
"#
        .to_owned(),
    )];

    let nickel_sources = vec![(
        "mantle".to_owned(),
        "schemas/contracts.ncl".to_owned(),
        r#"
let Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match "^[0-9a-f]{64}$" s) in
{
  CanonicalDigest = std.contract.from_predicate (fun s => std.string.is_match "^b3:[0-9a-f]{64}$" s),
  RequirementMode = std.contract.from_predicate (fun s => std.array.elem s ["optional", "required"]),
}
"#
        .to_owned(),
    )];

    let candidates = find_rust_nickel_candidates(&rust_sources, &nickel_sources, 3);
    assert_eq!(
        candidates.len(),
        3,
        "expected exactly 3 aligned Rust<->Nickel pairs, got: {candidates:#?}"
    );

    // Case 1: is_blake3_hex == Blake3Hex
    let b3 = candidates
        .iter()
        .find(|c| c.nickel_site.symbol == "Blake3Hex")
        .expect("Blake3Hex candidate");
    assert_eq!(b3.rust_site.symbol, "is_blake3_hex");
    let (equiv_ok, r2n_ok, n2r_ok, finding) =
        verify_candidate_in_lean(&lean_bin, &scratch, "case1_blake3", b3);
    assert!(
        equiv_ok,
        "Case 1 equiv_probe_lean must verify in Lean 4:\n{}",
        b3.equiv_probe_lean
    );
    assert!(r2n_ok && n2r_ok);
    assert_eq!(finding.relation, DriftRelation::ProvenEquivalent);
    assert!(finding.counterexample.is_none());

    // Case 2: is_canonical_digest == CanonicalDigest (with b3: prefix)
    let digest = candidates
        .iter()
        .find(|c| c.nickel_site.symbol == "CanonicalDigest")
        .expect("CanonicalDigest candidate");
    assert_eq!(digest.rust_site.symbol, "is_canonical_digest");
    let (equiv_ok, r2n_ok, n2r_ok, finding) =
        verify_candidate_in_lean(&lean_bin, &scratch, "case2_prefix_digest", digest);
    assert!(
        equiv_ok,
        "Case 2 equiv_probe_lean must verify in Lean 4:\n{}",
        digest.equiv_probe_lean
    );
    assert!(r2n_ok && n2r_ok);
    assert_eq!(finding.relation, DriftRelation::ProvenEquivalent);

    // Case 3: content_bound_requirement_mode_is_supported_borrowed == RequirementMode
    let mode = candidates
        .iter()
        .find(|c| c.nickel_site.symbol == "RequirementMode")
        .expect("RequirementMode candidate");
    assert_eq!(
        mode.rust_site.symbol,
        "content_bound_requirement_mode_is_supported_borrowed"
    );
    let (equiv_ok, r2n_ok, n2r_ok, finding) =
        verify_candidate_in_lean(&lean_bin, &scratch, "case3_req_mode", mode);
    assert!(
        equiv_ok,
        "Case 3 equiv_probe_lean must verify in Lean 4:\n{}",
        mode.equiv_probe_lean
    );
    assert!(r2n_ok && n2r_ok);
    assert_eq!(finding.relation, DriftRelation::ProvenEquivalent);
}

#[test]
fn real_lean_catches_strictly_weaker_nickel_uppercase_hex_drift_with_witness() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 23 test");
    let scratch = ScratchDir::new("drift-hex");

    // Case 4: Rust requires strict lowercase hex, Nickel accidentally allows uppercase A-F.
    let rust_sources = vec![(
        "mantle".to_owned(),
        "crates/core/src/digest.rs".to_owned(),
        r#"
pub fn is_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}

pub fn is_canonical_digest(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("b3:") else {
        return false;
    };
    rest.len() == 64 && rest.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#
        .to_owned(),
    )];

    let nickel_sources = vec![(
        "mantle".to_owned(),
        "schemas/digest.ncl".to_owned(),
        r#"
{
  Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match "^[0-9a-fA-F]{64}$" s),
  CanonicalDigest = std.contract.from_predicate (fun s => std.string.is_match "^b3:[0-9a-fA-F]{64}$" s),
}
"#
        .to_owned(),
    )];

    let candidates = find_rust_nickel_candidates(&rust_sources, &nickel_sources, 3);
    assert_eq!(candidates.len(), 2, "got: {candidates:#?}");

    // Case 4a: unprefixed Blake3Hex drift
    let b3 = candidates
        .iter()
        .find(|c| c.nickel_site.symbol == "Blake3Hex")
        .expect("Blake3Hex candidate");
    let (equiv_ok, r2n_ok, n2r_ok, finding) =
        verify_candidate_in_lean(&lean_bin, &scratch, "case4_blake3_drift", b3);
    assert!(
        !equiv_ok,
        "equiv_probe_lean MUST fail on uppercase hex drift"
    );
    assert!(
        r2n_ok,
        "rust_implies_nickel_lean MUST pass (Rust strict -> Nickel weak):\n{}",
        b3.rust_implies_nickel_lean
    );
    assert!(
        !n2r_ok,
        "nickel_implies_rust_lean MUST fail (Nickel accepts uppercase hex)"
    );
    assert_eq!(finding.relation, DriftRelation::StrictlyWeaker);
    let cex = finding
        .counterexample
        .as_deref()
        .expect("expected bv_decide byte counterexample");
    assert!(
        ['A', 'B', 'C', 'D', 'E', 'F']
            .iter()
            .any(|ch| cex.contains(&format!("'{ch}'"))),
        "expected uppercase hex counterexample byte in `{cex}`"
    );
    let witness = finding
        .full_input_witness
        .as_deref()
        .expect("expected 64-char concrete witness");
    assert_eq!(witness.len(), 64, "witness must be 64 chars: `{witness}`");
    assert!(
        witness.bytes().all(|b| matches!(b, b'A'..=b'F')),
        "witness must consist of uppercase hex counterexample byte: `{witness}`"
    );

    // Case 4b: prefixed CanonicalDigest drift -> witness has `b3:` prefix + 64 uppercase hex chars!
    let digest = candidates
        .iter()
        .find(|c| c.nickel_site.symbol == "CanonicalDigest")
        .expect("CanonicalDigest candidate");
    let (equiv_ok, r2n_ok, n2r_ok, digest_finding) =
        verify_candidate_in_lean(&lean_bin, &scratch, "case4_prefix_drift", digest);
    assert!(!equiv_ok, "prefixed equiv_probe_lean MUST fail");
    assert!(
        r2n_ok,
        "prefixed rust_implies_nickel_lean MUST pass:\n{}",
        digest.rust_implies_nickel_lean
    );
    assert!(!n2r_ok, "prefixed nickel_implies_rust_lean MUST fail");
    assert_eq!(digest_finding.relation, DriftRelation::StrictlyWeaker);
    let prefix_witness = digest_finding
        .full_input_witness
        .as_deref()
        .expect("expected prefixed witness");
    assert!(
        prefix_witness.starts_with("b3:") && prefix_witness.len() == 67,
        "expected `b3:` + 64 chars, got `{prefix_witness}`"
    );
}

#[test]
fn real_lean_verifies_string_length_exclusions_and_numeric_range_bounds() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 23 test");
    let scratch = ScratchDir::new("len-and-num");

    let rust_sources = vec![(
        "mantle".to_owned(),
        "crates/core/src/limits.rs".to_owned(),
        r#"
pub fn is_valid_segment(s: &str) -> bool {
    !s.is_empty() && s.len() <= 64 && s != "." && s != ".."
}

pub fn is_valid_port(p: u32) -> bool {
    p >= 1 && p <= 65535
}

pub fn is_valid_timeout(t: u64) -> bool {
    t > 0 && t <= 3600
}
"#
        .to_owned(),
    )];

    let nickel_sources = vec![(
        "mantle".to_owned(),
        "schemas/limits.ncl".to_owned(),
        r#"
let ValidSegment = std.contract.from_predicate (fun s =>
  std.is_string s && std.string.length s > 0 && std.string.length s <= 64 && s != "." && s != ".."
) in
let is_valid_port = fun x => x >= 1 && x <= 65535 in
{
  Timeout = std.contract.from_predicate (fun x => x <= 3600),
}
"#
        .to_owned(),
    )];

    let candidates = find_rust_nickel_candidates(&rust_sources, &nickel_sources, 3);
    assert_eq!(candidates.len(), 3, "got: {candidates:#?}");

    // String length (> 0 vs !is_empty()) + inequality exclusions
    let seg = candidates
        .iter()
        .find(|c| c.nickel_site.symbol == "ValidSegment")
        .expect("ValidSegment");
    let (equiv_ok, r2n_ok, n2r_ok, seg_finding) =
        verify_candidate_in_lean(&lean_bin, &scratch, "segment_equiv", seg);
    assert!(
        equiv_ok,
        "ValidSegment equiv_probe_lean must pass:\n{}",
        seg.equiv_probe_lean
    );
    assert!(r2n_ok && n2r_ok);
    assert_eq!(seg_finding.relation, DriftRelation::ProvenEquivalent);

    // Exact u32 numeric range equivalence
    let port = candidates
        .iter()
        .find(|c| c.nickel_site.symbol == "is_valid_port")
        .expect("is_valid_port");
    let (equiv_ok, r2n_ok, n2r_ok, port_finding) =
        verify_candidate_in_lean(&lean_bin, &scratch, "port_equiv", port);
    assert!(
        equiv_ok,
        "is_valid_port equiv_probe_lean must pass:\n{}",
        port.equiv_probe_lean
    );
    assert!(r2n_ok && n2r_ok);
    assert_eq!(port_finding.relation, DriftRelation::ProvenEquivalent);

    // Numeric drift: Nickel `Timeout` forgot `x > 0` -> StrictlyWeaker with `arg_0 = 0`!
    let timeout = candidates
        .iter()
        .find(|c| c.nickel_site.symbol == "Timeout")
        .expect("Timeout");
    let (equiv_ok, r2n_ok, n2r_ok, timeout_finding) =
        verify_candidate_in_lean(&lean_bin, &scratch, "timeout_drift", timeout);
    assert!(!equiv_ok, "Timeout equiv_probe_lean must fail");
    assert!(r2n_ok, "Timeout rust_implies_nickel_lean must pass");
    assert!(!n2r_ok, "Timeout nickel_implies_rust_lean must fail");
    assert_eq!(timeout_finding.relation, DriftRelation::StrictlyWeaker);
    assert_eq!(
        timeout_finding.counterexample.as_deref(),
        Some("arg_0 = 0"),
        "expected arg_0 = 0 counterexample, got: {timeout_finding:?}"
    );

    // Unsupported Nickel regex constructs fail closed without panicking.
    let bad = extract_nickel_predicates(
        "demo",
        "unsupported.ncl",
        r#"{ Bad1 = std.contract.from_predicate (fun s => std.string.is_match "^(a|b)+$" s) }"#,
    );
    assert!(bad.is_empty());
}

#[test]
fn cli_check_rust_nickel_drift_supports_sarif_weaker_gate_and_probe_cache() {
    let _lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 24 CLI test");
    let scratch = ScratchDir::new("cli-w24-sarif-cache");
    let repo = scratch.0.join("demo");
    fs::create_dir_all(&repo).unwrap();
    scratch.put(
        "demo/src/digest.rs",
        r#"
pub fn is_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}
"#,
    );
    scratch.put(
        "demo/contracts.ncl",
        r#"
let Blake3Algorithm = std.contract.from_predicate (fun value =>
  std.is_string value && value == "BLAKE3"
) in
let Blake3HexContract = std.contract.from_predicate (fun value =>
  std.is_string value && std.string.is_match "^[0-9a-fA-F]{64}$" value
) in
{ Blake3Algorithm, Blake3HexContract }
"#,
    );
    let cache_dir = scratch.0.join("cache");
    let bin = env!("CARGO_BIN_EXE_vein");

    // 1. Cold JSON run with --fail-on-weaker-rust-nickel-drift: Blake3Algorithm is suppressed,
    //    Blake3HexContract is caught as high-confidence strictly-weaker, and cache is populated.
    let cold = Command::new(bin)
        .env("XDG_CACHE_HOME", &cache_dir)
        .args([
            "--check-rust-nickel-drift",
            "--fail-on-weaker-rust-nickel-drift",
            "--json",
        ])
        .arg(&repo)
        .output()
        .unwrap();
    assert!(
        !cold.status.success(),
        "expected non-zero exit on weaker Nickel contract; stdout={}",
        String::from_utf8_lossy(&cold.stdout)
    );
    let cold_json: serde_json::Value =
        serde_json::from_slice(&cold.stdout).expect("valid JSON output");
    assert_eq!(
        cold_json["finding_count"], 1,
        "Blake3Algorithm must be suppressed: {cold_json}"
    );
    assert_eq!(cold_json["high_confidence_weaker_count"], 1);
    assert_eq!(cold_json["cache_hits"], 0);
    assert_eq!(cold_json["cache_misses"], 1);

    // 2. Warm JSON run reuses DriftProbeCache (sub-second, 0 Lean misses).
    let warm = Command::new(bin)
        .env("XDG_CACHE_HOME", &cache_dir)
        .args(["--check-rust-nickel-drift", "--json"])
        .arg(&repo)
        .output()
        .unwrap();
    assert!(
        warm.status.success(),
        "warm run without fail gate must succeed: {}",
        String::from_utf8_lossy(&warm.stderr)
    );
    let warm_json: serde_json::Value =
        serde_json::from_slice(&warm.stdout).expect("valid warm JSON output");
    assert_eq!(warm_json["cache_hits"], 1);
    assert_eq!(warm_json["cache_misses"], 0);
    assert_eq!(warm_json["findings"][0]["high_confidence"], true);

    // 3. SARIF 2.1.0 output emits VEIN-RN001 for Blake3HexContract.
    let sarif_out = Command::new(bin)
        .env("XDG_CACHE_HOME", &cache_dir)
        .args(["--check-rust-nickel-drift", "--sarif"])
        .arg(&repo)
        .output()
        .unwrap();
    assert!(
        sarif_out.status.success(),
        "SARIF run failed: {}",
        String::from_utf8_lossy(&sarif_out.stderr)
    );
    let sarif: serde_json::Value =
        serde_json::from_slice(&sarif_out.stdout).expect("valid SARIF output");
    assert_eq!(sarif["version"], "2.1.0");
    let results = sarif["runs"][0]["results"].as_array().unwrap();
    assert_eq!(results.len(), 1);
    assert_eq!(results[0]["ruleId"], "VEIN-RN001");
    assert_eq!(results[0]["level"], "error");
}

#[test]
fn cli_fix_rust_nickel_drift_verifies_tightening_in_lean_applies_and_clears_weaker_gate() {
    let _lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 25 fix test");
    let scratch = ScratchDir::new("cli-w25-fix-nickel");
    let repo = scratch.0.join("demo");
    fs::create_dir_all(&repo).unwrap();
    scratch.put(
        "demo/src/digest.rs",
        r#"
pub fn is_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}

pub fn is_canonical_digest(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("b3:") else {
        return false;
    };
    rest.len() == 64 && rest.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

pub fn is_mixed_token_id(v: &str) -> bool {
    v.len() == 32 && v.bytes().all(|b| b.is_ascii_hexdigit())
}
"#,
    );
    let ncl_original = concat!(
        "let Blake3Hex = std.contract.from_predicate (fun s =>\n",
        "  std.is_string s && std.string.is_match \"^[0-9a-fA-F]{64}$\" s\n",
        ") in\n",
        "{\n",
        "  Blake3Hex,\n",
        "  CanonicalDigest = std.contract.from_predicate (fun s => std.string.is_match \"^b3:[0-9a-fA-F]{64}$\" s),\n",
        "  MixedTokenId = std.contract.from_predicate (fun s => std.string.is_match \"^[0-9a-fA-F]{32}$\" s),\n",
        "}\n",
    );
    let ncl_path = scratch.put("demo/contracts.ncl", ncl_original);
    let cache_dir = scratch.0.join("cache");
    let bin = env!("CARGO_BIN_EXE_vein");

    // 1. Dry-run `--fix-rust-nickel-drift`: Lean-verifies the 2 weaker contracts, emits unified
    //    diff, leaves MixedTokenId (ProvenEquivalent) untouched, and does NOT mutate disk.
    let dry = Command::new(bin)
        .env("XDG_CACHE_HOME", &cache_dir)
        .args([
            "--check-rust-nickel-drift",
            "--fix-rust-nickel-drift",
            "--json",
        ])
        .arg(&repo)
        .output()
        .unwrap();
    assert!(
        dry.status.success(),
        "dry-run fix failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&dry.stdout),
        String::from_utf8_lossy(&dry.stderr)
    );
    let dry_json: serde_json::Value =
        serde_json::from_slice(&dry.stdout).expect("valid dry-run JSON");
    assert_eq!(dry_json["fix_mode"], "dry-run");
    assert_eq!(dry_json["applied"], false);
    assert_eq!(
        dry_json["planned_fixes"].as_array().map(Vec::len),
        Some(2),
        "expected 2 Lean-verified tightening plans: {dry_json}"
    );
    let diff = dry_json["unified_diff"].as_str().expect("unified_diff");
    assert!(
        diff.contains("-[0-9a-fA-F]") || diff.contains("^[0-9a-f]{64}$"),
        "expected tightened regex in unified diff:\n{diff}"
    );
    assert_eq!(
        fs::read_to_string(&ncl_path).unwrap(),
        ncl_original,
        "dry-run must not modify contracts.ncl on disk"
    );

    // 2. Apply `--fix-rust-nickel-drift --apply`: writes Lean-verified tightening edits atomically.
    let applied = Command::new(bin)
        .env("XDG_CACHE_HOME", &cache_dir)
        .args([
            "--check-rust-nickel-drift",
            "--fix-rust-nickel-drift",
            "--apply",
            "--json",
        ])
        .arg(&repo)
        .output()
        .unwrap();
    assert!(
        applied.status.success(),
        "apply fix failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&applied.stdout),
        String::from_utf8_lossy(&applied.stderr)
    );
    let applied_json: serde_json::Value =
        serde_json::from_slice(&applied.stdout).expect("valid apply JSON");
    assert_eq!(applied_json["fix_mode"], "apply");
    assert_eq!(applied_json["applied"], true);
    let updated_ncl = fs::read_to_string(&ncl_path).unwrap();
    assert!(
        updated_ncl.contains("\"^[0-9a-f]{64}$\""),
        "Blake3Hex must be tightened:\n{updated_ncl}"
    );
    assert!(
        updated_ncl.contains("\"^b3:[0-9a-f]{64}$\""),
        "CanonicalDigest must be tightened:\n{updated_ncl}"
    );
    assert!(
        updated_ncl.contains("\"^[0-9a-fA-F]{32}$\""),
        "ProvenEquivalent MixedTokenId must remain untouched:\n{updated_ncl}"
    );

    // 3. Subsequent `--check-rust-nickel-drift --fail-on-weaker-rust-nickel-drift` passes with 0 drift!
    let recheck = Command::new(bin)
        .env("XDG_CACHE_HOME", &cache_dir)
        .args([
            "--check-rust-nickel-drift",
            "--fail-on-weaker-rust-nickel-drift",
            "--json",
        ])
        .arg(&repo)
        .output()
        .unwrap();
    assert!(
        recheck.status.success(),
        "recheck after tightening must exit 0:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&recheck.stdout),
        String::from_utf8_lossy(&recheck.stderr)
    );
    let recheck_json: serde_json::Value =
        serde_json::from_slice(&recheck.stdout).expect("valid recheck JSON");
    assert_eq!(recheck_json["finding_count"], 3);
    assert_eq!(recheck_json["proven_equivalent_count"], 3);
    assert_eq!(recheck_json["drifted_count"], 0);
    assert_eq!(recheck_json["high_confidence_weaker_count"], 0);
}
