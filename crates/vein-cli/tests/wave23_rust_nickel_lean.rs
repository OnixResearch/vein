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

#[test]
fn cli_emit_lean_certs_passes_compiler_lab_3_axiom_audit_and_kamacite_receipt() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 26 certs test");
    let scratch = ScratchDir::new("cli-w26-rn-certs");
    let repo = scratch.0.join("demo");
    fs::create_dir_all(&repo).unwrap();
    scratch.put(
        "demo/src/validators.rs",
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

pub fn is_valid_segment(s: &str) -> bool {
    !s.is_empty() && s.len() <= 64 && s != "." && s != ".."
}

pub fn is_valid_port(p: u32) -> bool {
    p >= 1 && p <= 65535
}
"#,
    );
    scratch.put(
        "demo/contracts.ncl",
        r#"
{
  Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match "^[0-9a-f]{64}$" s),
  CanonicalDigest = std.contract.from_predicate (fun s => std.string.is_match "^b3:[0-9a-f]{64}$" s),
  ValidSegment = std.contract.from_predicate (fun s =>
    std.is_string s && std.string.length s > 0 && std.string.length s <= 64 && s != "." && s != ".."
  ),
  ValidPort = std.contract.from_predicate (fun x => x >= 1 && x <= 65535),
}
"#,
    );

    let cert_path = scratch.0.join("out/RustNickelEquivCerts.lean");
    let receipt_path = scratch.0.join("out/kamacite-rn-receipt.json");
    let cache_dir = scratch.0.join("cache");
    let bin = env!("CARGO_BIN_EXE_vein");

    let home = PathBuf::from(std::env::var_os("HOME").unwrap());
    let clab_dir = home.join(".cache/compiler-lab-target-w23/debug");
    let kamacite_dir = home.join(".cache/kamacite-target-w23/debug");
    let has_clab = clab_dir.join("compiler-lab").is_file();
    let has_kamacite = kamacite_dir.join("kamacite-validate").is_file();

    let mut path_entries: Vec<PathBuf> = Vec::new();
    if has_clab {
        path_entries.push(clab_dir);
    }
    if has_kamacite {
        path_entries.push(kamacite_dir);
    }
    if let Some(existing_path) = std::env::var_os("PATH") {
        path_entries.extend(std::env::split_paths(&existing_path));
    }
    let joined_path = std::env::join_paths(&path_entries).unwrap();

    let mut cmd = Command::new(bin);
    cmd.env("XDG_CACHE_HOME", &cache_dir)
        .env("PATH", &joined_path)
        .args(["--check-rust-nickel-drift", "--json", "--emit-lean-certs"])
        .arg(&cert_path);
    if has_clab {
        cmd.arg("--verify-compiler-lab");
    }
    if has_kamacite {
        cmd.arg("--emit-kamacite-receipt").arg(&receipt_path);
    }
    cmd.arg(&repo);

    let out = cmd.output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "--emit-lean-certs failed:\nstdout={stdout}\nstderr={stderr}"
    );
    let json: serde_json::Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json["proven_equivalent_count"], 4, "{json:#}");
    assert_eq!(json["drifted_count"], 0, "{json:#}");
    assert_eq!(
        json["lean_cert_path"].as_str(),
        Some(cert_path.to_string_lossy().as_ref())
    );
    assert_eq!(json["lean_cert_theorem_count"], 4);

    let cert_src = fs::read_to_string(&cert_path).expect("read RustNickelEquivCerts.lean");
    assert!(
        check_lean_proof_soundness_tokens(&cert_src).is_ok(),
        "emitted bundle must have zero sorry/axiom:\n{cert_src}"
    );
    assert_eq!(cert_src.matches("import Std.Tactic.BVDecide").count(), 1);
    assert_eq!(
        cert_src
            .matches("set_option linter.unusedVariables false")
            .count(),
        1
    );

    // Direct Lean 4 kernel check on the emitted bundle.
    let lean_out = Command::new(&lean_bin).arg(&cert_path).output().unwrap();
    assert!(
        lean_out.status.success(),
        "Lean 4 failed on RustNickelEquivCerts.lean:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&lean_out.stdout),
        String::from_utf8_lossy(&lean_out.stderr)
    );

    if has_clab {
        let audit = &json["compiler_lab_audit"];
        assert_eq!(audit["passed"], serde_json::json!(true), "{audit:#}");
        assert_eq!(
            audit["axiom_audit_passed"],
            serde_json::json!(true),
            "{audit:#}"
        );
        assert_eq!(audit["theorem_count"], serde_json::json!(4), "{audit:#}");
        assert_eq!(
            audit["unapproved_axioms"],
            serde_json::json!([]),
            "every proven theorem must stay strictly within [propext, Classical.choice, Quot.sound]: {audit:#}"
        );
        let allowed = ["propext", "Classical.choice", "Quot.sound"];
        for ax in audit["observed_axioms"].as_array().unwrap() {
            let name = ax.as_str().unwrap();
            assert!(
                allowed.contains(&name),
                "unexpected axiom `{name}` in compiler-lab audit: {audit:#}"
            );
        }
    }

    if has_kamacite {
        assert_eq!(
            json["kamacite_receipt_path"].as_str(),
            Some(receipt_path.to_string_lossy().as_ref())
        );
        assert!(receipt_path.is_file(), "kamacite receipt must be written");
        let receipt: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(&receipt_path).unwrap()).unwrap();
        assert_eq!(receipt["passed"], serde_json::json!(true), "{receipt:#}");
        assert_eq!(
            receipt["receipt"]["schema_version"],
            "kamacite.vein-proof-cert-receipt.v1"
        );
        let proj = &receipt["receipt"]["valence_projection"];
        assert_eq!(proj["sorry_count"], 0, "{receipt:#}");
        assert_eq!(proj["custom_axiom_count"], 0, "{receipt:#}");
        assert_eq!(proj["rust_nickel_verified"], 4, "{receipt:#}");
        assert_eq!(proj["rust_nickel_drifted"], 0, "{receipt:#}");
    }
}

#[test]
fn cli_fix_rust_nickel_drift_tightens_timeout_lower_bound_and_stable_id_quantifier() {
    let _lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 26 fix test");
    let scratch = ScratchDir::new("cli-w26-fix-timeout-stable-id");
    let repo = scratch.0.join("demo");
    fs::create_dir_all(&repo).unwrap();
    scratch.put(
        "demo/src/limits.rs",
        r#"
pub fn is_valid_timeout(t: u64) -> bool {
    t > 0 && t <= 3600
}

pub fn is_stable_id(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_' || b == b'-')
}
"#,
    );
    let ncl_original = concat!(
        "{\n",
        "  Timeout = std.contract.from_predicate (fun x => x >= 0 && x <= 3600),\n",
        "  StableId = std.contract.from_predicate (fun s => std.string.is_match \"^[a-z0-9_-]*$\" s),\n",
        "}\n",
    );
    let ncl_path = scratch.put("demo/contracts.ncl", ncl_original);
    let cache_dir = scratch.0.join("cache");
    let bin = env!("CARGO_BIN_EXE_vein");

    // 1. Apply `--fix-rust-nickel-drift --apply`: Lean-verifies & writes both fixes.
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
    assert_eq!(
        applied_json["planned_fixes"].as_array().map(Vec::len),
        Some(2),
        "expected 2 Lean-verified tightening plans (Timeout + StableId): {applied_json:#}"
    );

    let updated_ncl = fs::read_to_string(&ncl_path).unwrap();
    assert!(
        updated_ncl.contains("x > 0 && x <= 3600"),
        "Timeout must be tightened to `> 0`:\n{updated_ncl}"
    );
    assert!(
        updated_ncl.contains("\"^[a-z0-9_-]+$\""),
        "StableId must be tightened to `]+$`:\n{updated_ncl}"
    );

    // 2. Recheck with `--fail-on-weaker-rust-nickel-drift` must exit 0 with 2 ProvenEquivalent!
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
    assert_eq!(recheck_json["finding_count"], 2, "{recheck_json:#}");
    assert_eq!(
        recheck_json["proven_equivalent_count"], 2,
        "{recheck_json:#}"
    );
    assert_eq!(recheck_json["drifted_count"], 0, "{recheck_json:#}");
    assert_eq!(
        recheck_json["high_confidence_weaker_count"], 0,
        "{recheck_json:#}"
    );
}

#[test]
fn real_lean_wave27_const_folded_chars_and_fn_path_equiv_and_strictly_stronger_drift() {
    let lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 27 Lean test");
    let scratch = ScratchDir::new("w27-const-chars-fnpath");

    let rust_sources = vec![(
        "cairn".to_owned(),
        "crates/cairn-core/src/digest.rs".to_owned(),
        r#"
const BLAKE3_HEX_LENGTH: usize = blake3::OUT_LEN * 2;

pub fn is_blake3_hex_lower(s: &str) -> bool {
    s.len() == BLAKE3_HEX_LENGTH
        && s.chars().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
}

pub fn is_blake3_hex_mixed(s: &str) -> bool {
    s.len() == BLAKE3_HEX_LENGTH && s.as_bytes().iter().all(u8::is_ascii_hexdigit)
}
"#
        .to_owned(),
    )];

    let nickel_sources = vec![(
        "cairn".to_owned(),
        "schemas/digest.ncl".to_owned(),
        r#"
{
  Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match "^[0-9a-f]{64}$" s),
}
"#
        .to_owned(),
    )];

    let candidates = find_rust_nickel_candidates(&rust_sources, &nickel_sources, 3);
    assert_eq!(
        candidates.len(),
        2,
        "expected both const-folded Rust validators paired with Blake3Hex, got: {candidates:#?}"
    );

    // 1. `const BLAKE3_HEX_LENGTH = blake3::OUT_LEN * 2` + `.chars().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())`
    //    is ProvenEquivalent in Lean 4.36.0 to Nickel `^[0-9a-f]{64}$`!
    let lower = candidates
        .iter()
        .find(|c| c.rust_site.symbol == "is_blake3_hex_lower")
        .expect("is_blake3_hex_lower candidate");
    let (equiv_ok, r2n_ok, n2r_ok, lower_finding) =
        verify_candidate_in_lean(&lean_bin, &scratch, "w27_lower_equiv", lower);
    assert!(
        equiv_ok,
        "const-folded chars lower-hex must prove equivalent in Lean 4:\n{}",
        lower.equiv_probe_lean
    );
    assert!(r2n_ok && n2r_ok);
    assert_eq!(lower_finding.relation, DriftRelation::ProvenEquivalent);
    assert!(lower_finding.counterexample.is_none());

    // 2. `.as_bytes().iter().all(u8::is_ascii_hexdigit)` is weaker than lowercase Nickel
    //    `^[0-9a-f]{64}$` -> Lean 4 proves StrictlyStronger (Nickel implies Rust, Rust does NOT
    //    imply Nickel) with uppercase hex counterexample (`'A'..'F'`, e.g. `'A'`/`'C'`).
    let mixed = candidates
        .iter()
        .find(|c| c.rust_site.symbol == "is_blake3_hex_mixed")
        .expect("is_blake3_hex_mixed candidate");
    let (equiv_ok, r2n_ok, n2r_ok, mixed_finding) =
        verify_candidate_in_lean(&lean_bin, &scratch, "w27_mixed_drift", mixed);
    assert!(
        !equiv_ok,
        "mixed-hex Rust vs lowercase Nickel MUST fail equivalence"
    );
    assert!(
        !r2n_ok,
        "rust_implies_nickel_lean MUST fail (Rust accepts uppercase hex)"
    );
    assert!(
        n2r_ok,
        "nickel_implies_rust_lean MUST pass (lowercase Nickel implies mixed Rust):\n{}",
        mixed.nickel_implies_rust_lean
    );
    assert_eq!(mixed_finding.relation, DriftRelation::StrictlyStronger);
    let cex = mixed_finding
        .counterexample
        .as_deref()
        .expect("expected bv_decide counterexample for StrictlyStronger drift");
    assert!(
        ['A', 'B', 'C', 'D', 'E', 'F']
            .iter()
            .any(|ch| cex.contains(&format!("'{ch}'"))),
        "expected uppercase hex counterexample byte ('A'..'F') in `{cex}`"
    );
}

#[test]
fn cli_emit_kamacite_receipt_is_bit_for_bit_identical_across_different_checkout_dirs() {
    let _lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Kamacite repro test");

    let home = std::env::var_os("HOME").map(PathBuf::from);
    let kamacite_dir = home
        .as_ref()
        .map(|h| h.join(".cache/kamacite-target-w23/debug"))
        .filter(|dir| dir.join("kamacite-validate").is_file());
    let has_kamacite_in_path = std::env::var_os("PATH").is_some_and(|path_var| {
        std::env::split_paths(&path_var).any(|dir| dir.join("kamacite-validate").is_file())
    });
    if kamacite_dir.is_none() && !has_kamacite_in_path {
        eprintln!("skipping: `kamacite-validate` binary not found in PATH or ~/.cache");
        return;
    }

    let mut path_entries: Vec<PathBuf> = Vec::new();
    if let Some(dir) = kamacite_dir {
        path_entries.push(dir);
    }
    if let Some(existing_path) = std::env::var_os("PATH") {
        path_entries.extend(std::env::split_paths(&existing_path));
    }
    let joined_path = std::env::join_paths(&path_entries).unwrap();

    let digest_rs = r#"
pub fn is_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}

pub fn is_canonical_digest(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("b3:") else {
        return false;
    };
    rest.len() == 64 && rest.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}
"#;
    let contracts_ncl = r#"
{
  Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match "^[0-9a-f]{64}$" s),
  CanonicalDigest = std.contract.from_predicate (fun s => std.string.is_match "^b3:[0-9a-f]{64}$" s),
}
"#;

    let scratch_a = ScratchDir::new("kamacite-repro-checkout-a");
    let scratch_b = ScratchDir::new("kamacite-repro-checkout-b");
    let checkout_a = scratch_a.0.join("demo");
    let checkout_b = scratch_b.0.join("demo");
    assert_ne!(checkout_a, checkout_b);

    scratch_a.put("demo/src/digest.rs", digest_rs);
    scratch_a.put("demo/contracts.ncl", contracts_ncl);
    scratch_b.put("demo/src/digest.rs", digest_rs);
    scratch_b.put("demo/contracts.ncl", contracts_ncl);

    let bin = env!("CARGO_BIN_EXE_vein");
    let run_in_checkout = |scratch: &ScratchDir, checkout: &Path| -> (String, serde_json::Value) {
        let cert_path = checkout.join("proofs/RustNickelEquivCerts.lean");
        let receipt_path = checkout.join("proofs/receipt.json");
        let cache_dir = scratch.0.join("cache");
        let out = Command::new(bin)
            .env("XDG_CACHE_HOME", &cache_dir)
            .env("PATH", &joined_path)
            .args(["--check-rust-nickel-drift", "--emit-lean-certs"])
            .arg(&cert_path)
            .arg("--emit-kamacite-receipt")
            .arg(&receipt_path)
            .arg(checkout)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "vein --emit-kamacite-receipt failed in {}:\nstdout={}\nstderr={}",
            checkout.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            receipt_path.is_file(),
            "receipt missing at {}",
            receipt_path.display()
        );
        let raw = fs::read_to_string(&receipt_path).unwrap();
        let parsed: serde_json::Value = serde_json::from_str(&raw).unwrap();
        (raw, parsed)
    };

    let (raw_a, receipt_a) = run_in_checkout(&scratch_a, &checkout_a);
    let (raw_b, receipt_b) = run_in_checkout(&scratch_b, &checkout_b);

    assert_eq!(
        receipt_a["passed"],
        serde_json::json!(true),
        "{receipt_a:#}"
    );
    assert_eq!(
        receipt_b["passed"],
        serde_json::json!(true),
        "{receipt_b:#}"
    );

    assert_eq!(
        receipt_a["receipt"]["cert_envelope"]["path"].as_str(),
        Some("proofs/RustNickelEquivCerts.lean"),
        "checkout_a receipt must record repo-relative logical cert path: {receipt_a:#}"
    );
    assert_eq!(
        receipt_b["receipt"]["cert_envelope"]["path"].as_str(),
        Some("proofs/RustNickelEquivCerts.lean"),
        "checkout_b receipt must record repo-relative logical cert path: {receipt_b:#}"
    );
    assert_eq!(
        receipt_a["json_projection"]["cert_envelope"]["path"].as_str(),
        Some("proofs/RustNickelEquivCerts.lean"),
        "checkout_a json_projection must record repo-relative logical cert path: {receipt_a:#}"
    );
    assert_eq!(
        receipt_b["json_projection"]["cert_envelope"]["path"].as_str(),
        Some("proofs/RustNickelEquivCerts.lean"),
        "checkout_b json_projection must record repo-relative logical cert path: {receipt_b:#}"
    );

    let id_a = receipt_a["receipt"]["receipt_identity"]["hex"]
        .as_str()
        .filter(|s| s.len() == 64)
        .unwrap_or_else(|| panic!("missing checkout_a receipt_identity.hex: {receipt_a:#}"));
    let id_b = receipt_b["receipt"]["receipt_identity"]["hex"]
        .as_str()
        .filter(|s| s.len() == 64)
        .unwrap_or_else(|| panic!("missing checkout_b receipt_identity.hex: {receipt_b:#}"));
    assert_eq!(
        receipt_a["receipt"]["receipt_identity"], receipt_b["receipt"]["receipt_identity"],
        "receipt_identity must be identical across different checkout directories:\nA={receipt_a:#}\nB={receipt_b:#}"
    );
    assert_eq!(id_a, id_b);

    let val_a = receipt_a["receipt"]["valence_projection_identity"]["hex"]
        .as_str()
        .filter(|s| s.len() == 64)
        .unwrap_or_else(|| {
            panic!("missing checkout_a valence_projection_identity.hex: {receipt_a:#}")
        });
    let val_b = receipt_b["receipt"]["valence_projection_identity"]["hex"]
        .as_str()
        .filter(|s| s.len() == 64)
        .unwrap_or_else(|| {
            panic!("missing checkout_b valence_projection_identity.hex: {receipt_b:#}")
        });
    assert_eq!(
        receipt_a["receipt"]["valence_projection_identity"],
        receipt_b["receipt"]["valence_projection_identity"],
        "valence_projection_identity must be identical across different checkout directories:\nA={receipt_a:#}\nB={receipt_b:#}"
    );
    assert_eq!(val_a, val_b);

    assert_eq!(
        raw_a, raw_b,
        "Kamacite receipt bytes must be bit-for-bit identical across different checkout directories"
    );
    assert!(
        !raw_a.contains(scratch_a.0.to_string_lossy().as_ref())
            && !raw_b.contains(scratch_b.0.to_string_lossy().as_ref()),
        "Kamacite receipt must not leak host/temp checkout directory paths"
    );
}

#[test]
fn cli_fix_all_drift_repairs_rust_and_unblocked_nickel_contracts_in_one_shot() {
    let _lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 31 one-shot test");
    let scratch = ScratchDir::new("cli-w31-fix-all-drift");
    let repo = scratch.0.join("demo");
    fs::create_dir_all(&repo).unwrap();

    // Two canonical lowercase 64-hex validators + one weaker uppercase-hex `.chars().all(...)`
    // validator + one canonical non-empty `is_stable_id` + one weaker empty-accepting `is_stable_id`.
    scratch.put(
        "demo/src/canon_a.rs",
        r#"
pub fn is_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub fn is_stable_id(value: &str) -> bool {
    !value.is_empty() && value.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
}
"#,
    );
    scratch.put(
        "demo/src/canon_b.rs",
        r#"
pub fn valid_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}

pub fn check_stable_id(value: &str) -> bool {
    !value.is_empty() && value.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
}
"#,
    );
    // Drifted Rust validators: uppercase hex (blocks Nickel tightening until fixed!) + missing !is_empty().
    scratch.put(
        "demo/src/drifted.rs",
        r#"
pub fn is_blake3_hex(value: &str) -> bool {
    value.len() == 64 && value.chars().all(|ch| ch.is_ascii_hexdigit())
}

pub fn is_stable_id(value: &str) -> bool {
    value.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
}
"#,
    );
    // Two weaker Nickel contracts: mixed-case hex (blocked before Stage 1!) + length-only 64-byte hex!
    scratch.put(
        "demo/contracts.ncl",
        r#"
let Blake3HexContract = std.contract.from_predicate (fun value =>
  std.is_string value && std.string.is_match "^[0-9a-fA-F]{64}$" value
) in
let Blake3Hex = std.contract.from_predicate (fun value =>
  std.is_string value && std.string.length value == 64
) in
{ Blake3HexContract, Blake3Hex }
"#,
    );

    let bin = env!("CARGO_BIN_EXE_vein");
    let cert_path = repo.join("proofs/RustNickelEquivCerts.lean");
    let mut cmd = Command::new(bin);
    cmd.args([
        "--no-cache",
        "--fix-all-drift",
        "--apply",
        "--emit-lean-certs",
        cert_path.to_str().unwrap(),
        "--json",
    ]);
    let has_compiler_lab = std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".cache/compiler-lab-target-w23/debug/compiler-lab"))
        .is_some_and(|p| p.is_file());
    if has_compiler_lab {
        cmd.arg("--verify-compiler-lab");
    }
    let out = cmd.arg(&repo).output().unwrap();
    assert!(
        out.status.success(),
        "--fix-all-drift --apply failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(json["mode"], "fix-all-drift");
    assert_eq!(json["applied"], true);
    assert_eq!(
        json["rust_repair_count"], 2,
        "expected 2 Lean-verified Rust repairs (lowercase-hex + non-empty-guard): {json:#}"
    );
    assert_eq!(
        json["nickel_repair_count"], 2,
        "expected 2 Lean-verified Nickel repairs (mixed-case hex + length-only 64): {json:#}"
    );
    assert_eq!(json["post_fix_high_confidence_weaker_rust_nickel_count"], 0);
    assert!(
        json["post_fix_proven_equivalent_count"]
            .as_u64()
            .unwrap_or(0)
            >= 6,
        "all 3 Rust hex validators x 2 Nickel contracts must prove equivalent: {json:#}"
    );
    if has_compiler_lab {
        assert_eq!(json["compiler_lab_audit"]["passed"], true);
        assert_eq!(
            json["compiler_lab_audit"]["unapproved_axioms"],
            serde_json::json!([])
        );
    }

    // Both CI regression gates MUST now pass with 0 high-confidence weaker drift!
    let sd_gate = Command::new(bin)
        .args([
            "--no-cache",
            "--find-semantic-drift",
            "--fail-on-weaker-drift",
        ])
        .arg(&repo)
        .output()
        .unwrap();
    assert!(
        sd_gate.status.success(),
        "post-fix --fail-on-weaker-drift must pass:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&sd_gate.stdout),
        String::from_utf8_lossy(&sd_gate.stderr)
    );

    let rn_gate = Command::new(bin)
        .args([
            "--no-cache",
            "--check-rust-nickel-drift",
            "--fail-on-weaker-rust-nickel-drift",
        ])
        .arg(&repo)
        .output()
        .unwrap();
    assert!(
        rn_gate.status.success(),
        "post-fix --fail-on-weaker-rust-nickel-drift must pass:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&rn_gate.stdout),
        String::from_utf8_lossy(&rn_gate.stderr)
    );
}

#[test]
fn cli_wave32_fix_all_drift_repairs_standalone_rust_from_nickel_multi_branch_and_broken_pipe() {
    let _lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 32 test");
    let scratch = ScratchDir::new("cli-w32-bidirectional-and-broken-pipe");
    let repo = scratch.0.join("trellis_mini");
    fs::create_dir_all(&repo).unwrap();

    // Standalone Rust `is_git_revision` has NO stricter Rust sibling, only a stricter Nickel
    // `GitRevision` contract; `is_blake3_digest_text` is strict Rust paired with a 2-branch `||`
    // mixed-case Nickel contract.
    let rust_git = scratch.put(
        "trellis_mini/src/git.rs",
        r#"pub fn is_git_revision(value: &str) -> bool {
    value.len() == 40 && value.bytes().all(|byte| byte.is_ascii_hexdigit())
}
"#,
    );
    scratch.put(
        "trellis_mini/src/digest.rs",
        r#"pub fn is_blake3_digest_text(value: &str) -> bool {
    let hex = value.strip_prefix("b3:").unwrap_or(value);
    hex.len() == 64 && hex.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}
"#,
    );
    let ncl_path = scratch.put(
        "trellis_mini/contracts.ncl",
        r#"{
  GitRevision = std.contract.from_predicate (fun value =>
    std.is_string value && std.string.is_match "^[0-9a-f]{40}$" value
  ),
  blake3_digest_text_contract = std.contract.from_predicate (fun value =>
    std.is_string value
      && (std.string.is_match "^[0-9a-fA-F]{64}$" value
        || std.string.is_match "^b3:[0-9a-fA-F]{64}$" value)
  ),
}
"#,
    );

    let bin = env!("CARGO_BIN_EXE_vein");
    let direct_cands = vein_core::nickel_rust_equiv::find_rust_nickel_candidates(
        &[(
            "trellis_mini".to_owned(),
            "src/digest.rs".to_owned(),
            fs::read_to_string(repo.join("src/digest.rs")).unwrap(),
        )],
        &[(
            "trellis_mini".to_owned(),
            "contracts.ncl".to_owned(),
            fs::read_to_string(&ncl_path)
                .unwrap()
                .replace("[0-9a-fA-F]", "[0-9a-f]"),
        )],
        3,
    );
    assert_eq!(direct_cands.len(), 1);
    let probe_file = scratch.0.join("direct_dual_equiv.lean");
    fs::write(&probe_file, &direct_cands[0].equiv_probe_lean).unwrap();
    let direct_lean = Command::new(&_lean_bin).arg(&probe_file).output().unwrap();
    assert!(
        direct_lean.status.success(),
        "direct dual-form equiv failed:\nprobe:\n{}\nstdout={}\nstderr={}",
        direct_cands[0].equiv_probe_lean,
        String::from_utf8_lossy(&direct_lean.stdout),
        String::from_utf8_lossy(&direct_lean.stderr)
    );
    let out = Command::new(bin)
        .args(["--no-cache", "--fix-all-drift", "--apply", "--json"])
        .arg(&repo)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "Wave 32 --fix-all-drift --apply failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(json["applied"], true, "{json:#}");
    assert_eq!(json["rust_repair_count"], 1, "{json:#}");
    assert_eq!(json["nickel_repair_count"], 1, "{json:#}");
    assert_eq!(json["post_fix_proven_equivalent_count"], 2, "{json:#}");
    assert_eq!(json["post_fix_drifted_count"], 0, "{json:#}");
    assert_eq!(
        json["post_fix_high_confidence_weaker_rust_nickel_count"], 0,
        "{json:#}"
    );

    let updated_git = fs::read_to_string(&rust_git).unwrap();
    assert!(
        updated_git.contains("|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase()"),
        "standalone Rust repair must have zero unused outer parens:\n{updated_git}"
    );
    assert!(
        !updated_git.contains("(byte.is_ascii_hexdigit()"),
        "must not emit unused outer parens:\n{updated_git}"
    );
    let updated_ncl = fs::read_to_string(&ncl_path).unwrap();
    assert!(
        !updated_ncl.contains("[0-9a-fA-F]"),
        "both branches of blake3_digest_text_contract must be tightened:\n{updated_ncl}"
    );
    assert!(updated_ncl.contains("^[0-9a-f]{64}$"));
    assert!(updated_ncl.contains("^b3:[0-9a-f]{64}$"));

    // Bug 4 regression: closing stdout early (BrokenPipe) must exit 0 with empty stderr.
    let mut child = Command::new(bin)
        .args(["--no-cache", "--json"])
        .arg(&repo)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    drop(child.stdout.take());
    let pipe_out = child.wait_with_output().unwrap();
    assert!(
        pipe_out.status.success(),
        "BrokenPipe must exit 0 silently; status={:?} stderr={}",
        pipe_out.status,
        String::from_utf8_lossy(&pipe_out.stderr)
    );
    assert!(
        pipe_out.stderr.is_empty(),
        "BrokenPipe must not print stderr noise: {}",
        String::from_utf8_lossy(&pipe_out.stderr)
    );
}

#[test]
fn cli_wave34_survives_deep_ast_nesting_empty_files_and_bom_crlf() {
    let _lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 34 test");
    let scratch = ScratchDir::new("cli-w34-fuzz-hardening");
    let repo = scratch.0.join("fuzz_repo");
    fs::create_dir_all(repo.join("src")).unwrap();

    // 250 nested parens previously overflowed Rayon's 2 MiB default worker stack in debug builds.
    let deep = format!(
        "pub fn deep(x: i32) -> i32 {{ {}x{} }}\n",
        "(".repeat(250),
        ")".repeat(250)
    );
    fs::write(repo.join("src/deep.rs"), deep).unwrap();
    fs::write(repo.join("src/empty.rs"), "").unwrap();
    // BOM + CRLF weak Rust validator paired with stricter Nickel contract.
    let bom_path = repo.join("src/bom_crlf.rs");
    fs::write(
        &bom_path,
        "\u{feff}pub fn is_git_revision(value: &str) -> bool {\r\n    value.len() == 40 && value.bytes().all(|b| b.is_ascii_hexdigit())\r\n}\r\n",
    )
    .unwrap();
    fs::write(
        repo.join("contracts.ncl"),
        "{\r\n  GitRevision = std.contract.from_predicate (fun s => std.string.is_match \"^[0-9a-f]{40}$\" s),\r\n}\r\n",
    )
    .unwrap();

    let bin = env!("CARGO_BIN_EXE_vein");
    let out = Command::new(bin)
        .args(["--no-cache", "--fix-all-drift", "--apply", "--json"])
        .arg(&repo)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "Wave 34 fuzz hardening failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(json["rust_repair_count"], 1, "{json:#}");
    assert_eq!(json["post_fix_proven_equivalent_count"], 1, "{json:#}");
    let repaired = fs::read_to_string(&bom_path).unwrap();
    assert!(repaired.starts_with('\u{feff}'), "BOM must be preserved");
    assert!(
        repaired.contains("|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()"),
        "BOM+CRLF repair must land at exact byte offset:\n{repaired}"
    );
}

#[test]
fn cli_wave36_fix_all_drift_repairs_non_empty_guard_rust_and_nickel_in_one_shot() {
    let _lean_bin = find_real_lean_binary()
        .expect("expected Lean 4 binary in $HOME/.elan/bin/lean or PATH for Wave 36 test");
    let scratch = ScratchDir::new("cli-w36-non-empty-fixpoint");
    let repo = scratch.0.join("id_repo");
    fs::create_dir_all(repo.join("src")).unwrap();
    fs::create_dir_all(repo.join("ncl")).unwrap();

    fs::write(
        repo.join("src/strict.rs"),
        r#"pub fn is_stable_id_1(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
}
pub fn is_stable_id_2(v: &str) -> bool {
    v.len() >= 1 && v.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
}
"#,
    )
    .unwrap();
    let weak_rs = repo.join("src/weak.rs");
    fs::write(
        &weak_rs,
        r#"pub fn is_stable_id_weak(s: &str) -> bool {
    s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
}
"#,
    )
    .unwrap();
    let schema_ncl = repo.join("ncl/schema.ncl");
    fs::write(
        &schema_ncl,
        "{\n  StableId = std.contract.from_predicate (fun s => std.string.is_match \"^[a-zA-Z0-9-]*$\" s),\n}\n",
    )
    .unwrap();

    let bin = env!("CARGO_BIN_EXE_vein");
    let out = Command::new(bin)
        .args(["--no-cache", "--fix-all-drift", "--apply", "--json"])
        .arg(&repo)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "Wave 36 --fix-all-drift failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(json["rust_repair_count"], 1, "{json:#}");
    assert_eq!(json["nickel_repair_count"], 1, "{json:#}");
    assert_eq!(
        json["post_fix_high_confidence_weaker_rust_nickel_count"], 0,
        "expected zero remaining high-confidence weaker drift:\n{json:#}"
    );
    assert_eq!(json["post_fix_proven_equivalent_count"], 3, "{json:#}");

    let repaired_rs = fs::read_to_string(&weak_rs).unwrap();
    assert!(
        repaired_rs.contains("!s.is_empty() && s.bytes().all("),
        "expected non-empty guard in weak.rs:\n{repaired_rs}"
    );
    let repaired_ncl = fs::read_to_string(&schema_ncl).unwrap();
    assert!(
        repaired_ncl.contains("^[a-zA-Z0-9-]+$"),
        "expected tightened Nickel regex in schema.ncl:\n{repaired_ncl}"
    );
}

#[test]
fn cli_wave36_diff_base_enforced_in_default_scan_mode() {
    let scratch = ScratchDir::new("cli-w36-diff-base-scan");
    let non_git = scratch.0.join("not_a_repo");
    fs::create_dir_all(non_git.join("src")).unwrap();
    fs::write(
        non_git.join("src/lib.rs"),
        "pub fn f(x: u32) -> u32 { x + 1 }\n",
    )
    .unwrap();

    let bin = env!("CARGO_BIN_EXE_vein");
    let bad = Command::new(bin)
        .args(["--no-cache", "--diff-base", "HEAD", "--json"])
        .arg(&non_git)
        .output()
        .unwrap();
    assert!(
        !bad.status.success(),
        "default scan with --diff-base on non-git dir must fail, got stdout={}",
        String::from_utf8_lossy(&bad.stdout)
    );

    // Real git repo: untouched clone pair is filtered out, touched clone pair is reported.
    let git_repo = scratch.0.join("git_repo");
    fs::create_dir_all(git_repo.join("src")).unwrap();
    let run_git = |args: &[&str]| {
        let out = Command::new("git")
            .arg("-C")
            .arg(&git_repo)
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
    };
    run_git(&["init", "-q"]);
    run_git(&["config", "user.email", "vein-test@example.com"]);
    run_git(&["config", "user.name", "Vein Test"]);
    let old_body = "pub fn old_a(x: u32, y: u32) -> u32 { let a = x.wrapping_add(y); let b = a.wrapping_mul(3); b ^ 0x55 }\n";
    let old_b = "pub fn old_b(x: u32, y: u32) -> u32 { let a = x.wrapping_add(y); let b = a.wrapping_mul(3); b ^ 0x55 }\n";
    fs::write(git_repo.join("src/old_a.rs"), old_body).unwrap();
    fs::write(git_repo.join("src/old_b.rs"), old_b).unwrap();
    run_git(&["add", "."]);
    run_git(&["commit", "-q", "-m", "base"]);

    // With no working-tree or branch diff against HEAD, --diff-base HEAD yields 0 matches.
    let clean = Command::new(bin)
        .args([
            "--no-cache",
            "--include-same-repo",
            "--min-tokens",
            "5",
            "--diff-base",
            "HEAD",
            "--json",
        ])
        .arg(&git_repo)
        .output()
        .unwrap();
    assert!(
        clean.status.success(),
        "clean git diff-base failed: {}",
        String::from_utf8_lossy(&clean.stderr)
    );
    let clean_json: serde_json::Value = serde_json::from_slice(&clean.stdout).unwrap();
    assert_eq!(
        clean_json["matches"].as_array().unwrap().len(),
        0,
        "untouched clones should be filtered out under --diff-base HEAD: {clean_json:#}"
    );

    // Edit old_b body in working tree (alpha-equivalent rename): now the seam touching old_b appears.
    fs::write(
        git_repo.join("src/old_b.rs"),
        "pub fn old_b(p: u32, q: u32) -> u32 { let a = p.wrapping_add(q); let b = a.wrapping_mul(3); b ^ 0x55 }\n",
    )
    .unwrap();
    let dirty = Command::new(bin)
        .args([
            "--no-cache",
            "--include-same-repo",
            "--min-tokens",
            "5",
            "--diff-base",
            "HEAD",
            "--json",
        ])
        .arg(&git_repo)
        .output()
        .unwrap();
    assert!(
        dirty.status.success(),
        "dirty git diff-base failed: {}",
        String::from_utf8_lossy(&dirty.stderr)
    );
    let dirty_json: serde_json::Value = serde_json::from_slice(&dirty.stdout).unwrap();
    assert_eq!(
        dirty_json["matches"].as_array().unwrap().len(),
        1,
        "touched clone must appear under --diff-base HEAD: {dirty_json:#}"
    );
}
