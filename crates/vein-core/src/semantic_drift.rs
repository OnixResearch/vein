//! Pure, zero-I/O semantic-drift candidate discovery and Lean 4 `bv_decide` counterexample
//! parser.
//!
//! Groups pure Rust functions by `(signature, algo_hash)` into equivalence classes, finds
//! high-similarity or same-named **non-equivalent** class pairs of the same type signature,
//! and synthesizes Lean 4 probes (`equiv`, `canonical → drift`, `drift → canonical`, and
//! pointwise `bv_decide` counterexample extraction). When `vein-cli` runs these probes
//! through Lean 4, `strictly-weaker` drift sites (such as validators accepting uppercase hex
//! where the canonical family requires lowercase) are reported with concrete counterexamples.

use std::collections::{BTreeMap, BTreeSet};

use crate::algo_equiv::{IndexedAlgoFn, index_algo_functions};
use crate::extract::lean_proof::{extract_lean_sig_key, synthesize_lean_drift_probes};

/// Configuration for [`find_semantic_drift_candidates`].
#[derive(Debug, Clone, Copy)]
pub struct SemanticDriftConfig {
    /// Minimum e-graph IR nodes per function (default `3`).
    pub min_nodes: usize,
    /// Minimum normalized canonical-IR token Jaccard similarity to compare two distinct
    /// equivalence classes that do not share a symbol name (default `0.55`).
    pub min_similarity: f64,
}

impl Default for SemanticDriftConfig {
    fn default() -> Self {
        Self {
            min_nodes: 3,
            min_similarity: 0.55,
        }
    }
}

/// Source location of one function participating in a semantic-drift class.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct DriftSite {
    pub repo: String,
    pub path: String,
    pub symbol: String,
    pub line: usize,
}

/// Relationship between a drift class and its canonical (majority) counterpart, determined
/// by Lean 4 kernel probes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum DriftRelation {
    /// `∀ x, canonical(x) = true → drift(x) = true`, and `∃ x, drift(x) ≠ canonical(x)`.
    /// High-severity validation weakening (e.g. accepting uppercase hex or missing a guard).
    StrictlyWeaker,
    /// `∀ x, drift(x) = true → canonical(x) = true`, and `∃ x, drift(x) ≠ canonical(x)`.
    /// Stricter domain refinement (e.g. additionally rejecting all-zero digests).
    StrictlyStronger,
    /// Neither direction holds universally; the two implementations diverge on both sides.
    Incomparable,
    /// Lean 4 proved full equivalence even though the e-graph hashes differed.
    ProvenEquivalent,
}

/// A pair of distinct same-signature pure function equivalence classes ready for Lean 4
/// drift probing.
#[derive(Debug, Clone)]
pub struct DriftCandidate {
    pub canonical_algo_hash: String,
    pub drift_algo_hash: String,
    pub canonical_sites: Vec<DriftSite>,
    pub drift_sites: Vec<DriftSite>,
    pub signature_key: String,
    pub shared_names: Vec<String>,
    pub token_similarity: f64,
    pub canonical_ir: String,
    pub drift_ir: String,
    pub equiv_probe_lean: String,
    pub left_implies_right_lean: Option<String>,
    pub right_implies_left_lean: Option<String>,
    pub pointwise_cex_lean: Option<String>,
}

/// Verified semantic-drift finding emitted by `vein --find-semantic-drift`.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct SemanticDriftFinding {
    pub canonical_algo_hash: String,
    pub drift_algo_hash: String,
    pub relation: DriftRelation,
    pub signature_key: String,
    pub shared_names: Vec<String>,
    pub token_similarity: f64,
    pub canonical_ir: String,
    pub drift_ir: String,
    pub canonical_sites: Vec<DriftSite>,
    pub drift_sites: Vec<DriftSite>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<String>,
}

/// Classify a candidate pair from the boolean pass/fail outcomes of its Lean 4 probes.
pub fn classify_drift_probes(
    equiv_ok: bool,
    left_implies_right_ok: bool,
    right_implies_left_ok: bool,
) -> DriftRelation {
    if equiv_ok {
        DriftRelation::ProvenEquivalent
    } else if left_implies_right_ok && !right_implies_left_ok {
        DriftRelation::StrictlyWeaker
    } else if !left_implies_right_ok && right_implies_left_ok {
        DriftRelation::StrictlyStronger
    } else {
        DriftRelation::Incomparable
    }
}

fn ir_token_set(ir: &str) -> BTreeSet<String> {
    ir.split(|c: char| c.is_whitespace() || c == '(' || c == ')')
        .filter(|tok| !tok.is_empty())
        .map(str::to_owned)
        .collect()
}

fn jaccard_tokens(a: &BTreeSet<String>, b: &BTreeSet<String>) -> f64 {
    if a.is_empty() && b.is_empty() {
        return 1.0;
    }
    let inter = a.intersection(b).count();
    let union = a.union(b).count();
    if union == 0 {
        0.0
    } else {
        inter as f64 / union as f64
    }
}

struct DriftClass {
    algo_hash: String,
    canonical_ir: String,
    ir_tokens: BTreeSet<String>,
    names: BTreeSet<String>,
    sites: Vec<DriftSite>,
    rep: IndexedAlgoFn,
}

/// Discover same-signature, non-equivalent pure function equivalence classes across `sources`
/// and synthesize Lean 4 equivalence, implication, and counterexample probes for each pair.
pub fn find_semantic_drift_candidates(
    sources: &[(String, String, String)],
    config: &SemanticDriftConfig,
) -> Vec<DriftCandidate> {
    let groups = index_algo_functions(sources, config.min_nodes);

    // Bucket Lean-translatable equivalence classes by their exact pure Rust signature key.
    let mut by_sig: BTreeMap<String, Vec<DriftClass>> = BTreeMap::new();
    for members in groups.into_values() {
        let mut by_sig_local: BTreeMap<String, Vec<IndexedAlgoFn>> = BTreeMap::new();
        for member in members {
            if let Some(sig_key) = extract_lean_sig_key(&member.item_fn) {
                by_sig_local.entry(sig_key).or_default().push(member);
            }
        }
        for (sig_key, sig_members) in by_sig_local {
            let mut iter = sig_members.into_iter();
            let Some(rep) = iter.next() else {
                continue;
            };
            let mut sites = vec![DriftSite {
                repo: rep.repo.clone(),
                path: rep.path.clone(),
                symbol: rep.symbol.clone(),
                line: rep.line,
            }];
            let mut names = BTreeSet::from([rep.symbol.clone()]);
            for m in iter {
                names.insert(m.symbol.clone());
                sites.push(DriftSite {
                    repo: m.repo,
                    path: m.path,
                    symbol: m.symbol,
                    line: m.line,
                });
            }
            sites.sort();
            let ir_tokens = ir_token_set(&rep.canonical_ir);
            by_sig.entry(sig_key).or_default().push(DriftClass {
                algo_hash: rep.algo_hash.clone(),
                canonical_ir: rep.canonical_ir.clone(),
                ir_tokens,
                names,
                sites,
                rep,
            });
        }
    }

    let mut candidates = Vec::new();
    for (sig_key, mut classes) in by_sig {
        if classes.len() < 2 {
            continue;
        }
        // Order deterministically: largest class first, then earliest site.
        classes.sort_by(|a, b| {
            (
                std::cmp::Reverse(a.sites.len()),
                a.sites.first(),
                a.algo_hash.as_str(),
            )
                .cmp(&(
                    std::cmp::Reverse(b.sites.len()),
                    b.sites.first(),
                    b.algo_hash.as_str(),
                ))
        });

        for i in 0..classes.len() {
            for j in (i + 1)..classes.len() {
                let canon = &classes[i];
                let drift = &classes[j];
                if canon.algo_hash == drift.algo_hash {
                    continue;
                }
                let shared_names: Vec<String> =
                    canon.names.intersection(&drift.names).cloned().collect();
                let sim = jaccard_tokens(&canon.ir_tokens, &drift.ir_tokens);
                if shared_names.is_empty() && sim < config.min_similarity {
                    continue;
                }
                let Some(probes) = synthesize_lean_drift_probes(
                    &canon.rep.item_fn,
                    &drift.rep.item_fn,
                    &canon.rep.lean_ctx,
                    &drift.rep.lean_ctx,
                ) else {
                    continue;
                };
                candidates.push(DriftCandidate {
                    canonical_algo_hash: canon.algo_hash.clone(),
                    drift_algo_hash: drift.algo_hash.clone(),
                    canonical_sites: canon.sites.clone(),
                    drift_sites: drift.sites.clone(),
                    signature_key: sig_key.clone(),
                    shared_names,
                    token_similarity: sim,
                    canonical_ir: canon.canonical_ir.clone(),
                    drift_ir: drift.canonical_ir.clone(),
                    equiv_probe_lean: probes.equiv_lean,
                    left_implies_right_lean: probes.left_implies_right_lean,
                    right_implies_left_lean: probes.right_implies_left_lean,
                    pointwise_cex_lean: probes.pointwise_cex_lean,
                });
            }
        }
    }

    candidates.sort_by(|a, b| {
        (
            a.shared_names.is_empty(),
            std::cmp::Reverse(a.canonical_sites.len()),
            std::cmp::Reverse(a.drift_sites.len()),
            a.canonical_sites.first(),
            a.drift_sites.first(),
        )
            .cmp(&(
                b.shared_names.is_empty(),
                std::cmp::Reverse(b.canonical_sites.len()),
                std::cmp::Reverse(b.drift_sites.len()),
                b.canonical_sites.first(),
                b.drift_sites.first(),
            ))
    });
    candidates
}

/// Extract concrete variable assignments from Lean 4 `bv_decide` counterexample output,
/// annotating printable ASCII byte values (e.g. `b = 67 ('C')`).
pub fn parse_bv_decide_counterexample(lean_output: &str) -> Option<String> {
    let marker = "consider the following assignment:";
    let idx = lean_output.find(marker)?;
    let tail = &lean_output[idx + marker.len()..];
    let mut assignments = Vec::new();
    for line in tail.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            if !assignments.is_empty() {
                break;
            }
            continue;
        }
        if trimmed.starts_with("error:")
            || trimmed.starts_with("warning:")
            || trimmed.starts_with('/')
        {
            break;
        }
        if let Some((lhs, rhs)) = trimmed.split_once('=') {
            let var = lhs.trim();
            let val = rhs.trim();
            if var.is_empty() || val.is_empty() {
                continue;
            }
            if let Ok(byte_val) = val.parse::<u8>()
                && byte_val.is_ascii_graphic()
                && var == "b"
            {
                assignments.push(format!("{var} = {byte_val} ('{}')", char::from(byte_val)));
            } else {
                assignments.push(format!("{var} = {val}"));
            }
        } else if !assignments.is_empty() {
            break;
        }
    }
    if assignments.is_empty() {
        None
    } else {
        Some(assignments.join(", "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_bv_decide_ascii_byte_and_scalar_counterexamples() {
        let out = "file.lean:10:2: error: The prover found a counterexample, consider the following assignment:\nb = 67\n";
        assert_eq!(
            parse_bv_decide_counterexample(out).as_deref(),
            Some("b = 67 ('C')")
        );

        let scalar_out = "Consider the following assignment:\n";
        assert!(parse_bv_decide_counterexample(scalar_out).is_none());

        let multi = "error: The prover found a counterexample, consider the following assignment:\narg_0 = 10\narg_1 = 20\n";
        assert_eq!(
            parse_bv_decide_counterexample(multi).as_deref(),
            Some("arg_0 = 10, arg_1 = 20")
        );
    }

    #[test]
    fn finds_uppercase_hex_drift_candidate_with_shared_name_and_probes() {
        let sources = vec![
            (
                "mantle".to_owned(),
                "crates/a/src/lib.rs".to_owned(),
                "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) }".to_owned(),
            ),
            (
                "mantle".to_owned(),
                "crates/b/src/lib.rs".to_owned(),
                "pub fn valid_digest(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }".to_owned(),
            ),
            (
                "mantle".to_owned(),
                "src/drift.rs".to_owned(),
                "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit()) }".to_owned(),
            ),
        ];
        let cands = find_semantic_drift_candidates(&sources, &SemanticDriftConfig::default());
        assert_eq!(cands.len(), 1);
        let c = &cands[0];
        assert_eq!(c.canonical_sites.len(), 2);
        assert_eq!(c.drift_sites.len(), 1);
        assert_eq!(c.shared_names, vec!["is_blake3_hex".to_owned()]);
        assert!(c.left_implies_right_lean.is_some());
        assert!(c.right_implies_left_lean.is_some());
        assert!(c.pointwise_cex_lean.is_some());
    }
}
