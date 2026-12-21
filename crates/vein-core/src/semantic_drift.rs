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

use syn::spanned::Spanned;

use crate::algo_equiv::{
    IndexedAlgoFn, group_indexed_algo_functions, index_algo_functions, index_algo_functions_in_file,
};
use crate::extract::lean_proof::{
    extract_lean_sig_key, synthesize_lean_drift_probes, synthesize_lean_equiv_theorem_with_context,
};
use crate::extract::{FileEdit, FileEditKind, apply_file_edits, line_col_to_byte_offset};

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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_input_witness: Option<String>,
    #[serde(default)]
    pub high_confidence: bool,
}

/// Return whether two canonical IRs differ *only* in their integer literal constants
/// (e.g., 40-char git SHA-1 vs 64-char BLAKE3 hex), which typically reflects distinct domain
/// formats rather than accidental policy weakening.
pub fn is_length_constant_only_diff(canonical_ir: &str, drift_ir: &str) -> bool {
    fn mask_ints(ir: &str) -> String {
        let mut out = String::with_capacity(ir.len());
        let bytes = ir.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if ir[i..].starts_with("int(")
                && let Some(close) = ir[i + 4..].find(')')
            {
                out.push_str("int(*)");
                i += 4 + close + 1;
                continue;
            }
            if let Some(ch) = ir[i..].chars().next() {
                out.push(ch);
                i += ch.len_utf8();
            } else {
                break;
            }
        }
        out
    }
    canonical_ir != drift_ir && mask_ints(canonical_ir) == mask_ints(drift_ir)
}

/// Generic boilerplate tokens ignored when checking domain-name affinity between two
/// function clusters.
const DOMAIN_NAME_STOPWORDS: &[&str] = &[
    "is",
    "valid",
    "validate",
    "check",
    "verify",
    "parse",
    "safe",
    "good",
    "ok",
    "from",
    "to",
    "as",
    "get",
    "has",
    "of",
    "the",
    "for",
    "in",
    "non",
    "empty",
    "ascii",
    "lower",
    "lowercase",
    "upper",
    "uppercase",
    "str",
    "bytes",
    "byte",
    "char",
    "len",
    "length",
    "canonical",
    "admissible",
    "allowed",
    "expected",
    "value",
    "input",
    "fn",
];

fn extract_domain_stems(sites: &[DriftSite]) -> BTreeSet<String> {
    let mut stems = BTreeSet::new();
    for site in sites {
        let leaf = site
            .symbol
            .rsplit("::")
            .next()
            .unwrap_or(site.symbol.as_str());
        for raw in leaf.split('_') {
            let tok = raw.to_ascii_lowercase();
            if tok.len() >= 3 && !DOMAIN_NAME_STOPWORDS.contains(&tok.as_str()) {
                stems.insert(tok);
            }
        }
    }
    stems
}

/// Returns `true` when the canonical and drifting function clusters refer to the same
/// domain concept (either an exact shared function name or at least one shared
/// domain-specific identifier stem like `blake3`, `digest`, `hex`, `path`, `segment`).
pub fn has_domain_name_affinity(
    canonical_sites: &[DriftSite],
    drift_sites: &[DriftSite],
    shared_names: &[String],
) -> bool {
    if !shared_names.is_empty() {
        return true;
    }
    let canon_stems = extract_domain_stems(canonical_sites);
    let drift_stems = extract_domain_stems(drift_sites);
    canon_stems.iter().any(|stem| drift_stems.contains(stem))
}

/// Inputs for domain-affinity high-confidence drift classification.
#[derive(Debug, Clone, Copy)]
pub struct DriftConfidenceInput<'a> {
    pub relation: DriftRelation,
    pub canonical_ir: &'a str,
    pub drift_ir: &'a str,
    pub shared_names: &'a [String],
    pub canonical_sites: &'a [DriftSite],
    pub drift_sites: &'a [DriftSite],
    pub counterexample: Option<&'a str>,
    pub include_cross_domain: bool,
}

/// Evaluate whether a semantic-drift finding is high-confidence enough to gate CI under
/// `--fail-on-weaker-drift`, factoring in domain-name affinity unless `include_cross_domain`
/// is set.
pub fn is_high_confidence_drift_with_affinity(input: &DriftConfidenceInput<'_>) -> bool {
    if !is_high_confidence_drift(
        input.relation,
        input.canonical_ir,
        input.drift_ir,
        input.shared_names,
        input.canonical_sites.len(),
        input.counterexample,
    ) {
        return false;
    }
    if input.include_cross_domain {
        return true;
    }
    has_domain_name_affinity(input.canonical_sites, input.drift_sites, input.shared_names)
}

/// Content-addressed BLAKE3 fingerprint of a [`DriftCandidate`]'s synthesized Lean 4 probes.
///
/// Keying the CLI's persistent probe cache on this fingerprint guarantees that any change to
/// the functions or `lean_proof.rs` codegen invalidates the cached verdict automatically.
pub fn drift_probe_fingerprint(cand: &DriftCandidate) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"vein-drift-probe-v1\0");
    hasher.update(cand.equiv_probe_lean.as_bytes());
    hasher.update(b"\0lr\0");
    if let Some(src) = &cand.left_implies_right_lean {
        hasher.update(src.as_bytes());
    }
    hasher.update(b"\0rl\0");
    if let Some(src) = &cand.right_implies_left_lean {
        hasher.update(src.as_bytes());
    }
    hasher.update(b"\0cex\0");
    if let Some(src) = &cand.pointwise_cex_lean {
        hasher.update(src.as_bytes());
    }
    hasher.finalize().to_hex().to_string()
}

/// Evaluate whether a semantic-drift finding is high-confidence enough to gate CI under
/// `--fail-on-weaker-drift`: excludes intentional length-constant-only diffs (like 40 vs 64)
/// and requires either an exact shared function name or a multi-site canonical majority with
/// a concrete counterexample.
pub fn is_high_confidence_drift(
    relation: DriftRelation,
    canonical_ir: &str,
    drift_ir: &str,
    shared_names: &[String],
    canonical_site_count: usize,
    counterexample: Option<&str>,
) -> bool {
    if relation == DriftRelation::ProvenEquivalent {
        return false;
    }
    if is_length_constant_only_diff(canonical_ir, drift_ir) {
        return false;
    }
    if !shared_names.is_empty()
        && (canonical_site_count >= 2
            || (relation == DriftRelation::StrictlyWeaker && counterexample.is_some()))
    {
        return true;
    }
    relation == DriftRelation::StrictlyWeaker
        && canonical_site_count >= 2
        && counterexample.is_some()
}

fn extract_ir_len_constant(ir: &str) -> Option<usize> {
    let marker = "(eq (len $";
    let start = ir.find(marker)?;
    let tail = &ir[start + marker.len()..];
    let int_start = tail.find("int(")?;
    let after = &tail[int_start + 4..];
    let end = after.find(')')?;
    after[..end]
        .parse::<usize>()
        .ok()
        .filter(|&n| n > 0 && n <= 256)
}

fn extract_ir_strip_prefix(ir: &str) -> Option<String> {
    let marker = "(strip_prefix $P0 str(\"";
    let start = ir.find(marker)?;
    let tail = &ir[start + marker.len()..];
    let end = tail.find("\"))")?;
    Some(tail[..end].to_owned())
}

fn extract_cex_byte(counterexample: &str) -> Option<u8> {
    let (_, rhs) = counterexample.split_once('=')?;
    let num_tok = rhs.split_whitespace().next()?;
    num_tok.parse::<u8>().ok()
}

fn extract_ir_str_literals_after(ir: &str, needle: &str, out: &mut BTreeSet<String>) {
    let mut rest = ir;
    while let Some(pos) = rest.find(needle) {
        let after = &rest[pos + needle.len()..];
        let mut lit = String::new();
        let mut chars = after.chars();
        let mut closed = false;
        while let Some(c) = chars.next() {
            if c == '\\' {
                let Some(esc) = chars.next() else {
                    break;
                };
                match esc {
                    '\\' => lit.push('\\'),
                    '"' => lit.push('"'),
                    'n' => lit.push('\n'),
                    'r' => lit.push('\r'),
                    't' => lit.push('\t'),
                    other => lit.push(other),
                }
            } else if c == '"' {
                closed = true;
                break;
            } else {
                lit.push(c);
            }
        }
        if closed {
            out.insert(lit);
        }
        rest = after;
    }
}

fn collect_ir_witness_exclusions(
    ir: &str,
    excluded_exact: &mut BTreeSet<String>,
    forbidden_prefixes: &mut BTreeSet<String>,
    forbidden_suffixes: &mut BTreeSet<String>,
) {
    extract_ir_str_literals_after(ir, "(ne $P0 str(\"", excluded_exact);
    extract_ir_str_literals_after(ir, "(not (eq $P0 str(\"", excluded_exact);
    extract_ir_str_literals_after(ir, "(not (starts_with $P0 str(\"", forbidden_prefixes);
    extract_ir_str_literals_after(ir, "(not (ends_with $P0 str(\"", forbidden_suffixes);
}

/// Lift a byte-level `bv_decide` counterexample (or structural guard difference like the
/// non-zero record guard `byte(48)`) into a concrete full `&str` witness input (e.g.
/// `"CCCC...C"` or `"0000...0"`), avoiding string exclusion guards such as `s != "."` or
/// `!s.starts_with("/")` present in either IR.
pub fn synthesize_full_input_witness(
    canonical_ir: &str,
    drift_ir: &str,
    counterexample: Option<&str>,
) -> Option<String> {
    let prefix = extract_ir_strip_prefix(canonical_ir)
        .or_else(|| extract_ir_strip_prefix(drift_ir))
        .unwrap_or_default();
    let len = extract_ir_len_constant(canonical_ir).or_else(|| extract_ir_len_constant(drift_ir));

    let mut excluded_exact = BTreeSet::new();
    let mut forbidden_prefixes = BTreeSet::new();
    let mut forbidden_suffixes = BTreeSet::new();
    collect_ir_witness_exclusions(
        canonical_ir,
        &mut excluded_exact,
        &mut forbidden_prefixes,
        &mut forbidden_suffixes,
    );
    collect_ir_witness_exclusions(
        drift_ir,
        &mut excluded_exact,
        &mut forbidden_prefixes,
        &mut forbidden_suffixes,
    );
    let is_blocked = |candidate: &str| -> bool {
        excluded_exact.contains(candidate)
            || forbidden_prefixes
                .iter()
                .any(|p| !p.is_empty() && candidate.starts_with(p.as_str()))
            || forbidden_suffixes
                .iter()
                .any(|s| !s.is_empty() && candidate.ends_with(s.as_str()))
    };

    if let Some(cex) = counterexample
        && let Some(b) = extract_cex_byte(cex)
        && b.is_ascii_graphic()
    {
        let ch = char::from(b);
        let default = format!("{prefix}{}", ch.to_string().repeat(len.unwrap_or(1)));
        if !is_blocked(&default) {
            return Some(default);
        }
        let pad = if ch == 'a' { 'b' } else { 'a' };
        let alternatives: Vec<String> = match len {
            None => vec![
                format!("{prefix}{pad}{ch}"),
                format!("{prefix}{ch}{pad}"),
                format!("{prefix}{pad}{ch}{pad}"),
                format!("{prefix}{ch}{ch}{ch}"),
                format!("{prefix}{pad}{ch}0"),
            ],
            Some(n) if n >= 2 => {
                let tail = ch.to_string().repeat(n - 1);
                let mid = ch.to_string().repeat(n.saturating_sub(2));
                let mut alts = vec![
                    format!("{prefix}{pad}{tail}"),
                    format!("{prefix}{tail}{pad}"),
                ];
                if n >= 3 {
                    alts.push(format!("{prefix}{pad}{mid}{pad}"));
                }
                alts
            }
            Some(_) => Vec::new(),
        };
        return alternatives.into_iter().find(|cand| !is_blocked(cand));
    }

    // All-zero record digest refinement (`iter_any (bytes $P0) $B0 (ne $B0 byte(48))`):
    let zero_guard = "(ne $B0 byte(48))";
    if (canonical_ir.contains(zero_guard) ^ drift_ir.contains(zero_guard))
        && let Some(n) = len
    {
        let zero_witness = format!("{prefix}{}", "0".repeat(n));
        if !is_blocked(&zero_witness) {
            return Some(zero_witness);
        }
    }

    // Missing non-empty guard (`!s.is_empty()` / `s.len() >= 1` vs unconstrained `bytes().all(...)`):
    if (ir_has_non_empty_guard(canonical_ir) ^ ir_has_non_empty_guard(drift_ir))
        && !canonical_ir.contains("(eq (len $P0)")
        && !drift_ir.contains("(eq (len $P0)")
        && !is_blocked(&prefix)
    {
        return Some(prefix);
    }

    None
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

struct DriftClass<'a> {
    algo_hash: String,
    canonical_ir: String,
    ir_tokens: BTreeSet<String>,
    names: BTreeSet<String>,
    sites: Vec<DriftSite>,
    rep: &'a IndexedAlgoFn,
}

/// Discover same-signature, non-equivalent pure function equivalence classes from pre-indexed
/// `groups` and synthesize Lean 4 equivalence, implication, and counterexample probes for each
/// pair.
pub fn find_semantic_drift_candidates_from_groups(
    groups: &BTreeMap<(usize, String), Vec<IndexedAlgoFn>>,
    config: &SemanticDriftConfig,
) -> Vec<DriftCandidate> {
    // Bucket Lean-translatable equivalence classes by their exact pure Rust signature key.
    let mut by_sig: BTreeMap<String, Vec<DriftClass<'_>>> = BTreeMap::new();
    for members in groups.values() {
        let mut by_sig_local: BTreeMap<String, Vec<&IndexedAlgoFn>> = BTreeMap::new();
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
                    repo: m.repo.clone(),
                    path: m.path.clone(),
                    symbol: m.symbol.clone(),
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

/// One cross-repo semantic-drift candidate pairing an edited pure Rust function against an
/// IR-enriched canonical entry in [`crate::fleet_index::FleetLeafIndex`].
#[derive(Debug, Clone, PartialEq)]
pub struct FleetWeakerDriftMatch {
    pub edited_site: DriftSite,
    pub edited_algo_hash: String,
    pub edited_ir: String,
    pub canonical_entry: crate::fleet_index::FleetLeafEntry,
    pub signature_key: String,
    pub token_similarity: f64,
    pub shared_names: Vec<String>,
}

/// Compare pure Rust functions in one `(repo_name, rel_path, source)` file against IR-enriched
/// canonical entries in `fleet_index`, returning deterministic cross-repo drift candidates
/// even when the enclosing repository contains only a single file.
pub fn find_fleet_drift_candidates_for_source(
    repo_name: &str,
    rel_path: &str,
    source: &str,
    fleet_index: &crate::fleet_index::FleetLeafIndex,
    min_nodes: usize,
) -> Vec<FleetWeakerDriftMatch> {
    let edited_entries =
        crate::algo_equiv::index_algo_functions_in_file(repo_name, rel_path, source, min_nodes);
    if edited_entries.is_empty() {
        return Vec::new();
    }

    let min_sim = SemanticDriftConfig::default().min_similarity;
    let mut matches = Vec::new();

    for edited in &edited_entries {
        let Ok(item_fn) = syn::parse_str::<syn::ItemFn>(&edited.item_fn_tokens) else {
            continue;
        };
        let Some(edited_sig_key) = extract_lean_sig_key(&item_fn) else {
            continue;
        };
        let edited_tokens = ir_token_set(&edited.canonical_ir);
        let edited_short = edited.symbol.rsplit("::").next().unwrap_or(&edited.symbol);
        let edited_site = DriftSite {
            repo: repo_name.to_owned(),
            path: rel_path.to_owned(),
            symbol: edited.symbol.clone(),
            line: edited.line,
        };

        for entry in &fleet_index.entries {
            if entry.repo == repo_name
                || entry.package_name == repo_name
                || entry.crate_name == repo_name
            {
                continue;
            }
            if entry.param_count != edited.param_count {
                continue;
            }
            let (Some(entry_algo_hash), Some(entry_ir), Some(entry_sig_key)) = (
                entry.algo_hash.as_deref(),
                entry.canonical_ir.as_deref(),
                entry.signature_key.as_deref(),
            ) else {
                continue;
            };
            if entry_sig_key != edited_sig_key || entry_algo_hash == edited.algo_hash {
                continue;
            }
            if is_length_constant_only_diff(entry_ir, &edited.canonical_ir) {
                continue;
            }

            let canonical_site = DriftSite {
                repo: entry.package_name.clone(),
                path: entry.source_path.clone(),
                symbol: entry.fn_name.clone(),
                line: entry.start_line,
            };
            let shared_names = if entry.fn_name == edited.symbol || entry.fn_name == edited_short {
                vec![entry.fn_name.clone()]
            } else {
                Vec::new()
            };
            let canon_tokens = ir_token_set(entry_ir);
            let sim = jaccard_tokens(&canon_tokens, &edited_tokens);
            if shared_names.is_empty() && sim < min_sim {
                continue;
            }
            if !has_domain_name_affinity(
                std::slice::from_ref(&canonical_site),
                std::slice::from_ref(&edited_site),
                &shared_names,
            ) {
                continue;
            }

            matches.push(FleetWeakerDriftMatch {
                edited_site: edited_site.clone(),
                edited_algo_hash: edited.algo_hash.clone(),
                edited_ir: edited.canonical_ir.clone(),
                canonical_entry: entry.clone(),
                signature_key: edited_sig_key.clone(),
                token_similarity: sim,
                shared_names,
            });
        }
    }

    matches.sort_by(|a, b| {
        (
            &a.edited_site,
            a.shared_names.is_empty(),
            std::cmp::Reverse(a.token_similarity.to_bits()),
            a.canonical_entry.qualified_path.as_str(),
        )
            .cmp(&(
                &b.edited_site,
                b.shared_names.is_empty(),
                std::cmp::Reverse(b.token_similarity.to_bits()),
                b.canonical_entry.qualified_path.as_str(),
            ))
    });
    matches
}

/// Actionable 1-line body-delegation repair span redirecting a duplicate or drifted free
/// function to a canonical owned fleet primitive.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetDelegationRepair {
    pub start_byte: usize,
    pub end_byte: usize,
    pub replacement: String,
    pub description: String,
}

/// Plan a safe 1-line body-delegation repair replacing the body of `(symbol, start_line)` in
/// `source` with `{ <qualified_path>(args...) }` when `entry` is a free function with matching
/// parameter count and every local parameter is a simple identifier pattern.
pub fn plan_fleet_primitive_delegation_repair(
    source: &str,
    symbol: &str,
    start_line: usize,
    entry: &crate::fleet_index::FleetLeafEntry,
) -> Option<FleetDelegationRepair> {
    if entry.unit_kind != crate::normalize::UnitKind::Function {
        return None;
    }
    let parsed = syn::parse_file(source).ok()?;
    let func = find_item_fn_at_site(&parsed.items, symbol, start_line)?;
    if func.sig.inputs.len() != entry.param_count {
        return None;
    }
    let mut arg_names = Vec::with_capacity(func.sig.inputs.len());
    for input in &func.sig.inputs {
        match input {
            syn::FnArg::Typed(pat_ty) => match pat_ty.pat.as_ref() {
                syn::Pat::Ident(pat_ident) => arg_names.push(pat_ident.ident.to_string()),
                _ => return None,
            },
            syn::FnArg::Receiver(_) => return None,
        }
    }
    let start_byte = line_col_to_byte_offset(source, func.block.span().start())?;
    let end_byte = line_col_to_byte_offset(source, func.block.span().end())?;
    if start_byte >= end_byte || end_byte > source.len() {
        return None;
    }
    let replacement = format!("{{ {}({}) }}", entry.qualified_path, arg_names.join(", "));
    let mut candidate = String::with_capacity(source.len() + replacement.len());
    candidate.push_str(&source[..start_byte]);
    candidate.push_str(&replacement);
    candidate.push_str(&source[end_byte..]);
    syn::parse_file(&candidate).ok()?;
    Some(FleetDelegationRepair {
        start_byte,
        end_byte,
        replacement,
        description: format!(
            "delegate `{symbol}` to canonical `{}`",
            entry.qualified_path
        ),
    })
}

/// Discover same-signature, non-equivalent pure function equivalence classes across `sources`
/// and synthesize Lean 4 equivalence, implication, and counterexample probes for each pair.
pub fn find_semantic_drift_candidates(
    sources: &[(String, String, String)],
    config: &SemanticDriftConfig,
) -> Vec<DriftCandidate> {
    let groups = index_algo_functions(sources, config.min_nodes);
    find_semantic_drift_candidates_from_groups(&groups, config)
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

/// One deterministic, fail-closed in-place repair plan for a high-confidence
/// `StrictlyWeaker` Rust validator discovered by semantic-drift analysis.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct RustDriftRepairPlan {
    pub repo: String,
    pub path: String,
    pub symbol: String,
    pub line: usize,
    pub repair_kind: String,
    pub edit: FileEdit,
    pub repaired_source: String,
    pub canonical_site: DriftSite,
    pub summary: String,
}

pub(crate) fn find_item_fn_at_site<'a>(
    items: &'a [syn::Item],
    symbol: &str,
    line: usize,
) -> Option<&'a syn::ItemFn> {
    let short_name = symbol.rsplit("::").next().unwrap_or(symbol);
    for item in items {
        match item {
            syn::Item::Fn(func)
                if func.sig.ident == short_name && func.sig.ident.span().start().line == line =>
            {
                return Some(func);
            }
            syn::Item::Mod(m) => {
                if let Some((_, sub_items)) = &m.content
                    && let Some(found) = find_item_fn_at_site(sub_items, symbol, line)
                {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

pub(crate) fn single_str_param_name(func: &syn::ItemFn) -> Option<String> {
    if func.sig.inputs.len() != 1 {
        return None;
    }
    let syn::FnArg::Typed(pat_ty) = func.sig.inputs.first()? else {
        return None;
    };
    let syn::Pat::Ident(pat_ident) = pat_ty.pat.as_ref() else {
        return None;
    };
    let syn::Type::Reference(ty_ref) = pat_ty.ty.as_ref() else {
        return None;
    };
    let syn::Type::Path(ty_path) = ty_ref.elem.as_ref() else {
        return None;
    };
    if ty_path.path.is_ident("str") {
        Some(pat_ident.ident.to_string())
    } else {
        None
    }
}

fn ir_has_non_empty_guard(ir: &str) -> bool {
    ir.contains("(not (is_empty $P0))")
        || ir.contains("(ne (len $P0) int(0))")
        || ir.contains("(ne int(0) (len $P0))")
        || ir.contains("(gt (len $P0) int(0))")
        || ir.contains("(ge (len $P0) int(1))")
        || ir.contains("(lt int(0) (len $P0))")
        || ir.contains("(le int(1) (len $P0))")
}

fn canonical_ir_is_lowercase_hex(ir: &str) -> bool {
    ir.contains("is_ascii_lower_hex")
        || (ir.contains("is_ascii_hexdigit") && ir.contains("is_ascii_uppercase"))
        || (ir.contains("byte(97)") && ir.contains("byte(102)"))
}

fn finding_has_uppercase_hex_cex(finding: &SemanticDriftFinding) -> bool {
    if let Some(cex) = finding.counterexample.as_deref()
        && let Some(b) = extract_cex_byte(cex)
        && matches!(b, b'A'..=b'F')
    {
        return true;
    }
    finding
        .full_input_witness
        .as_deref()
        .is_some_and(|w| w.bytes().any(|b| matches!(b, b'A'..=b'F')))
}

pub(crate) fn build_lowercase_hex_repair(
    source: &str,
    body_start: usize,
    body_end: usize,
) -> Option<(usize, usize, String)> {
    let body_slice = source.get(body_start..body_end)?;
    if body_slice.contains("is_ascii_uppercase") || body_slice.contains("is_ascii_lowercase") {
        return None;
    }

    // Strategy A: bare function-path argument `u8::is_ascii_hexdigit` / `char::is_ascii_hexdigit`.
    for (needle, replacement) in [
        (
            "u8::is_ascii_hexdigit",
            "|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase()",
        ),
        (
            "char::is_ascii_hexdigit",
            "|ch| ch.is_ascii_hexdigit() && !ch.is_ascii_uppercase()",
        ),
    ] {
        let hits: Vec<(usize, &str)> = body_slice.match_indices(needle).collect();
        if hits.len() == 1 {
            let start = body_start + hits[0].0;
            let end = start + needle.len();
            return Some((start, end, replacement.to_owned()));
        }
    }

    // Strategy B: `<ident>.is_ascii_hexdigit()` inside closure body.
    let method_needle = ".is_ascii_hexdigit()";
    let hits: Vec<(usize, &str)> = body_slice.match_indices(method_needle).collect();
    if hits.len() == 1 {
        let dot_rel = hits[0].0;
        let prefix = body_slice.get(..dot_rel)?;
        let ident_len = prefix
            .bytes()
            .rev()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        if ident_len > 0 {
            let ident_start_rel = dot_rel - ident_len;
            let ident = prefix.get(ident_start_rel..dot_rel)?;
            // Refuse if preceded by `.` or `::` (field/path receiver like `x.y.is_ascii_hexdigit()`).
            let before_ident = prefix.as_bytes().get(ident_start_rel.wrapping_sub(1));
            if ident_start_rel == 0 || !matches!(before_ident, Some(b'.' | b':')) {
                let start = body_start + ident_start_rel;
                let end = body_start + dot_rel + method_needle.len();
                let preceding_non_ws = prefix
                    .get(..ident_start_rel)
                    .and_then(|s| s.bytes().rev().find(|b| !b.is_ascii_whitespace()));
                let needs_parens = matches!(preceding_non_ws, Some(b'!' | b'='));
                let replacement = if needs_parens {
                    format!("({ident}.is_ascii_hexdigit() && !{ident}.is_ascii_uppercase())")
                } else {
                    format!("{ident}.is_ascii_hexdigit() && !{ident}.is_ascii_uppercase()")
                };
                return Some((start, end, replacement));
            }
        }
    }

    None
}

pub(crate) fn build_non_empty_guard_repair(
    source: &str,
    func: &syn::ItemFn,
    param_name: &str,
) -> Option<(usize, usize, String)> {
    if func.block.stmts.len() != 1 {
        return None;
    }
    let syn::Stmt::Expr(expr, None) = &func.block.stmts[0] else {
        return None;
    };
    let expr_start = line_col_to_byte_offset(source, expr.span().start())?;
    let expr_end = line_col_to_byte_offset(source, expr.span().end())?;
    let expr_text = source.get(expr_start..expr_end)?;
    if expr_text.contains("is_empty") {
        return None;
    }
    let needs_parens = matches!(
        expr,
        syn::Expr::Binary(b) if matches!(b.op, syn::BinOp::Or(_))
    );
    let replacement = if needs_parens {
        format!("!{param_name}.is_empty() && ({expr_text})")
    } else {
        format!("!{param_name}.is_empty() && {expr_text}")
    };
    Some((expr_start, expr_end, replacement))
}

/// Synthesize deterministic, fail-closed in-place Rust repair plans for high-confidence
/// `StrictlyWeaker` semantic-drift findings:
///
/// 1. `lowercase-hex`: tightens `.is_ascii_hexdigit()` / `u8::is_ascii_hexdigit` /
///    `char::is_ascii_hexdigit` to reject uppercase ASCII hex digits when the canonical
///    family enforces lowercase hex and Lean 4 produced an `'A'..='F'` counterexample.
/// 2. `non-empty-guard`: prepends `!<param>.is_empty() && (...)` when the canonical family
///    guards `(not (is_empty $P0))` and the drifted single-expression `&str -> bool` function
///    omits it.
///
/// Every plan is syntax-checked via `syn::parse_file` and should be Lean-4-verified via
/// [`synthesize_rust_drift_repair_lean_probe`] before writing to disk.
pub fn plan_semantic_drift_repairs(
    findings: &[SemanticDriftFinding],
    rust_sources: &[(String, String, String)],
) -> Vec<RustDriftRepairPlan> {
    let mut source_map: BTreeMap<(&str, &str), &str> = BTreeMap::new();
    for (repo, path, source) in rust_sources {
        source_map.insert((repo.as_str(), path.as_str()), source.as_str());
    }

    let mut seen_sites: BTreeSet<DriftSite> = BTreeSet::new();
    let mut plans: Vec<RustDriftRepairPlan> = Vec::new();

    for finding in findings {
        if !(finding.high_confidence && finding.relation == DriftRelation::StrictlyWeaker) {
            continue;
        }
        let Some(canonical_site) = finding.canonical_sites.first().cloned() else {
            continue;
        };

        let want_lower_hex = canonical_ir_is_lowercase_hex(&finding.canonical_ir)
            && !canonical_ir_is_lowercase_hex(&finding.drift_ir)
            && finding_has_uppercase_hex_cex(finding);
        let want_non_empty = ir_has_non_empty_guard(&finding.canonical_ir)
            && !ir_has_non_empty_guard(&finding.drift_ir)
            && !finding.drift_ir.contains("(eq (len $P0)");
        if !want_lower_hex && !want_non_empty {
            continue;
        }

        for site in &finding.drift_sites {
            if !seen_sites.insert(site.clone()) {
                continue;
            }
            let Some(&source) = source_map.get(&(site.repo.as_str(), site.path.as_str())) else {
                continue;
            };
            let Ok(parsed) = syn::parse_file(source) else {
                continue;
            };
            let Some(func) = find_item_fn_at_site(&parsed.items, &site.symbol, site.line) else {
                continue;
            };
            let Some(body_start) = line_col_to_byte_offset(source, func.block.span().start())
            else {
                continue;
            };
            let Some(body_end) = line_col_to_byte_offset(source, func.block.span().end()) else {
                continue;
            };

            let repair_spec = if want_lower_hex {
                build_lowercase_hex_repair(source, body_start, body_end)
                    .map(|(s, e, r)| ("lowercase-hex", s, e, r))
            } else if want_non_empty {
                single_str_param_name(func)
                    .and_then(|param| build_non_empty_guard_repair(source, func, &param))
                    .map(|(s, e, r)| ("non-empty-guard", s, e, r))
            } else {
                None
            };
            let Some((kind, start_byte, end_byte, replacement)) = repair_spec else {
                continue;
            };

            let edit = FileEdit {
                repo: site.repo.clone(),
                path: site.path.clone(),
                kind: FileEditKind::ReplaceSpan,
                start_byte,
                end_byte,
                replacement,
                description: format!(
                    "tighten `{}` ({kind}) to match canonical `{}`",
                    site.symbol, canonical_site.symbol
                ),
            };
            let Ok(repaired_source) = apply_file_edits(Some(source), &[&edit]) else {
                continue;
            };
            // Syntax gate: never emit a repair that fails to parse cleanly.
            if syn::parse_file(&repaired_source).is_err() {
                continue;
            }
            let summary = format!(
                "repair {}/{}:{} `{}` ({kind}) to match {}/{}:{} `{}`",
                site.repo,
                site.path,
                site.line,
                site.symbol,
                canonical_site.repo,
                canonical_site.path,
                canonical_site.line,
                canonical_site.symbol
            );
            plans.push(RustDriftRepairPlan {
                repo: site.repo.clone(),
                path: site.path.clone(),
                symbol: site.symbol.clone(),
                line: site.line,
                repair_kind: kind.to_owned(),
                edit,
                repaired_source,
                canonical_site: canonical_site.clone(),
                summary,
            });
        }
    }

    plans.sort_by(|a, b| {
        (a.repo.as_str(), a.path.as_str(), a.line, a.symbol.as_str()).cmp(&(
            b.repo.as_str(),
            b.path.as_str(),
            b.line,
            b.symbol.as_str(),
        ))
    });
    plans
}

/// Synthesize a self-contained Lean 4 equivalence probe proving that the repaired Rust
/// validator in `plan` is mathematically `ProvenEquivalent` to its canonical sibling
/// (`plan.canonical_site`), with 0 `sorry` and 0 `axiom`.
pub fn synthesize_rust_drift_repair_lean_probe(
    plan: &RustDriftRepairPlan,
    canonical_source: &str,
    min_nodes: usize,
) -> Option<String> {
    let repaired_entries = index_algo_functions_in_file(
        &plan.repo,
        &plan.path,
        &plan.repaired_source,
        min_nodes.min(1),
    );
    let repaired_fn = group_indexed_algo_functions(repaired_entries)
        .into_values()
        .flatten()
        .find(|m| m.symbol == plan.symbol && m.line == plan.line)?;

    let canonical_entries = index_algo_functions_in_file(
        &plan.canonical_site.repo,
        &plan.canonical_site.path,
        canonical_source,
        min_nodes.min(1),
    );
    let canonical_fn = group_indexed_algo_functions(canonical_entries)
        .into_values()
        .flatten()
        .find(|m| m.symbol == plan.canonical_site.symbol && m.line == plan.canonical_site.line)?;

    synthesize_lean_equiv_theorem_with_context(
        &repaired_fn.item_fn,
        &canonical_fn.item_fn,
        &repaired_fn.lean_ctx,
        &canonical_fn.lean_ctx,
    )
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

    #[test]
    fn high_confidence_filter_suppresses_length_only_diffs_and_synthesizes_full_witness() {
        let ir_64 =
            "(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_lower_hex $B0)))";
        let ir_40 =
            "(and (eq (len $P0) int(40)) (iter_all (bytes $P0) $B0 (is_ascii_lower_hex $B0)))";
        let ir_any =
            "(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_hexdigit $B0)))";
        let ir_rec = "(and (and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_lower_hex $B0))) (iter_any (bytes $P0) $B0 (ne $B0 byte(48))))";

        assert!(is_length_constant_only_diff(ir_64, ir_40));
        assert!(!is_length_constant_only_diff(ir_64, ir_any));
        assert!(!is_high_confidence_drift(
            DriftRelation::Incomparable,
            ir_64,
            ir_40,
            &["is_hex".to_owned()],
            10,
            None
        ));
        assert!(is_high_confidence_drift(
            DriftRelation::StrictlyWeaker,
            ir_64,
            ir_any,
            &["is_blake3_hex".to_owned()],
            28,
            Some("b = 67 ('C')")
        ));
        assert_eq!(
            synthesize_full_input_witness(ir_64, ir_any, Some("b = 67 ('C')")),
            Some("C".repeat(64))
        );
        assert_eq!(
            synthesize_full_input_witness(ir_64, ir_rec, None),
            Some("0".repeat(64))
        );
    }

    #[test]
    fn domain_name_affinity_eliminates_cross_domain_false_positives() {
        let ir_strict =
            "(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_lower_hex $B0)))";
        let ir_weak =
            "(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_hexdigit $B0)))";
        let site = |sym: &str| DriftSite {
            repo: "mantle".to_owned(),
            path: "src/lib.rs".to_owned(),
            symbol: sym.to_owned(),
            line: 1,
        };

        // Cross-domain pair (`is_valid_derivation_name` vs `identifier`): suppressed by default,
        // allowed when `include_cross_domain == true`.
        let canon_ident = vec![
            site("identifier"),
            site("identifier_ref"),
            site("identifier"),
        ];
        let drift_drv = vec![
            site("is_valid_derivation_name"),
            site("is_valid_derivation_name"),
        ];
        assert!(!has_domain_name_affinity(&canon_ident, &drift_drv, &[]));
        assert!(!is_high_confidence_drift_with_affinity(
            &DriftConfidenceInput {
                relation: DriftRelation::StrictlyWeaker,
                canonical_ir: ir_strict,
                drift_ir: ir_weak,
                shared_names: &[],
                canonical_sites: &canon_ident,
                drift_sites: &drift_drv,
                counterexample: Some("b = 63 ('?')"),
                include_cross_domain: false,
            }
        ));
        assert!(is_high_confidence_drift_with_affinity(
            &DriftConfidenceInput {
                relation: DriftRelation::StrictlyWeaker,
                canonical_ir: ir_strict,
                drift_ir: ir_weak,
                shared_names: &[],
                canonical_sites: &canon_ident,
                drift_sites: &drift_drv,
                counterexample: Some("b = 63 ('?')"),
                include_cross_domain: true,
            }
        ));

        // Same domain stem (`valid_blake3_digest` vs `is_blake3_hex`): high confidence even without
        // identical symbol names.
        let canon_b3 = vec![site("is_blake3_hex"), site("valid_digest")];
        let drift_b3 = vec![site("valid_blake3_digest")];
        assert!(has_domain_name_affinity(&canon_b3, &drift_b3, &[]));
        assert!(is_high_confidence_drift_with_affinity(
            &DriftConfidenceInput {
                relation: DriftRelation::StrictlyWeaker,
                canonical_ir: ir_strict,
                drift_ir: ir_weak,
                shared_names: &[],
                canonical_sites: &canon_b3,
                drift_sites: &drift_b3,
                counterexample: Some("b = 67 ('C')"),
                include_cross_domain: false,
            }
        ));
    }

    #[test]
    fn synthesize_full_input_witness_avoids_excluded_literals_and_forbidden_affixes() {
        let safe_path_ir = r#"(and (not (is_empty $P0)) (and (ne $P0 str(".")) (and (ne $P0 str("..")) (iter_all (bytes $P0) $B0 (or (is_ascii_alphanumeric $B0) (eq $B0 byte(46)))))))"#;
        let strict_id_ir =
            r#"(and (not (is_empty $P0)) (iter_all (bytes $P0) $B0 (is_ascii_alphanumeric $B0)))"#;
        assert_eq!(
            synthesize_full_input_witness(strict_id_ir, safe_path_ir, Some("b = 46 ('.')")),
            Some("a.".to_owned()),
            "must avoid excluded exact literal \".\" and \"..\""
        );

        let no_leading_slash = r#"(and (not (starts_with $P0 str("/"))) (iter_all (bytes $P0) $B0 (or (is_ascii_alphanumeric $B0) (eq $B0 byte(47)))))"#;
        assert_eq!(
            synthesize_full_input_witness(strict_id_ir, no_leading_slash, Some("b = 47 ('/')")),
            Some("a/".to_owned()),
            "must avoid forbidden leading prefix \"/\""
        );

        let no_edge_slash = r#"(and (not (starts_with $P0 str("/"))) (and (not (ends_with $P0 str("/"))) (iter_all (bytes $P0) $B0 (or (is_ascii_alphanumeric $B0) (eq $B0 byte(47))))))"#;
        assert_eq!(
            synthesize_full_input_witness(strict_id_ir, no_edge_slash, Some("b = 47 ('/')")),
            Some("a/a".to_owned()),
            "must avoid both forbidden prefix and forbidden suffix \"/\""
        );

        let hex_canon =
            r#"(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_lower_hex $B0)))"#;
        let hex_weak =
            r#"(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_hexdigit $B0)))"#;
        assert_eq!(
            synthesize_full_input_witness(hex_canon, hex_weak, Some("b = 67 ('C')")),
            Some("C".repeat(64)),
            "unblocked 64-hex witness must remain unchanged"
        );
    }

    #[test]
    fn plan_semantic_drift_repairs_handles_lowercase_hex_and_non_empty_guards() {
        let canon_hex_src = r#"pub fn is_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}"#;
        let weak_hex_method_src = r#"pub fn is_blake3_hex(value: &str) -> bool {
    value.len() == 64 && value.chars().all(|ch| ch.is_ascii_hexdigit())
}"#;
        let weak_hex_path_src = r#"pub fn is_blake3_hex(value: &str) -> bool {
    value.len() == 64 && value.as_bytes().iter().all(u8::is_ascii_hexdigit)
}"#;
        let canon_id_src = r#"pub fn is_stable_id(value: &str) -> bool {
    !value.is_empty() && value.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
}"#;
        let weak_id_src = r#"pub fn is_stable_id(value: &str) -> bool {
    value.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
}"#;
        let sources = vec![
            (
                "r".to_owned(),
                "src/canon.rs".to_owned(),
                canon_hex_src.to_owned(),
            ),
            (
                "r".to_owned(),
                "src/weak_m.rs".to_owned(),
                weak_hex_method_src.to_owned(),
            ),
            (
                "r".to_owned(),
                "src/weak_p.rs".to_owned(),
                weak_hex_path_src.to_owned(),
            ),
            (
                "r".to_owned(),
                "src/id_canon.rs".to_owned(),
                canon_id_src.to_owned(),
            ),
            (
                "r".to_owned(),
                "src/id_weak.rs".to_owned(),
                weak_id_src.to_owned(),
            ),
        ];

        let findings = vec![
            SemanticDriftFinding {
                canonical_algo_hash: "a".repeat(64),
                drift_algo_hash: "b".repeat(64),
                relation: DriftRelation::StrictlyWeaker,
                signature_key: "(&str) -> Bool".to_owned(),
                shared_names: vec!["is_blake3_hex".to_owned()],
                token_similarity: 0.9,
                canonical_ir: "(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_lower_hex $B0)))".to_owned(),
                drift_ir: "(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_hexdigit $B0)))".to_owned(),
                canonical_sites: vec![DriftSite {
                    repo: "r".to_owned(),
                    path: "src/canon.rs".to_owned(),
                    symbol: "is_blake3_hex".to_owned(),
                    line: 1,
                }],
                drift_sites: vec![
                    DriftSite {
                        repo: "r".to_owned(),
                        path: "src/weak_m.rs".to_owned(),
                        symbol: "is_blake3_hex".to_owned(),
                        line: 1,
                    },
                    DriftSite {
                        repo: "r".to_owned(),
                        path: "src/weak_p.rs".to_owned(),
                        symbol: "is_blake3_hex".to_owned(),
                        line: 1,
                    },
                ],
                counterexample: Some("b = 65 ('A')".to_owned()),
                full_input_witness: Some("A".repeat(64)),
                high_confidence: true,
            },
            SemanticDriftFinding {
                canonical_algo_hash: "c".repeat(64),
                drift_algo_hash: "d".repeat(64),
                relation: DriftRelation::StrictlyWeaker,
                signature_key: "(&str) -> Bool".to_owned(),
                shared_names: vec!["is_stable_id".to_owned()],
                token_similarity: 0.9,
                canonical_ir: "(and (not (is_empty $P0)) (iter_all (bytes $P0) $B0 (or (is_ascii_alphanumeric $B0) (eq $B0 byte(45)))))".to_owned(),
                drift_ir: "(iter_all (bytes $P0) $B0 (or (is_ascii_alphanumeric $B0) (eq $B0 byte(45))))".to_owned(),
                canonical_sites: vec![DriftSite {
                    repo: "r".to_owned(),
                    path: "src/id_canon.rs".to_owned(),
                    symbol: "is_stable_id".to_owned(),
                    line: 1,
                }],
                drift_sites: vec![DriftSite {
                    repo: "r".to_owned(),
                    path: "src/id_weak.rs".to_owned(),
                    symbol: "is_stable_id".to_owned(),
                    line: 1,
                }],
                counterexample: None,
                full_input_witness: Some(String::new()),
                high_confidence: true,
            },
        ];

        let plans = plan_semantic_drift_repairs(&findings, &sources);
        assert_eq!(plans.len(), 3, "expected 3 repair plans, got: {plans:#?}");
        let m_plan = plans.iter().find(|p| p.path == "src/weak_m.rs").unwrap();
        assert_eq!(m_plan.repair_kind, "lowercase-hex");
        assert!(
            m_plan
                .repaired_source
                .contains("|ch| ch.is_ascii_hexdigit() && !ch.is_ascii_uppercase()"),
            "lowercase-hex repair must not introduce unused outer parens: {}",
            m_plan.repaired_source
        );
        assert!(synthesize_rust_drift_repair_lean_probe(m_plan, canon_hex_src, 3).is_some());

        let p_plan = plans.iter().find(|p| p.path == "src/weak_p.rs").unwrap();
        assert_eq!(p_plan.repair_kind, "lowercase-hex");
        assert!(
            p_plan
                .repaired_source
                .contains("!byte.is_ascii_uppercase()")
        );
        assert!(synthesize_rust_drift_repair_lean_probe(p_plan, canon_hex_src, 3).is_some());

        let id_plan = plans.iter().find(|p| p.path == "src/id_weak.rs").unwrap();
        assert_eq!(id_plan.repair_kind, "non-empty-guard");
        assert!(
            id_plan
                .repaired_source
                .contains("!value.is_empty() && value.bytes().all("),
            "non-empty-guard repair must not wrap method call in unused parens: {}",
            id_plan.repaired_source
        );
        assert!(synthesize_rust_drift_repair_lean_probe(id_plan, canon_id_src, 3).is_some());
    }

    #[test]
    fn wave36_non_empty_guard_synthesizes_empty_witness_and_enables_high_confidence() {
        let ir_non_empty = "(and (ge (len $P0) int(1)) (iter_all (bytes $P0) $B0 (or (byte_set_contains $B0 [45]) (is_ascii_alphanumeric $B0))))";
        let ir_allow_empty = "(iter_all (bytes $P0) $B0 (or (byte_set_contains $B0 [45]) (is_ascii_alphanumeric $B0)))";
        let witness = synthesize_full_input_witness(ir_non_empty, ir_allow_empty, None);
        assert_eq!(witness.as_deref(), Some(""));

        // Exact length predicate is already non-empty; do not synthesize `""`.
        let ir_fixed_len =
            "(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_lower_hex $B0)))";
        assert_eq!(
            synthesize_full_input_witness(ir_non_empty, ir_fixed_len, None),
            None
        );

        let site = |sym: &str| DriftSite {
            repo: "r".to_owned(),
            path: "src/lib.rs".to_owned(),
            symbol: sym.to_owned(),
            line: 1,
        };
        let canon = vec![site("is_stable_id_1"), site("is_stable_id_2")];
        let drift_same_domain = vec![site("is_stable_id_weak")];
        let drift_other_domain = vec![site("is_driver_mode")];
        assert!(is_high_confidence_drift_with_affinity(
            &DriftConfidenceInput {
                relation: DriftRelation::StrictlyWeaker,
                canonical_ir: ir_non_empty,
                drift_ir: ir_allow_empty,
                shared_names: &[],
                canonical_sites: &canon,
                drift_sites: &drift_same_domain,
                counterexample: witness.as_deref(),
                include_cross_domain: false,
            }
        ));
        assert!(!is_high_confidence_drift_with_affinity(
            &DriftConfidenceInput {
                relation: DriftRelation::StrictlyWeaker,
                canonical_ir: ir_non_empty,
                drift_ir: ir_allow_empty,
                shared_names: &[],
                canonical_sites: &canon,
                drift_sites: &drift_other_domain,
                counterexample: witness.as_deref(),
                include_cross_domain: false,
            }
        ));
    }
}
