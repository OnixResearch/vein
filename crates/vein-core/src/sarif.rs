//! SARIF 2.1.0 rendering of an [`AnalysisReport`] for IDE and CI consumption.
//!
//! Every [`CloneMatch`] becomes one result anchored on its left unit with the right unit
//! as a related location; every [`StructuralTypeCluster`] becomes one `VEIN005` result
//! anchored on its first member. Artifact URIs are `<repo>/<path>`, percent-encoded.
//! Line regions are clamped to `>= 1` (`endLine >= startLine`) so schema validation never
//! fails on 0-based or degenerate spans.

use serde_json::{Value, json};

use crate::algo_equiv::AlgoEquivalenceMatch;
use crate::cluster::{StructuralTypeCluster, TypeMemberRef};
use crate::index::{AnalysisReport, CloneMatch, CodeUnitRef, ExactMatchKind};
use crate::nickel_rust_equiv::RustNickelDriftFinding;
use crate::normalize::{TypeDeclKind, UnitKind};
use crate::semantic_drift::{DriftRelation, DriftSite, SemanticDriftFinding};

const SARIF_SCHEMA: &str = "https://json.schemastore.org/sarif-2.1.0.json";
const SARIF_VERSION: &str = "2.1.0";

/// One SARIF reporting descriptor.
struct Rule {
    id: &'static str,
    name: &'static str,
    level: &'static str,
    short: &'static str,
    full: &'static str,
}

const RULES: [Rule; 5] = [
    Rule {
        id: "VEIN001",
        name: "exact-clone",
        level: "warning",
        short: "Exact normalized-AST clone",
        full: "Two code units are identical after alpha-normalization of local names; \
               extract one canonical definition.",
    },
    Rule {
        id: "VEIN002",
        name: "literal-parameterized-clone",
        level: "warning",
        short: "Literal-parameterized clone",
        full: "Two code units are identical except for literal values; extract one \
               definition that takes the differing literals as parameters.",
    },
    Rule {
        id: "VEIN003",
        name: "near-clone",
        level: "note",
        short: "Near clone",
        full: "Two code units share most of their normalized structure; review whether a \
               shared abstraction is earned.",
    },
    Rule {
        id: "VEIN004",
        name: "sub-function-block-clone",
        level: "note",
        short: "Sub-function block clone",
        full: "A block inside a function duplicates a block elsewhere; consider extracting \
               it into a helper function.",
    },
    Rule {
        id: "VEIN005",
        name: "structural-type-clone",
        level: "warning",
        short: "Structural type clone",
        full: "Several type declarations have the same structure under different names; \
               share one definition.",
    },
];

const RULE_EXACT: usize = 0;
const RULE_LITERAL: usize = 1;
const RULE_NEAR: usize = 2;
const RULE_BLOCK: usize = 3;
const RULE_TYPE: usize = 4;

const DRIFT_RULES: [Rule; 3] = [
    Rule {
        id: "vein/semantic-drift-weaker",
        name: "semantic-drift-weaker",
        level: "error",
        short: "Strictly weaker semantic drift",
        full: "Function accepts strictly more inputs than the canonical implementation; \
               delegate to the canonical definition to prevent validation weakening.",
    },
    Rule {
        id: "vein/semantic-drift-stronger",
        name: "semantic-drift-stronger",
        level: "note",
        short: "Strictly stronger semantic drift",
        full: "Function enforces a stricter predicate than the canonical implementation; \
               verify whether the refinement is intentional or should be unified.",
    },
    Rule {
        id: "vein/semantic-drift-incomparable",
        name: "semantic-drift-incomparable",
        level: "warning",
        short: "Incomparable semantic drift",
        full: "Function diverges from the canonical implementation in both directions; \
               reconcile the contracts or delegate to a shared definition.",
    },
];

const DRIFT_RULE_WEAKER: usize = 0;
const DRIFT_RULE_STRONGER: usize = 1;
const DRIFT_RULE_INCOMPARABLE: usize = 2;

const ALGO_EQUIV_RULES: [Rule; 1] = [Rule {
    id: "vein/algo-equiv",
    name: "algo-equiv",
    level: "warning",
    short: "Algorithmically equivalent pure function",
    full: "Two pure Rust functions normalize to the same canonical IR under bounded \
           e-graph equality saturation; consolidate behind a single shared implementation.",
}];

const RUST_NICKEL_DRIFT_RULES: [Rule; 3] = [
    Rule {
        id: "VEIN-RN001",
        name: "nickel-strictly-weaker",
        level: "error",
        short: "Nickel contract strictly weaker than Rust validator",
        full: "Nickel contract accepts strictly more inputs than the paired Rust validator; \
               tighten the Nickel contract to match the Rust invariant.",
    },
    Rule {
        id: "VEIN-RN002",
        name: "nickel-strictly-stronger",
        level: "warning",
        short: "Nickel contract strictly stronger than Rust validator",
        full: "Nickel contract enforces a stricter predicate than the paired Rust validator; \
               verify whether the Rust validator should be tightened or the contract aligned.",
    },
    Rule {
        id: "VEIN-RN003",
        name: "rust-nickel-incomparable",
        level: "warning",
        short: "Rust validator and Nickel contract are incomparable",
        full: "Nickel contract and paired Rust validator diverge in both directions; \
               reconcile the specifications so both enforce the same invariant.",
    },
];

const RN_RULE_WEAKER: usize = 0;
const RN_RULE_STRONGER: usize = 1;
const RN_RULE_INCOMPARABLE: usize = 2;

fn match_rule(m: &CloneMatch) -> usize {
    if m.kind == UnitKind::Block {
        return RULE_BLOCK;
    }
    match m.exact_ast_match {
        ExactMatchKind::ExactNormalizedAst => RULE_EXACT,
        ExactMatchKind::LiteralParameterized => RULE_LITERAL,
        ExactMatchKind::NearClone => RULE_NEAR,
    }
}

/// Percent-encode everything except RFC 3986 unreserved characters and `/`.
fn encode_uri_path(path: &str) -> String {
    let mut out = String::with_capacity(path.len());
    for byte in path.bytes() {
        if byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'.' | b'_' | b'~' | b'/') {
            out.push(char::from(byte));
        } else {
            out.push_str(&format!("%{byte:02X}"));
        }
    }
    out
}

fn artifact_uri(repo: &str, path: &str) -> String {
    if repo.is_empty() {
        encode_uri_path(path)
    } else {
        encode_uri_path(&format!("{repo}/{path}"))
    }
}

fn physical_location(repo: &str, path: &str, start_line: usize, end_line: usize) -> Value {
    let start = start_line.max(1);
    let end = end_line.max(start);
    json!({
        "artifactLocation": { "uri": artifact_uri(repo, path) },
        "region": { "startLine": start, "endLine": end },
    })
}

fn unit_location(u: &CodeUnitRef) -> Value {
    physical_location(&u.repo, &u.path, u.start_line, u.end_line)
}

fn type_location(t: &TypeMemberRef) -> Value {
    physical_location(&t.repo, &t.path, t.line, t.line)
}

fn unit_site(u: &CodeUnitRef) -> String {
    format!(
        "`{}` ({}/{}:{}-{})",
        u.symbol,
        u.repo,
        u.path,
        u.start_line.max(1),
        u.end_line.max(u.start_line.max(1))
    )
}

/// `<first 16 hex of BLAKE3(parts joined by 0x1f)>:1`.
fn fingerprint(parts: &[&str]) -> String {
    let mut hasher = blake3::Hasher::new();
    for part in parts {
        hasher.update(part.as_bytes());
        hasher.update(&[0x1f]);
    }
    let hex = hasher.finalize().to_hex();
    format!("{}:1", &hex.as_str()[..16])
}

fn result_value(
    rule: usize,
    message: String,
    location: Value,
    related: Vec<Value>,
    fingerprint: String,
    properties: Value,
) -> Value {
    json!({
        "ruleId": RULES[rule].id,
        "ruleIndex": rule,
        "level": RULES[rule].level,
        "message": { "text": message },
        "locations": [{ "physicalLocation": location }],
        "relatedLocations": related,
        "partialFingerprints": { "primaryLocationLineHash": fingerprint },
        "properties": properties,
    })
}

fn match_result(m: &CloneMatch) -> Value {
    let rule = match_rule(m);
    let message = format!(
        "{} of {}: {} duplicates {} (jaccard {:.3}, containment {:.3}).",
        RULES[rule].short,
        m.left.symbol,
        unit_site(&m.left),
        unit_site(&m.right),
        m.jaccard,
        m.containment
    );
    let related = vec![json!({
        "id": 1,
        "physicalLocation": unit_location(&m.right),
        "message": { "text": format!("Counterpart {}", unit_site(&m.right)) },
    })];
    let fp = fingerprint(&[
        RULES[rule].id,
        &m.left.repo,
        &m.left.path,
        &m.left.symbol,
        &m.left.blake3,
        &m.right.repo,
        &m.right.path,
        &m.right.symbol,
        &m.right.blake3,
    ]);
    let properties = json!({
        "jaccard": format!("{:.3}", m.jaccard),
        "containment": format!("{:.3}", m.containment),
        "sharedShingles": m.shared_shingles,
    });
    result_value(
        rule,
        message,
        unit_location(&m.left),
        related,
        fp,
        properties,
    )
}

fn type_kind_str(kind: TypeDeclKind) -> &'static str {
    crate::vein_shared::type_kind_label(kind)
}

fn type_cluster_result(c: &StructuralTypeCluster) -> Option<Value> {
    let (first, rest) = c.members.split_first()?;
    let others: Vec<String> = rest
        .iter()
        .map(|t| format!("`{}` ({}/{}:{})", t.name, t.repo, t.path, t.line.max(1)))
        .collect();
    let message = format!(
        "{} `{}` has the same structure as {} other declaration(s) across {} repo(s): {}. Signature: {}",
        type_kind_str(c.kind),
        first.name,
        rest.len(),
        c.repo_count,
        others.join(", "),
        c.canonical_signature
    );
    let related: Vec<Value> = rest
        .iter()
        .enumerate()
        .map(|(i, t)| {
            json!({
                "id": i + 1,
                "physicalLocation": type_location(t),
                "message": { "text": format!("Structurally identical {} `{}`", type_kind_str(c.kind), t.name) },
            })
        })
        .collect();
    let fp = fingerprint(&[
        RULES[RULE_TYPE].id,
        &c.shape_blake3,
        &first.repo,
        &first.path,
        &first.name,
    ]);
    let properties = json!({
        "shapeBlake3": c.shape_blake3,
        "memberCount": c.member_count,
        "repoCount": c.repo_count,
    });
    Some(result_value(
        RULE_TYPE,
        message,
        type_location(first),
        related,
        fp,
        properties,
    ))
}

fn build_sarif_envelope(rule_defs: &[Rule], results: Vec<Value>) -> Value {
    let rules: Vec<Value> = rule_defs
        .iter()
        .map(|r| {
            json!({
                "id": r.id,
                "name": r.name,
                "shortDescription": { "text": r.short },
                "fullDescription": { "text": r.full },
                "defaultConfiguration": { "level": r.level },
            })
        })
        .collect();
    json!({
        "$schema": SARIF_SCHEMA,
        "version": SARIF_VERSION,
        "runs": [{
            "tool": {
                "driver": {
                    "name": "vein",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/OnixResearch/vein",
                    "rules": rules,
                }
            },
            "results": results,
        }],
    })
}

/// Build the SARIF 2.1.0 log for `report` as a JSON value.
pub fn build_sarif_value(report: &AnalysisReport) -> Value {
    let results: Vec<Value> = report
        .matches
        .iter()
        .map(match_result)
        .chain(
            report
                .structural_type_clusters
                .iter()
                .filter_map(type_cluster_result),
        )
        .collect();
    build_sarif_envelope(&RULES, results)
}

/// Render the SARIF 2.1.0 log for `report` as pretty-printed JSON.
pub fn render_sarif(report: &AnalysisReport) -> Result<String, String> {
    serde_json::to_string_pretty(&build_sarif_value(report))
        .map_err(|e| format!("failed to serialize SARIF log: {e}"))
}

fn drift_rule_index(relation: DriftRelation) -> Option<usize> {
    match relation {
        DriftRelation::StrictlyWeaker => Some(DRIFT_RULE_WEAKER),
        DriftRelation::StrictlyStronger => Some(DRIFT_RULE_STRONGER),
        DriftRelation::Incomparable => Some(DRIFT_RULE_INCOMPARABLE),
        DriftRelation::ProvenEquivalent => None,
    }
}

fn drift_relation_label(relation: DriftRelation) -> &'static str {
    match relation {
        DriftRelation::StrictlyWeaker => "strictly-weaker",
        DriftRelation::StrictlyStronger => "strictly-stronger",
        DriftRelation::Incomparable => "incomparable",
        DriftRelation::ProvenEquivalent => "proven-equivalent",
    }
}

fn drift_severity_level(finding: &SemanticDriftFinding) -> &'static str {
    match (finding.high_confidence, finding.relation) {
        (true, DriftRelation::StrictlyWeaker) => "error",
        (false, DriftRelation::StrictlyWeaker) | (true, DriftRelation::Incomparable) => "warning",
        (false, DriftRelation::Incomparable)
        | (_, DriftRelation::StrictlyStronger | DriftRelation::ProvenEquivalent) => "note",
    }
}

/// Render verified semantic-drift findings (`vein --find-semantic-drift`) as a SARIF 2.1.0
/// JSON value with inline counterexample witnesses and canonical counterpart locations.
pub fn render_semantic_drift_sarif(findings: &[SemanticDriftFinding]) -> Value {
    let mut results = Vec::new();
    for finding in findings {
        let Some(rule_index) = drift_rule_index(finding.relation) else {
            continue;
        };
        let rule = &DRIFT_RULES[rule_index];
        let relation_label = drift_relation_label(finding.relation);
        let level = drift_severity_level(finding);

        let mut canonical_sites: Vec<&DriftSite> = finding.canonical_sites.iter().collect();
        canonical_sites.sort();
        let mut drift_sites: Vec<&DriftSite> = finding.drift_sites.iter().collect();
        drift_sites.sort();

        let related: Vec<Value> = canonical_sites
            .iter()
            .take(3)
            .enumerate()
            .map(|(idx, canon)| {
                let canon_line = canon.line.max(1);
                json!({
                    "id": idx + 1,
                    "physicalLocation": physical_location(&canon.repo, &canon.path, canon_line, canon_line),
                    "message": {
                        "text": format!(
                            "Canonical counterpart {}/{}:{} {}",
                            canon.repo, canon.path, canon_line, canon.symbol
                        )
                    },
                })
            })
            .collect();

        for site in drift_sites {
            let line = site.line.max(1);
            let mut message = format!(
                "Semantic drift ({relation_label}) in `{}` ({}/{}:{}) against {} canonical site(s)",
                site.symbol,
                site.repo,
                site.path,
                line,
                canonical_sites.len(),
            );
            if let Some(cex) = &finding.counterexample {
                message.push_str(&format!("; counterexample: {cex}"));
            }
            if let Some(witness) = &finding.full_input_witness {
                message.push_str(&format!("; witness input: {witness:?}"));
            }
            if let Some(canon) = canonical_sites.first() {
                message.push_str(&format!(
                    "; delegate to canonical `{}` ({}/{}:{})",
                    canon.symbol,
                    canon.repo,
                    canon.path,
                    canon.line.max(1),
                ));
            } else {
                message.push_str("; align with canonical implementation");
            }
            message.push('.');

            let line_str = line.to_string();
            let fp = fingerprint(&[
                rule.id,
                &finding.canonical_algo_hash,
                &finding.drift_algo_hash,
                &site.repo,
                &site.path,
                &site.symbol,
                &line_str,
            ]);
            let properties = json!({
                "high_confidence": finding.high_confidence,
                "relation": relation_label,
                "counterexample": finding.counterexample,
                "full_input_witness": finding.full_input_witness,
                "shared_names": finding.shared_names,
            });
            results.push(json!({
                "ruleId": rule.id,
                "ruleIndex": rule_index,
                "level": level,
                "message": { "text": message },
                "locations": [{ "physicalLocation": physical_location(&site.repo, &site.path, line, line) }],
                "relatedLocations": related,
                "partialFingerprints": { "primaryLocationLineHash": fp },
                "properties": properties,
            }));
        }
    }
    build_sarif_envelope(&DRIFT_RULES, results)
}

/// Render algorithmic-equivalence matches (`vein --find-algo-equiv`) as a SARIF 2.1.0
/// JSON value anchored at each match's right site with its left counterpart in
/// `relatedLocations`.
pub fn render_algo_equiv_sarif(matches: &[AlgoEquivalenceMatch]) -> Value {
    let rule = &ALGO_EQUIV_RULES[0];
    let results: Vec<Value> = matches
        .iter()
        .map(|m| {
            let left_line = m.left_line.max(1);
            let right_line = m.right_line.max(1);
            let has_lean_proof = m.lean_proof.is_some();
            let match_kind = if m.syntactic_match {
                "syntactic"
            } else {
                "non-syntactic"
            };
            let proof_note = if has_lean_proof {
                "Lean 4 equivalence proof synthesized"
            } else {
                "no Lean 4 equivalence proof synthesized"
            };
            let message = format!(
                "Function `{}` ({}/{}:{}) is algorithmically equivalent ({match_kind}; {proof_note}) \
                 to `{}` ({}/{}:{}); consolidate behind a single shared implementation.",
                m.right_symbol,
                m.right_repo,
                m.right_path,
                right_line,
                m.left_symbol,
                m.left_repo,
                m.left_path,
                left_line,
            );
            let related = vec![json!({
                "id": 1,
                "physicalLocation": physical_location(&m.left_repo, &m.left_path, left_line, left_line),
                "message": {
                    "text": format!(
                        "Algorithmically equivalent counterpart {}/{}:{} {}",
                        m.left_repo, m.left_path, left_line, m.left_symbol
                    )
                },
            })];
            let right_line_str = right_line.to_string();
            let left_line_str = left_line.to_string();
            let fp = fingerprint(&[
                rule.id,
                &m.right_repo,
                &m.right_path,
                &m.right_symbol,
                &right_line_str,
                &m.left_repo,
                &m.left_path,
                &m.left_symbol,
                &left_line_str,
            ]);
            let properties = json!({
                "syntactic_match": m.syntactic_match,
                "lean_proof_synthesized": has_lean_proof,
                "canonical_ir": m.canonical_ir,
            });
            json!({
                "ruleId": rule.id,
                "ruleIndex": 0,
                "level": rule.level,
                "message": { "text": message },
                "locations": [{ "physicalLocation": physical_location(&m.right_repo, &m.right_path, right_line, right_line) }],
                "relatedLocations": related,
                "partialFingerprints": { "primaryLocationLineHash": fp },
                "properties": properties,
            })
        })
        .collect();
    build_sarif_envelope(&ALGO_EQUIV_RULES, results)
}

fn rust_nickel_rule_index(relation: DriftRelation) -> Option<usize> {
    match relation {
        DriftRelation::StrictlyWeaker => Some(RN_RULE_WEAKER),
        DriftRelation::StrictlyStronger => Some(RN_RULE_STRONGER),
        DriftRelation::Incomparable => Some(RN_RULE_INCOMPARABLE),
        DriftRelation::ProvenEquivalent => None,
    }
}

fn rust_nickel_severity_level(finding: &RustNickelDriftFinding) -> &'static str {
    match (finding.high_confidence, finding.relation) {
        (true, DriftRelation::StrictlyWeaker) => "error",
        (false, DriftRelation::StrictlyWeaker)
        | (_, DriftRelation::StrictlyStronger)
        | (true, DriftRelation::Incomparable) => "warning",
        (false, DriftRelation::Incomparable) | (_, DriftRelation::ProvenEquivalent) => "note",
    }
}

/// Render verified Rust <-> Nickel drift findings as a SARIF 2.1.0 JSON value anchored at
/// each Nickel contract site with the paired Rust validator in `relatedLocations`.
///
/// Findings with [`DriftRelation::ProvenEquivalent`] are omitted from `results`.
pub fn render_rust_nickel_drift_sarif(findings: &[RustNickelDriftFinding]) -> Value {
    let mut drifted: Vec<&RustNickelDriftFinding> = findings
        .iter()
        .filter(|f| f.relation != DriftRelation::ProvenEquivalent)
        .collect();
    drifted.sort_by(|a, b| {
        (
            &a.nickel_site,
            &a.rust_site,
            drift_relation_label(a.relation),
            a.signature_key.as_str(),
            a.nickel_ir.as_str(),
            a.rust_ir.as_str(),
        )
            .cmp(&(
                &b.nickel_site,
                &b.rust_site,
                drift_relation_label(b.relation),
                b.signature_key.as_str(),
                b.nickel_ir.as_str(),
                b.rust_ir.as_str(),
            ))
    });

    let mut results = Vec::with_capacity(drifted.len());
    for finding in drifted {
        let Some(rule_index) = rust_nickel_rule_index(finding.relation) else {
            continue;
        };
        let rule = &RUST_NICKEL_DRIFT_RULES[rule_index];
        let relation_label = drift_relation_label(finding.relation);
        let level = rust_nickel_severity_level(finding);
        let nickel_line = finding.nickel_site.line.max(1);
        let rust_line = finding.rust_site.line.max(1);

        let mut message = format!(
            "Rust <-> Nickel drift ({relation_label}) in Nickel contract `{}` ({}/{}:{}) \
             vs Rust validator `{}` ({}/{}:{})",
            finding.nickel_site.symbol,
            finding.nickel_site.repo,
            finding.nickel_site.path,
            nickel_line,
            finding.rust_site.symbol,
            finding.rust_site.repo,
            finding.rust_site.path,
            rust_line,
        );
        if let Some(cex) = &finding.counterexample {
            message.push_str(&format!("; counterexample: {cex}"));
        }
        if let Some(witness) = &finding.full_input_witness {
            message.push_str(&format!("; witness input: {witness:?}"));
        }
        message.push('.');

        let related = vec![json!({
            "id": 1,
            "physicalLocation": physical_location(
                &finding.rust_site.repo,
                &finding.rust_site.path,
                rust_line,
                rust_line,
            ),
            "message": {
                "text": format!(
                    "Paired Rust validator {}/{}:{} {}",
                    finding.rust_site.repo,
                    finding.rust_site.path,
                    rust_line,
                    finding.rust_site.symbol,
                )
            },
        })];

        let nickel_line_str = nickel_line.to_string();
        let rust_line_str = rust_line.to_string();
        let fp = fingerprint(&[
            rule.id,
            &finding.nickel_site.repo,
            &finding.nickel_site.path,
            &finding.nickel_site.symbol,
            &nickel_line_str,
            &finding.rust_site.repo,
            &finding.rust_site.path,
            &finding.rust_site.symbol,
            &rust_line_str,
            &finding.nickel_ir,
            &finding.rust_ir,
        ]);
        let properties = json!({
            "high_confidence": finding.high_confidence,
            "relation": relation_label,
            "signature_key": finding.signature_key,
            "counterexample": finding.counterexample,
            "full_input_witness": finding.full_input_witness,
            "shared_stems": finding.shared_stems,
            "rust_ir": finding.rust_ir,
            "nickel_ir": finding.nickel_ir,
        });
        results.push(json!({
            "ruleId": rule.id,
            "ruleIndex": rule_index,
            "level": level,
            "message": { "text": message },
            "locations": [{
                "physicalLocation": physical_location(
                    &finding.nickel_site.repo,
                    &finding.nickel_site.path,
                    nickel_line,
                    nickel_line,
                )
            }],
            "relatedLocations": related,
            "partialFingerprints": { "primaryLocationLineHash": fp },
            "properties": properties,
        }));
    }

    build_sarif_envelope(&RUST_NICKEL_DRIFT_RULES, results)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::index::AnalysisConfig;

    fn unit(
        repo: &str,
        path: &str,
        kind: UnitKind,
        symbol: &str,
        start: usize,
        end: usize,
    ) -> CodeUnitRef {
        CodeUnitRef {
            repo: repo.to_owned(),
            path: path.to_owned(),
            kind,
            symbol: symbol.to_owned(),
            start_line: start,
            end_line: end,
            line_count: end.saturating_sub(start) + 1,
            token_count: 60,
            blake3: format!("{symbol:0>64}"),
            strict_blake3: String::new(),
            literal_blake3: String::new(),
            is_test: false,
            role: Default::default(),
            visibility: Default::default(),
            package_name: None,
        }
    }

    fn clone_match(
        kind: UnitKind,
        exact: ExactMatchKind,
        left: CodeUnitRef,
        right: CodeUnitRef,
    ) -> CloneMatch {
        CloneMatch {
            kind,
            jaccard: 0.9,
            containment: 0.95,
            shared_shingles: 30,
            exact_ast_match: exact,
            left,
            right,
        }
    }

    fn member(repo: &str, path: &str, name: &str, line: usize) -> TypeMemberRef {
        TypeMemberRef {
            repo: repo.to_owned(),
            path: path.to_owned(),
            name: name.to_owned(),
            line,
            serde_attrs: Vec::new(),
            role: Default::default(),
        }
    }

    fn fixture() -> AnalysisReport {
        let f = UnitKind::Function;
        AnalysisReport {
            schema_version: 2,
            files_indexed: 4,
            files_skipped_parse_error: 0,
            units_indexed: 8,
            matches: vec![
                clone_match(
                    f,
                    ExactMatchKind::ExactNormalizedAst,
                    unit("a", "src/x.rs", f, "parse", 3, 20),
                    unit("b", "src/y.rs", f, "parse", 10, 27),
                ),
                clone_match(
                    f,
                    ExactMatchKind::LiteralParameterized,
                    unit("a", "src/x.rs", f, "load", 30, 40),
                    unit("b", "src/y.rs", f, "load2", 50, 60),
                ),
                clone_match(
                    f,
                    ExactMatchKind::NearClone,
                    unit("a", "src/x.rs", f, "save", 0, 0),
                    unit("b", "src/my file.rs", f, "save", 0, 0),
                ),
                clone_match(
                    UnitKind::Block,
                    ExactMatchKind::ExactNormalizedAst,
                    unit("a", "src/z.rs", UnitKind::Block, "run#0", 5, 9),
                    unit("c", "src/w.rs", UnitKind::Block, "go#1", 7, 3),
                ),
            ],
            repeated_types: Vec::new(),
            clusters: Vec::new(),
            structural_type_clusters: vec![StructuralTypeCluster {
                shape_blake3: "ab".repeat(32),
                kind: TypeDeclKind::Struct,
                canonical_signature: "struct { id: String, retries: u32 }".to_owned(),
                member_count: 3,
                repo_count: 3,
                members: vec![
                    member("a", "src/t.rs", "JobA", 0),
                    member("b", "src/t.rs", "JobB", 4),
                    member("c", "src/t.rs", "JobC", 9),
                ],
                language: None,
            }],
        }
    }

    fn regions(location: &Value) -> (u64, u64) {
        let region = &location["physicalLocation"]["region"];
        (
            region["startLine"].as_u64().unwrap(),
            region["endLine"].as_u64().unwrap(),
        )
    }

    #[test]
    fn sarif_log_has_schema_driver_and_all_rules() {
        let v = build_sarif_value(&fixture());
        assert_eq!(v["$schema"], SARIF_SCHEMA);
        assert_eq!(v["version"], "2.1.0");
        let driver = &v["runs"][0]["tool"]["driver"];
        assert_eq!(driver["name"], "vein");
        assert_eq!(driver["version"], env!("CARGO_PKG_VERSION"));
        let rules: Vec<(&str, &str, &str)> = driver["rules"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| {
                (
                    r["id"].as_str().unwrap(),
                    r["name"].as_str().unwrap(),
                    r["defaultConfiguration"]["level"].as_str().unwrap(),
                )
            })
            .collect();
        assert_eq!(
            rules,
            vec![
                ("VEIN001", "exact-clone", "warning"),
                ("VEIN002", "literal-parameterized-clone", "warning"),
                ("VEIN003", "near-clone", "note"),
                ("VEIN004", "sub-function-block-clone", "note"),
                ("VEIN005", "structural-type-clone", "warning"),
            ]
        );
    }

    #[test]
    fn results_map_kinds_to_rules_with_valid_locations() {
        let v = build_sarif_value(&fixture());
        let results = v["runs"][0]["results"].as_array().unwrap();
        let ids: Vec<&str> = results
            .iter()
            .map(|r| r["ruleId"].as_str().unwrap())
            .collect();
        assert_eq!(ids, ["VEIN001", "VEIN002", "VEIN003", "VEIN004", "VEIN005"]);

        for r in results {
            let rule_index = usize::try_from(r["ruleIndex"].as_u64().unwrap()).unwrap();
            assert_eq!(r["ruleId"], RULES[rule_index].id);
            assert_eq!(r["level"], RULES[rule_index].level);
            assert!(!r["message"]["text"].as_str().unwrap().is_empty());
            let primary = &r["locations"][0];
            let related = r["relatedLocations"].as_array().unwrap();
            assert!(!related.is_empty());
            for loc in std::iter::once(primary).chain(related) {
                let (start, end) = regions(loc);
                assert!(start >= 1 && end >= start, "invalid region {start}-{end}");
            }
            let fp = r["partialFingerprints"]["primaryLocationLineHash"]
                .as_str()
                .unwrap();
            assert_eq!(fp.len(), 18);
        }

        let exact = &results[0];
        assert_eq!(
            exact["locations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "a/src/x.rs"
        );
        assert_eq!(
            exact["relatedLocations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "b/src/y.rs"
        );
        assert_eq!(regions(&exact["relatedLocations"][0]), (10, 27));

        // 0-indexed spans clamp to line 1; inverted spans clamp end to start.
        assert_eq!(regions(&results[2]["locations"][0]), (1, 1));
        assert_eq!(
            results[2]["relatedLocations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "b/src/my%20file.rs"
        );
        assert_eq!(regions(&results[3]["relatedLocations"][0]), (7, 7));

        let types = &results[4];
        assert_eq!(
            types["locations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "a/src/t.rs"
        );
        assert_eq!(regions(&types["locations"][0]), (1, 1));
        assert_eq!(types["relatedLocations"].as_array().unwrap().len(), 2);
        assert_eq!(regions(&types["relatedLocations"][1]), (9, 9));
    }

    #[test]
    fn fingerprints_are_distinct_per_result_and_output_is_deterministic() {
        let report = fixture();
        let a = render_sarif(&report).unwrap();
        let b = render_sarif(&report).unwrap();
        assert_eq!(a, b);
        let v: Value = serde_json::from_str(&a).unwrap();
        let fps: std::collections::BTreeSet<&str> = v["runs"][0]["results"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| {
                r["partialFingerprints"]["primaryLocationLineHash"]
                    .as_str()
                    .unwrap()
            })
            .collect();
        assert_eq!(fps.len(), 5);
    }

    #[test]
    fn single_member_type_cluster_and_empty_report_render() {
        let mut report = fixture();
        report.matches.clear();
        report.structural_type_clusters[0].members.clear();
        let v = build_sarif_value(&report);
        assert_eq!(v["runs"][0]["results"].as_array().unwrap().len(), 0);
        assert_eq!(
            v["runs"][0]["tool"]["driver"]["rules"]
                .as_array()
                .unwrap()
                .len(),
            5
        );
    }

    #[test]
    fn analyzer_report_renders_literal_clone() {
        let src_a = r#"
            pub fn verify_digest(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {
                let mut acc = 0usize;
                for b in input_bytes { acc = acc.wrapping_add(*b as usize); }
                if expected_hex.is_empty() { return Err("empty".to_owned()); }
                Ok(acc)
            }
        "#;
        let src_b = src_a
            .replace("verify_digest", "check_hash")
            .replace("\"empty\"", "\"missing\"");
        let mut analyzer = crate::Analyzer::new(AnalysisConfig {
            min_fn_tokens: 20,
            min_shared_shingles: 5,
            ..Default::default()
        });
        analyzer.ingest_source("repo-a", "src/a.rs", src_a);
        analyzer.ingest_source("repo-b", "src/b.rs", &src_b);
        let v = build_sarif_value(&analyzer.finish());
        let results = v["runs"][0]["results"].as_array().unwrap();
        assert_eq!(results.len(), 1);
        assert_eq!(results[0]["ruleId"], "VEIN002");
        assert_eq!(regions(&results[0]["locations"][0]), (2, 7));
    }

    fn drift_site(repo: &str, path: &str, symbol: &str, line: usize) -> DriftSite {
        DriftSite {
            repo: repo.to_owned(),
            path: path.to_owned(),
            symbol: symbol.to_owned(),
            line,
        }
    }

    #[test]
    fn semantic_drift_sarif_emits_valid_schema_levels_witnesses_and_related_cap() {
        let witness_64 = "C".repeat(64);
        let findings = vec![
            SemanticDriftFinding {
                canonical_algo_hash: "aa".repeat(32),
                drift_algo_hash: "bb".repeat(32),
                relation: DriftRelation::StrictlyWeaker,
                signature_key: "(&str)->bool".to_owned(),
                shared_names: vec!["is_blake3_hex".to_owned()],
                token_similarity: 0.91,
                canonical_ir: "(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_lower_hex $B0)))".to_owned(),
                drift_ir: "(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_hexdigit $B0)))".to_owned(),
                canonical_sites: vec![
                    drift_site("repo-d", "src/d.rs", "is_blake3_hex", 40),
                    drift_site("repo-a", "src/a.rs", "is_blake3_hex", 12),
                    drift_site("repo-c", "src/c.rs", "valid_digest", 30),
                    drift_site("repo-b", "src/b.rs", "is_blake3_hex", 20),
                ],
                drift_sites: vec![
                    drift_site("repo-z", "src/drift_b.rs", "is_blake3_hex", 9),
                    drift_site("repo-y", "src/drift_a.rs", "is_blake3_hex", 0),
                ],
                counterexample: Some("b = 67 ('C')".to_owned()),
                full_input_witness: Some(witness_64.clone()),
                high_confidence: true,
            },
            SemanticDriftFinding {
                canonical_algo_hash: "cc".repeat(32),
                drift_algo_hash: "dd".repeat(32),
                relation: DriftRelation::StrictlyWeaker,
                signature_key: "(&str)->bool".to_owned(),
                shared_names: Vec::new(),
                token_similarity: 0.72,
                canonical_ir: "canon".to_owned(),
                drift_ir: "weak".to_owned(),
                canonical_sites: vec![drift_site("repo-a", "src/a.rs", "canon_a", 5)],
                drift_sites: vec![drift_site("repo-b", "src/b.rs", "weak_b", 8)],
                counterexample: Some("b = 65 ('A')".to_owned()),
                full_input_witness: None,
                high_confidence: false,
            },
            SemanticDriftFinding {
                canonical_algo_hash: "ee".repeat(32),
                drift_algo_hash: "ff".repeat(32),
                relation: DriftRelation::Incomparable,
                signature_key: "(&str)->bool".to_owned(),
                shared_names: vec!["check_id".to_owned()],
                token_similarity: 0.75,
                canonical_ir: "canon_i".to_owned(),
                drift_ir: "drift_i".to_owned(),
                canonical_sites: vec![drift_site("repo-a", "src/a.rs", "check_id", 15)],
                drift_sites: vec![drift_site("repo-b", "src/b.rs", "check_id", 22)],
                counterexample: None,
                full_input_witness: None,
                high_confidence: true,
            },
            SemanticDriftFinding {
                canonical_algo_hash: "11".repeat(32),
                drift_algo_hash: "22".repeat(32),
                relation: DriftRelation::Incomparable,
                signature_key: "(&str)->bool".to_owned(),
                shared_names: Vec::new(),
                token_similarity: 0.60,
                canonical_ir: "canon_l".to_owned(),
                drift_ir: "drift_l".to_owned(),
                canonical_sites: vec![drift_site("repo-a", "src/a.rs", "canon_l", 3)],
                drift_sites: vec![drift_site("repo-b", "src/b.rs", "drift_l", 4)],
                counterexample: None,
                full_input_witness: None,
                high_confidence: false,
            },
            SemanticDriftFinding {
                canonical_algo_hash: "33".repeat(32),
                drift_algo_hash: "44".repeat(32),
                relation: DriftRelation::StrictlyStronger,
                signature_key: "(&str)->bool".to_owned(),
                shared_names: vec!["is_record_digest".to_owned()],
                token_similarity: 0.85,
                canonical_ir: "canon_s".to_owned(),
                drift_ir: "strict_s".to_owned(),
                canonical_sites: vec![drift_site("repo-a", "src/a.rs", "is_record_digest", 7)],
                drift_sites: vec![drift_site("repo-b", "src/b.rs", "is_record_digest", 19)],
                counterexample: None,
                full_input_witness: Some("0".repeat(64)),
                high_confidence: true,
            },
            SemanticDriftFinding {
                canonical_algo_hash: "55".repeat(32),
                drift_algo_hash: "66".repeat(32),
                relation: DriftRelation::ProvenEquivalent,
                signature_key: "(&str)->bool".to_owned(),
                shared_names: vec!["same".to_owned()],
                token_similarity: 1.0,
                canonical_ir: "same".to_owned(),
                drift_ir: "same".to_owned(),
                canonical_sites: vec![drift_site("repo-a", "src/a.rs", "same", 1)],
                drift_sites: vec![drift_site("repo-b", "src/b.rs", "same", 1)],
                counterexample: None,
                full_input_witness: None,
                high_confidence: false,
            },
        ];

        let sarif = render_semantic_drift_sarif(&findings);
        assert_eq!(sarif["$schema"], SARIF_SCHEMA);
        assert_eq!(sarif["version"], "2.1.0");
        let driver = &sarif["runs"][0]["tool"]["driver"];
        assert_eq!(driver["name"], "vein");
        let rule_ids: Vec<&str> = driver["rules"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| r["id"].as_str().unwrap())
            .collect();
        assert_eq!(
            rule_ids,
            vec![
                "vein/semantic-drift-weaker",
                "vein/semantic-drift-stronger",
                "vein/semantic-drift-incomparable",
            ]
        );

        let results = sarif["runs"][0]["results"].as_array().unwrap();
        // 2 drift sites on finding 0 + 1 each on findings 1..=4 (ProvenEquivalent skipped) = 6.
        assert_eq!(results.len(), 6);

        // First two results are the sorted drift sites from finding 0.
        let r0 = &results[0];
        assert_eq!(r0["ruleId"], "vein/semantic-drift-weaker");
        assert_eq!(r0["ruleIndex"], 0);
        assert_eq!(r0["level"], "error");
        assert_eq!(
            r0["locations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "repo-y/src/drift_a.rs"
        );
        assert_eq!(regions(&r0["locations"][0]), (1, 1));
        let msg0 = r0["message"]["text"].as_str().unwrap();
        assert!(msg0.contains("strictly-weaker"), "{msg0}");
        assert!(msg0.contains("4 canonical site(s)"), "{msg0}");
        assert!(msg0.contains("b = 67 ('C')"), "{msg0}");
        assert!(msg0.contains(&witness_64), "{msg0}");
        assert!(
            msg0.contains("delegate to canonical `is_blake3_hex`"),
            "{msg0}"
        );

        // Related locations capped at 3, sorted deterministically by DriftSite.
        let rel0 = r0["relatedLocations"].as_array().unwrap();
        assert_eq!(rel0.len(), 3);
        let rel_uris: Vec<&str> = rel0
            .iter()
            .map(|l| {
                l["physicalLocation"]["artifactLocation"]["uri"]
                    .as_str()
                    .unwrap()
            })
            .collect();
        assert_eq!(
            rel_uris,
            vec!["repo-a/src/a.rs", "repo-b/src/b.rs", "repo-c/src/c.rs"]
        );
        assert!(
            rel0[0]["message"]["text"]
                .as_str()
                .unwrap()
                .contains("repo-a/src/a.rs:12 is_blake3_hex")
        );

        // Properties schema check.
        assert_eq!(r0["properties"]["high_confidence"], true);
        assert_eq!(r0["properties"]["relation"], "strictly-weaker");
        assert_eq!(r0["properties"]["counterexample"], "b = 67 ('C')");
        assert_eq!(r0["properties"]["full_input_witness"], witness_64);
        assert_eq!(r0["properties"]["shared_names"], json!(["is_blake3_hex"]));

        // Remaining severity mappings:
        assert_eq!(results[1]["level"], "error");
        assert_eq!(results[2]["ruleId"], "vein/semantic-drift-weaker");
        assert_eq!(results[2]["level"], "warning");
        assert_eq!(results[3]["ruleId"], "vein/semantic-drift-incomparable");
        assert_eq!(results[3]["level"], "warning");
        assert_eq!(results[4]["ruleId"], "vein/semantic-drift-incomparable");
        assert_eq!(results[4]["level"], "note");
        assert_eq!(results[5]["ruleId"], "vein/semantic-drift-stronger");
        assert_eq!(results[5]["level"], "note");

        // Determinism regardless of site ordering inside a finding.
        let mut permuted = findings.clone();
        permuted[0].canonical_sites.reverse();
        permuted[0].drift_sites.reverse();
        assert_eq!(
            serde_json::to_string(&sarif).unwrap(),
            serde_json::to_string(&render_semantic_drift_sarif(&permuted)).unwrap()
        );
    }

    #[test]
    fn algo_equiv_sarif_anchors_right_with_left_related_and_proof_metadata() {
        let matches = vec![
            AlgoEquivalenceMatch {
                left_repo: "repo-a".to_owned(),
                left_path: "src/loop.rs".to_owned(),
                left_symbol: "check_hex_loop".to_owned(),
                left_line: 4,
                right_repo: "repo-b".to_owned(),
                right_path: "src/iter.rs".to_owned(),
                right_symbol: "check_hex_all".to_owned(),
                right_line: 18,
                canonical_ir: "(iter_all (bytes $P0) $B0 (is_ascii_lower_hex $B0))".to_owned(),
                syntactic_match: false,
                proof_test: None,
                vermilion_proof: None,
                lean_proof: Some("theorem equiv : True := trivial".to_owned()),
            },
            AlgoEquivalenceMatch {
                left_repo: "repo-a".to_owned(),
                left_path: "src/same.rs".to_owned(),
                left_symbol: "f_left".to_owned(),
                left_line: 0,
                right_repo: "repo-c".to_owned(),
                right_path: "src/same.rs".to_owned(),
                right_symbol: "f_right".to_owned(),
                right_line: 0,
                canonical_ir: "(eq (len $P0) int(64))".to_owned(),
                syntactic_match: true,
                proof_test: None,
                vermilion_proof: None,
                lean_proof: None,
            },
        ];

        let sarif = render_algo_equiv_sarif(&matches);
        assert_eq!(sarif["$schema"], SARIF_SCHEMA);
        assert_eq!(sarif["version"], "2.1.0");
        let rules = sarif["runs"][0]["tool"]["driver"]["rules"]
            .as_array()
            .unwrap();
        assert_eq!(rules.len(), 1);
        assert_eq!(rules[0]["id"], "vein/algo-equiv");

        let results = sarif["runs"][0]["results"].as_array().unwrap();
        assert_eq!(results.len(), 2);

        let r0 = &results[0];
        assert_eq!(r0["ruleId"], "vein/algo-equiv");
        assert_eq!(r0["level"], "warning");
        assert_eq!(
            r0["locations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "repo-b/src/iter.rs"
        );
        assert_eq!(regions(&r0["locations"][0]), (18, 18));
        assert_eq!(
            r0["relatedLocations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "repo-a/src/loop.rs"
        );
        assert_eq!(regions(&r0["relatedLocations"][0]), (4, 4));
        let msg0 = r0["message"]["text"].as_str().unwrap();
        assert!(msg0.contains("non-syntactic"), "{msg0}");
        assert!(
            msg0.contains("Lean 4 equivalence proof synthesized"),
            "{msg0}"
        );
        assert_eq!(r0["properties"]["syntactic_match"], false);
        assert_eq!(r0["properties"]["lean_proof_synthesized"], true);

        let r1 = &results[1];
        assert_eq!(regions(&r1["locations"][0]), (1, 1));
        assert_eq!(regions(&r1["relatedLocations"][0]), (1, 1));
        let msg1 = r1["message"]["text"].as_str().unwrap();
        assert!(msg1.contains("syntactic"), "{msg1}");
        assert!(
            msg1.contains("no Lean 4 equivalence proof synthesized"),
            "{msg1}"
        );
        assert_eq!(r1["properties"]["syntactic_match"], true);
        assert_eq!(r1["properties"]["lean_proof_synthesized"], false);

        // Determinism check.
        assert_eq!(
            serde_json::to_string(&sarif).unwrap(),
            serde_json::to_string(&render_algo_equiv_sarif(&matches)).unwrap()
        );
    }

    #[test]
    fn rust_nickel_drift_sarif_emits_schema_rules_levels_witnesses_and_skips_equiv() {
        let witness_64 = "A".repeat(64);
        let findings = vec![
            RustNickelDriftFinding {
                rust_site: drift_site("mantle", "crates/core/src/hash.rs", "is_blake3_hex", 14),
                nickel_site: drift_site("mantle", "schemas/hash.ncl", "Blake3Hex", 22),
                relation: DriftRelation::StrictlyWeaker,
                signature_key: "(&str) -> Bool".to_owned(),
                shared_stems: vec!["blake3".to_owned(), "hex".to_owned()],
                rust_ir: "(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_lower_hex $B0)))".to_owned(),
                nickel_ir: "(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (class [0-9A-Fa-f])))".to_owned(),
                counterexample: Some("b = 65 ('A')".to_owned()),
                full_input_witness: Some(witness_64.clone()),
                high_confidence: true,
            },
            RustNickelDriftFinding {
                rust_site: drift_site("mantle", "crates/core/src/id.rs", "is_node_id", 8),
                nickel_site: drift_site("mantle", "schemas/alpha.ncl", "NodeHint", 0),
                relation: DriftRelation::StrictlyWeaker,
                signature_key: "(&str) -> Bool".to_owned(),
                shared_stems: vec!["node".to_owned()],
                rust_ir: "rust_weak".to_owned(),
                nickel_ir: "nickel_weak".to_owned(),
                counterexample: None,
                full_input_witness: None,
                high_confidence: false,
            },
            RustNickelDriftFinding {
                rust_site: drift_site("kiln", "crates/core/src/port.rs", "is_valid_port", 12),
                nickel_site: drift_site("kiln", "schemas/port.ncl", "ValidPort", 5),
                relation: DriftRelation::StrictlyStronger,
                signature_key: "(U64) -> Bool".to_owned(),
                shared_stems: vec!["port".to_owned()],
                rust_ir: "(le $P0 int(65535))".to_owned(),
                nickel_ir: "(and (ge $P0 int(1)) (le $P0 int(65535)))".to_owned(),
                counterexample: Some("arg_0 = 0".to_owned()),
                full_input_witness: None,
                high_confidence: true,
            },
            RustNickelDriftFinding {
                rust_site: drift_site("lattice", "crates/core/src/tag.rs", "is_stage_tag", 31),
                nickel_site: drift_site("lattice", "schemas/stage.ncl", "StageTag", 9),
                relation: DriftRelation::Incomparable,
                signature_key: "(&str) -> Bool".to_owned(),
                shared_stems: vec!["stage".to_owned(), "tag".to_owned()],
                rust_ir: "rust_incomp_hi".to_owned(),
                nickel_ir: "nickel_incomp_hi".to_owned(),
                counterexample: None,
                full_input_witness: None,
                high_confidence: true,
            },
            RustNickelDriftFinding {
                rust_site: drift_site("lattice", "crates/core/src/tag.rs", "is_stage_kind", 40),
                nickel_site: drift_site("lattice", "schemas/stage.ncl", "StageLabel", 18),
                relation: DriftRelation::Incomparable,
                signature_key: "(&str) -> Bool".to_owned(),
                shared_stems: vec!["stage".to_owned()],
                rust_ir: "rust_incomp_lo".to_owned(),
                nickel_ir: "nickel_incomp_lo".to_owned(),
                counterexample: None,
                full_input_witness: None,
                high_confidence: false,
            },
            RustNickelDriftFinding {
                rust_site: drift_site("mantle", "crates/core/src/hash.rs", "is_canonical_digest", 50),
                nickel_site: drift_site("mantle", "schemas/hash.ncl", "CanonicalDigest", 30),
                relation: DriftRelation::ProvenEquivalent,
                signature_key: "(&str) -> Bool".to_owned(),
                shared_stems: vec!["canonical".to_owned(), "digest".to_owned()],
                rust_ir: "same".to_owned(),
                nickel_ir: "same".to_owned(),
                counterexample: None,
                full_input_witness: None,
                high_confidence: true,
            },
        ];

        let sarif = render_rust_nickel_drift_sarif(&findings);
        assert_eq!(sarif["$schema"], SARIF_SCHEMA);
        assert_eq!(sarif["version"], "2.1.0");
        let driver = &sarif["runs"][0]["tool"]["driver"];
        assert_eq!(driver["name"], "vein");
        let rules: Vec<(&str, &str)> = driver["rules"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| (r["id"].as_str().unwrap(), r["name"].as_str().unwrap()))
            .collect();
        assert_eq!(
            rules,
            vec![
                ("VEIN-RN001", "nickel-strictly-weaker"),
                ("VEIN-RN002", "nickel-strictly-stronger"),
                ("VEIN-RN003", "rust-nickel-incomparable"),
            ]
        );

        let results = sarif["runs"][0]["results"].as_array().unwrap();
        // ProvenEquivalent must be skipped -> 5 drifted results sorted by (nickel_site, rust_site).
        assert_eq!(results.len(), 5);

        // Result 0: kiln/schemas/port.ncl (ValidPort, StrictlyStronger -> VEIN-RN002, warning)
        assert_eq!(results[0]["ruleId"], "VEIN-RN002");
        assert_eq!(results[0]["ruleIndex"], 1);
        assert_eq!(results[0]["level"], "warning");
        assert_eq!(
            results[0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "kiln/schemas/port.ncl"
        );
        assert_eq!(
            results[0]["relatedLocations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "kiln/crates/core/src/port.rs"
        );

        // Result 1: lattice/schemas/stage.ncl StageLabel (Incomparable low_confidence -> VEIN-RN003, note)
        assert_eq!(results[1]["ruleId"], "VEIN-RN003");
        assert_eq!(results[1]["ruleIndex"], 2);
        assert_eq!(results[1]["level"], "note");

        // Result 2: lattice/schemas/stage.ncl StageTag (Incomparable high_confidence -> VEIN-RN003, warning)
        assert_eq!(results[2]["ruleId"], "VEIN-RN003");
        assert_eq!(results[2]["ruleIndex"], 2);
        assert_eq!(results[2]["level"], "warning");

        // Result 3: mantle/schemas/alpha.ncl:0 clamped to 1 (StrictlyWeaker low_confidence -> VEIN-RN001, warning)
        assert_eq!(results[3]["ruleId"], "VEIN-RN001");
        assert_eq!(results[3]["level"], "warning");
        assert_eq!(regions(&results[3]["locations"][0]), (1, 1));

        // Result 4: mantle/schemas/hash.ncl:22 (Blake3Hex, StrictlyWeaker high_confidence -> VEIN-RN001, error)
        let r_hex = &results[4];
        assert_eq!(r_hex["ruleId"], "VEIN-RN001");
        assert_eq!(r_hex["ruleIndex"], 0);
        assert_eq!(r_hex["level"], "error");
        assert_eq!(
            r_hex["locations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "mantle/schemas/hash.ncl"
        );
        assert_eq!(regions(&r_hex["locations"][0]), (22, 22));
        assert_eq!(
            r_hex["relatedLocations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "mantle/crates/core/src/hash.rs"
        );
        assert_eq!(regions(&r_hex["relatedLocations"][0]), (14, 14));
        let msg = r_hex["message"]["text"].as_str().unwrap();
        assert!(msg.contains("Blake3Hex"), "{msg}");
        assert!(msg.contains("is_blake3_hex"), "{msg}");
        assert!(msg.contains("b = 65 ('A')"), "{msg}");
        assert!(msg.contains(&witness_64), "{msg}");
        assert_eq!(r_hex["properties"]["high_confidence"], true);
        assert_eq!(r_hex["properties"]["counterexample"], "b = 65 ('A')");
        assert_eq!(r_hex["properties"]["full_input_witness"], witness_64);
        assert_eq!(
            r_hex["properties"]["shared_stems"],
            json!(["blake3", "hex"])
        );
        assert!(
            r_hex["properties"]["rust_ir"]
                .as_str()
                .unwrap()
                .contains("iter_all")
        );
        assert!(
            r_hex["properties"]["nickel_ir"]
                .as_str()
                .unwrap()
                .contains("[0-9A-Fa-f]")
        );
        let fp = r_hex["partialFingerprints"]["primaryLocationLineHash"]
            .as_str()
            .unwrap();
        assert_eq!(fp.len(), 18);

        // Determinism regardless of input finding order.
        let mut reversed = findings.clone();
        reversed.reverse();
        assert_eq!(
            serde_json::to_string(&sarif).unwrap(),
            serde_json::to_string(&render_rust_nickel_drift_sarif(&reversed)).unwrap()
        );
    }
}
