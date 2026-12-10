//! SARIF 2.1.0 rendering of an [`AnalysisReport`] for IDE and CI consumption.
//!
//! Every [`CloneMatch`] becomes one result anchored on its left unit with the right unit
//! as a related location; every [`StructuralTypeCluster`] becomes one `VEIN005` result
//! anchored on its first member. Artifact URIs are `<repo>/<path>`, percent-encoded.
//! Line regions are clamped to `>= 1` (`endLine >= startLine`) so schema validation never
//! fails on 0-based or degenerate spans.

use serde_json::{Value, json};

use crate::cluster::{StructuralTypeCluster, TypeMemberRef};
use crate::index::{AnalysisReport, CloneMatch, CodeUnitRef, ExactMatchKind};
use crate::normalize::{TypeDeclKind, UnitKind};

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
    encode_uri_path(&format!("{repo}/{path}"))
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

/// Build the SARIF 2.1.0 log for `report` as a JSON value.
pub fn build_sarif_value(report: &AnalysisReport) -> Value {
    let rules: Vec<Value> = RULES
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

/// Render the SARIF 2.1.0 log for `report` as pretty-printed JSON.
pub fn render_sarif(report: &AnalysisReport) -> Result<String, String> {
    serde_json::to_string_pretty(&build_sarif_value(report))
        .map_err(|e| format!("failed to serialize SARIF log: {e}"))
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
        report.structural_type_clusters[0].members.truncate(0);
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
}
