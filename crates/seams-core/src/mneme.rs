//! Emit a Mneme `mneme.workspace-command` v1 document containing `code_unit` entities
//! and strictly `proposed` `similar_structure` relations.

use std::collections::BTreeSet;
use serde_json::{json, Value};
use crate::index::{AnalysisReport, CodeUnitRef};

fn stable_id(seed: &str) -> String {
    let hash = blake3::hash(seed.as_bytes());
    let hex = hash.to_hex();
    hex.as_str()[..32].to_owned()
}

fn sym(v: &str) -> Value {
    json!({ "t": "symbol", "v": v })
}

fn st(v: &str) -> Value {
    json!({ "t": "string", "v": v })
}

fn rec(label: &str, fields: Vec<Value>) -> Value {
    json!({ "t": "record", "label": sym(label), "fields": fields })
}

fn dict(entries: Vec<(&str, Value)>) -> Value {
    let mut sorted = entries;
    sorted.sort_by_key(|(k, _)| *k);
    let items: Vec<Value> = sorted
        .into_iter()
        .map(|(k, v)| json!({ "t": "entry", "key": sym(k), "value": v }))
        .collect();
    json!({ "t": "dictionary", "entries": items })
}

fn unit_ext_id(u: &CodeUnitRef) -> String {
    format!("code-unit:{}:{}:{}:{}", u.repo, u.path, u.symbol, &u.blake3[..12])
}

/// Build a `mneme.workspace-command` v1 JSON document for committing discovered seams
/// as strictly `proposed` `similar_structure` relations.
pub fn build_workspace_command(
    report: &AnalysisReport,
    base_revision: &str,
    scope_class: &str,
    scope_local: &str,
    idempotency_key: &str,
    recorded_at_ns: u64,
    recorded_order: u64,
) -> Value {
    let mut records = Vec::new();
    let mut emitted_units = BTreeSet::new();
    let mut rel_records = Vec::new();

    let scope_val = rec("scope", vec![sym(scope_class), st(scope_local)]);
    let time_val = rec(
        "recorded-time",
        vec![
            rec("instant", vec![json!({ "t": "int", "v": recorded_at_ns.to_string() })]),
            json!({ "t": "int", "v": recorded_order.to_string() }),
        ],
    );

    let mut ensure_unit = |u: &CodeUnitRef| -> String {
        let ext = unit_ext_id(u);
        let rid = stable_id(&format!("entity:{ext}"));
        if emitted_units.insert(ext.clone()) {
            let rev = stable_id(&format!("rev:{ext}:v1"));
            let label = format!("{}/{}::{} (L{}-L{})", u.repo, u.path, u.symbol, u.start_line, u.end_line);
            records.push(rec(
                "mneme-record",
                vec![
                    json!({ "t": "int", "v": "1" }),
                    sym("entity"),
                    rec("record-id", vec![st(&rid)]),
                    rec("revision-id", vec![st(&rev)]),
                    sym("none"),
                    scope_val.clone(),
                    time_val.clone(),
                    dict(vec![
                        ("entity-type", sym("code_unit")),
                        ("label", st(&label)),
                        (
                            "properties",
                            dict(vec![
                                ("blake3", st(&u.blake3)),
                                ("external-id", st(&ext)),
                                ("path", st(&u.path)),
                                ("repo", st(&u.repo)),
                                ("symbol", st(&u.symbol)),
                            ]),
                        ),
                    ]),
                ],
            ));
        }
        rid
    };

    for m in &report.matches {
        let l_rid = ensure_unit(&m.left);
        let r_rid = ensure_unit(&m.right);
        let rel_rid = stable_id(&format!("rel:similar_structure:{l_rid}:{r_rid}"));
        let rel_rev = stable_id(&format!("rev:rel:similar_structure:{l_rid}:{r_rid}:v1"));
        rel_records.push(rec(
            "mneme-record",
            vec![
                json!({ "t": "int", "v": "1" }),
                sym("relation"),
                rec("record-id", vec![st(&rel_rid)]),
                rec("revision-id", vec![st(&rel_rev)]),
                sym("none"),
                scope_val.clone(),
                time_val.clone(),
                dict(vec![
                    ("from", rec("local-ref", vec![rec("record-id", vec![st(&l_rid)]), sym("entity")])),
                    (
                        "properties",
                        dict(vec![
                            ("containment", st(&format!("{:.3}", m.containment))),
                            ("jaccard", st(&format!("{:.3}", m.jaccard))),
                            ("status", sym("proposed")),
                        ]),
                    ),
                    ("relation-type", sym("similar_structure")),
                    ("to", rec("local-ref", vec![rec("record-id", vec![st(&r_rid)]), sym("entity")])),
                ]),
            ],
        ));
    }
    drop(ensure_unit);
    records.extend(rel_records);

    json!({
        "format": "mneme.workspace-command",
        "version": 1,
        "baseRevision": base_revision,
        "actor": "seams-analyzer",
        "scope": { "class": scope_class, "local": scope_local },
        "idempotencyKey": idempotency_key,
        "records": records,
    })
}
