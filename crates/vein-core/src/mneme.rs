//! Emit Mneme `mneme.workspace-command` documents.
//!
//! * [`build_workspace_command`] (v1): `code_unit` entities and strictly `proposed`
//!   `similar_structure` relations.
//! * [`build_workspace_command_v2`] (lifecycle): additionally `seam_cluster` entities,
//!   `member_of` relations, and `resolved` revisions for relations reported previously
//!   but absent from the current report, so Mneme tracks each seam from proposal to
//!   resolution.
//!
//! Relation lifecycle IDs have the form `<relation-type>:<from-record-id>:<to-record-id>`;
//! the Mneme record-id of a relation is a pure function of that ID, so a later run can
//! tombstone a relation from its ID alone.

use std::collections::BTreeSet;

use serde_json::{Value, json};

use crate::cluster::{SeamCategory, SeamCluster, StructuralTypeCluster, TypeMemberRef};
use crate::index::{AnalysisReport, CloneMatch, CodeUnitRef, ExactMatchKind};
use crate::normalize::{TypeDeclKind, UnitKind};

const SIMILAR_STRUCTURE: &str = "similar_structure";
const MEMBER_OF: &str = "member_of";
const ISOMORPHIC_TYPE_SHAPE: &str = "isomorphic_type_shape";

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

fn int(v: u64) -> Value {
    json!({ "t": "int", "v": v.to_string() })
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
    let short = u.blake3.get(..12).unwrap_or(&u.blake3);
    format!("code-unit:{}:{}:{}:{short}", u.repo, u.path, u.symbol)
}

fn entity_record_id(ext: &str) -> String {
    stable_id(&format!("entity:{ext}"))
}

fn relation_record_id(relation_type: &str, from_rid: &str, to_rid: &str) -> String {
    stable_id(&format!("rel:{relation_type}:{from_rid}:{to_rid}"))
}

fn local_ref(rid: &str) -> Value {
    rec(
        "local-ref",
        vec![rec("record-id", vec![st(rid)]), sym("entity")],
    )
}

/// Scope and recorded-time values shared by every record of one command.
struct RecordContext {
    scope: Value,
    time: Value,
}

impl RecordContext {
    fn new(scope_class: &str, scope_local: &str, recorded_at_ns: u64, recorded_order: u64) -> Self {
        Self {
            scope: rec("scope", vec![sym(scope_class), st(scope_local)]),
            time: rec(
                "recorded-time",
                vec![
                    rec("instant", vec![int(recorded_at_ns)]),
                    int(recorded_order),
                ],
            ),
        }
    }

    fn record(&self, record_type: &str, rid: &str, rev: &str, payload: Value) -> Value {
        rec(
            "mneme-record",
            vec![
                int(1),
                sym(record_type),
                rec("record-id", vec![st(rid)]),
                rec("revision-id", vec![st(rev)]),
                sym("none"),
                self.scope.clone(),
                self.time.clone(),
                payload,
            ],
        )
    }

    /// `code_unit` entity record for `u`; returns `(external id, record id, record)`.
    fn code_unit(&self, u: &CodeUnitRef) -> (String, String, Value) {
        let ext = unit_ext_id(u);
        let rid = entity_record_id(&ext);
        let rev = stable_id(&format!("rev:{ext}:v1"));
        let label = format!(
            "{}/{}::{} (L{}-L{})",
            u.repo, u.path, u.symbol, u.start_line, u.end_line
        );
        let record = self.record(
            "entity",
            &rid,
            &rev,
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
        );
        (ext, rid, record)
    }

    fn relation(
        &self,
        relation_type: &str,
        from_rid: &str,
        to_rid: &str,
        rev: &str,
        properties: Vec<(&str, Value)>,
    ) -> Value {
        let rid = relation_record_id(relation_type, from_rid, to_rid);
        self.record(
            "relation",
            &rid,
            rev,
            dict(vec![
                ("from", local_ref(from_rid)),
                ("properties", dict(properties)),
                ("relation-type", sym(relation_type)),
                ("to", local_ref(to_rid)),
            ]),
        )
    }

    /// `similar_structure` relation with the v1 revision id and v1 properties plus `extra`.
    fn similar_structure(
        &self,
        m: &CloneMatch,
        l_rid: &str,
        r_rid: &str,
        extra: Vec<(&str, Value)>,
    ) -> Value {
        let rev = stable_id(&format!("rev:rel:{SIMILAR_STRUCTURE}:{l_rid}:{r_rid}:v1"));
        let mut properties = vec![
            ("containment", st(&format!("{:.3}", m.containment))),
            ("jaccard", st(&format!("{:.3}", m.jaccard))),
            ("status", sym("proposed")),
        ];
        properties.extend(extra);
        self.relation(SIMILAR_STRUCTURE, l_rid, r_rid, &rev, properties)
    }
}

fn command_document(
    base_revision: &str,
    scope_class: &str,
    scope_local: &str,
    idempotency_key: &str,
    records: Vec<Value>,
) -> Value {
    json!({
        "format": "mneme.workspace-command",
        "version": 1,
        "baseRevision": base_revision,
        "actor": "vein-analyzer",
        "scope": { "class": scope_class, "local": scope_local },
        "idempotencyKey": idempotency_key,
        "records": records,
    })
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
    let ctx = RecordContext::new(scope_class, scope_local, recorded_at_ns, recorded_order);
    let mut records = Vec::new();
    let mut emitted_units = BTreeSet::new();
    let mut rel_records = Vec::new();

    let mut ensure_unit = |u: &CodeUnitRef| -> String {
        let (ext, rid, record) = ctx.code_unit(u);
        if emitted_units.insert(ext) {
            records.push(record);
        }
        rid
    };

    for m in &report.matches {
        let l_rid = ensure_unit(&m.left);
        let r_rid = ensure_unit(&m.right);
        rel_records.push(ctx.similar_structure(m, &l_rid, &r_rid, Vec::new()));
    }
    records.extend(rel_records);

    command_document(
        base_revision,
        scope_class,
        scope_local,
        idempotency_key,
        records,
    )
}

/// Inputs to [`build_workspace_command_v2`]: the current report plus the lifecycle IDs
/// emitted by the previous run (its [`MnemeLifecycleOutput`] sets).
#[derive(Debug, Clone, Copy)]
pub struct MnemeLifecycleInput<'a> {
    pub report: &'a AnalysisReport,
    pub previous_unit_ext_ids: &'a BTreeSet<String>,
    pub previous_relation_ids: &'a BTreeSet<String>,
    pub base_revision: &'a str,
    pub scope_class: &'a str,
    pub scope_local: &'a str,
    pub idempotency_key: &'a str,
    pub recorded_at_ns: u64,
    pub recorded_order: u64,
}

/// Result of [`build_workspace_command_v2`]. Persist the ID sets and pass them back as
/// the next run's `previous_*` inputs.
#[derive(Debug, Clone, PartialEq)]
pub struct MnemeLifecycleOutput {
    pub command: Value,
    /// External IDs of every `code_unit` entity in this command.
    pub current_unit_ext_ids: BTreeSet<String>,
    /// Lifecycle IDs (`<type>:<from>:<to>`) of every `proposed` relation in this command.
    pub current_relation_ids: BTreeSet<String>,
    /// Current relations absent from `previous_relation_ids`.
    pub new_relations: usize,
    /// Previous relations absent from the current report, emitted as `resolved`.
    pub resolved_relations: usize,
}

fn exact_kind_str(kind: ExactMatchKind) -> &'static str {
    crate::vein_shared::exact_kind_str(kind)
}

fn unit_kind_str(kind: UnitKind) -> &'static str {
    crate::vein_shared::unit_kind_label(kind)
}

fn relation_lifecycle_id(relation_type: &str, from_rid: &str, to_rid: &str) -> String {
    format!("{relation_type}:{from_rid}:{to_rid}")
}

/// Split a lifecycle ID into `(relation type, from record id, to record id)`; `None` when
/// it is not of the form `<type>:<from>:<to>` with non-empty, colon-free parts.
fn parse_relation_lifecycle_id(id: &str) -> Option<(&str, &str, &str)> {
    let mut parts = id.split(':');
    let (relation_type, from, to) = (parts.next()?, parts.next()?, parts.next()?);
    let well_formed =
        parts.next().is_none() && !relation_type.is_empty() && !from.is_empty() && !to.is_empty();
    well_formed.then_some((relation_type, from, to))
}

fn seam_category_str(category: SeamCategory) -> &'static str {
    match category {
        SeamCategory::Logic => "logic",
        SeamCategory::TraitBoilerplate => "trait-boilerplate",
        SeamCategory::SyncedMirror => "synced-mirror",
        SeamCategory::DependencyReuse => "dependency-reuse",
    }
}

fn type_decl_kind_str(kind: TypeDeclKind) -> &'static str {
    match kind {
        TypeDeclKind::Struct => "struct",
        TypeDeclKind::Enum => "enum",
        TypeDeclKind::Trait => "trait",
    }
}

fn language_str(lang: Option<crate::lang::SourceLanguage>) -> &'static str {
    match lang {
        Some(crate::lang::SourceLanguage::Rust) => "rust",
        Some(crate::lang::SourceLanguage::Nix) => "nix",
        Some(crate::lang::SourceLanguage::Nickel) => "nickel",
        Some(crate::lang::SourceLanguage::Python) => "python",
        Some(crate::lang::SourceLanguage::TypeScript) => "typescript",
        Some(crate::lang::SourceLanguage::Lean) => "lean",
        None => "unknown",
    }
}

fn type_unit_ext_id(member: &TypeMemberRef, shape_blake3: &str) -> String {
    let short = shape_blake3.get(..12).unwrap_or(shape_blake3);
    format!(
        "type-unit:{}:{}:{}:{short}",
        member.repo, member.path, member.name
    )
}

fn type_unit_entity(
    ctx: &RecordContext,
    member: &TypeMemberRef,
    kind: TypeDeclKind,
    shape_blake3: &str,
    language: Option<crate::lang::SourceLanguage>,
) -> (String, String, Value) {
    let ext = type_unit_ext_id(member, shape_blake3);
    let rid = entity_record_id(&ext);
    let rev = stable_id(&format!("rev:{ext}:v1"));
    let label = format!(
        "{}/{}::{} ({} L{})",
        member.repo,
        member.path,
        member.name,
        type_decl_kind_str(kind),
        member.line
    );
    let record = ctx.record(
        "entity",
        &rid,
        &rev,
        dict(vec![
            ("entity-type", sym("type_unit")),
            ("label", st(&label)),
            (
                "properties",
                dict(vec![
                    ("external-id", st(&ext)),
                    ("kind", sym(type_decl_kind_str(kind))),
                    ("language", sym(language_str(language))),
                    ("line", int(member.line as u64)),
                    ("name", st(&member.name)),
                    ("path", st(&member.path)),
                    ("repo", st(&member.repo)),
                    ("shape-blake3", st(shape_blake3)),
                ]),
            ),
        ]),
    );
    (ext, rid, record)
}

fn type_shape_cluster_entity(ctx: &RecordContext, c: &StructuralTypeCluster) -> (String, Value) {
    let short = c.shape_blake3.get(..16).unwrap_or(&c.shape_blake3);
    let lang = language_str(c.language);
    let kind = type_decl_kind_str(c.kind);
    let ext = format!("type-shape-cluster:{lang}:{kind}:{short}");
    let rid = entity_record_id(&ext);
    let rev = stable_id(&format!("rev:{ext}:{}:v1", c.member_count));
    let sample = c.members.first().map_or("", |m| m.name.as_str());
    let label = format!(
        "platonic {kind} `{sample}` ({} members, {} repos)",
        c.member_count, c.repo_count
    );
    let record = ctx.record(
        "entity",
        &rid,
        &rev,
        dict(vec![
            ("entity-type", sym("type_shape_cluster")),
            ("label", st(&label)),
            (
                "properties",
                dict(vec![
                    ("canonical-signature", st(&c.canonical_signature)),
                    ("external-id", st(&ext)),
                    ("kind", sym(kind)),
                    ("language", sym(lang)),
                    ("member-count", int(c.member_count as u64)),
                    ("repo-count", int(c.repo_count as u64)),
                    ("shape-blake3", st(&c.shape_blake3)),
                ]),
            ),
        ]),
    );
    (rid, record)
}

fn seam_cluster_entity(ctx: &RecordContext, c: &SeamCluster) -> (String, Value) {
    let ext = format!("seam-cluster:{}", c.id);
    let rid = entity_record_id(&ext);
    let rev = stable_id(&format!("rev:{ext}:{}:v1", c.member_count));
    let symbol = c.members.first().map_or("", |m| m.symbol.as_str());
    let label = format!(
        "seam {} `{symbol}` ({} members, {} repos)",
        c.id, c.member_count, c.repo_count
    );
    let record = ctx.record(
        "entity",
        &rid,
        &rev,
        dict(vec![
            ("entity-type", sym("seam_cluster")),
            ("label", st(&label)),
            (
                "properties",
                dict(vec![
                    ("canonical-hash", st(&c.id)),
                    ("category", sym(seam_category_str(c.category))),
                    ("crate-count", int(c.crate_count as u64)),
                    ("duplicated-lines", int(c.duplicated_lines as u64)),
                    ("exact-kind", sym(exact_kind_str(c.exact_kind))),
                    ("external-id", st(&ext)),
                    ("kind", sym(unit_kind_str(c.kind))),
                    ("member-count", int(c.member_count as u64)),
                    ("repo-count", int(c.repo_count as u64)),
                    ("roi-score", st(&format!("{:.3}", c.roi_score))),
                ]),
            ),
        ]),
    );
    (rid, record)
}

/// Build a lifecycle-aware `mneme.workspace-command`.
///
/// Records, in order: `code_unit` entities (first appearance in matches, then cluster
/// members), `seam_cluster` entities, `proposed` `similar_structure` relations (carrying
/// `exact-kind`), `proposed` `member_of` relations (code unit -> seam cluster), and one
/// `resolved` revision per well-formed previous relation ID missing from this report.
/// Code-unit entities and `similar_structure` record ids are identical to
/// [`build_workspace_command`]'s, so v1 and v2 commands address the same Mneme records.
/// Malformed previous relation IDs cannot be addressed and are skipped.
pub fn build_workspace_command_v2(input: &MnemeLifecycleInput<'_>) -> MnemeLifecycleOutput {
    let report = input.report;
    let ctx = RecordContext::new(
        input.scope_class,
        input.scope_local,
        input.recorded_at_ns,
        input.recorded_order,
    );
    let mut unit_records = Vec::new();
    let mut current_unit_ext_ids = BTreeSet::new();
    let mut ensure_unit = |u: &CodeUnitRef| -> String {
        let (ext, rid, record) = ctx.code_unit(u);
        if current_unit_ext_ids.insert(ext) {
            unit_records.push(record);
        }
        rid
    };

    let mut current_relation_ids = BTreeSet::new();
    let mut relation_records = Vec::new();
    for m in &report.matches {
        let l_rid = ensure_unit(&m.left);
        let r_rid = ensure_unit(&m.right);
        if current_relation_ids.insert(relation_lifecycle_id(SIMILAR_STRUCTURE, &l_rid, &r_rid)) {
            let extra = vec![("exact-kind", sym(exact_kind_str(m.exact_ast_match)))];
            relation_records.push(ctx.similar_structure(m, &l_rid, &r_rid, extra));
        }
    }

    let mut cluster_records = Vec::new();
    for c in &report.clusters {
        let (cluster_rid, record) = seam_cluster_entity(&ctx, c);
        cluster_records.push(record);
        for member in &c.members {
            let unit_rid = ensure_unit(member);
            if current_relation_ids.insert(relation_lifecycle_id(
                MEMBER_OF,
                &unit_rid,
                &cluster_rid,
            )) {
                let rev = stable_id(&format!("rev:rel:{MEMBER_OF}:{unit_rid}:{cluster_rid}:v1"));
                relation_records.push(ctx.relation(
                    MEMBER_OF,
                    &unit_rid,
                    &cluster_rid,
                    &rev,
                    vec![("status", sym("proposed"))],
                ));
            }
        }
    }

    for tc in &report.structural_type_clusters {
        let (cluster_rid, record) = type_shape_cluster_entity(&ctx, tc);
        cluster_records.push(record);
        for member in &tc.members {
            let (ext, unit_rid, unit_record) =
                type_unit_entity(&ctx, member, tc.kind, &tc.shape_blake3, tc.language);
            if current_unit_ext_ids.insert(ext) {
                unit_records.push(unit_record);
            }
            if current_relation_ids.insert(relation_lifecycle_id(
                ISOMORPHIC_TYPE_SHAPE,
                &unit_rid,
                &cluster_rid,
            )) {
                let rev = stable_id(&format!(
                    "rev:rel:{ISOMORPHIC_TYPE_SHAPE}:{unit_rid}:{cluster_rid}:v1"
                ));
                relation_records.push(ctx.relation(
                    ISOMORPHIC_TYPE_SHAPE,
                    &unit_rid,
                    &cluster_rid,
                    &rev,
                    vec![
                        ("shape-blake3", st(&tc.shape_blake3)),
                        ("status", sym("proposed")),
                    ],
                ));
            }
        }
    }

    let mut resolved_relations = 0;
    let mut tombstones = Vec::new();
    for previous in input
        .previous_relation_ids
        .difference(&current_relation_ids)
    {
        let Some((relation_type, from_rid, to_rid)) = parse_relation_lifecycle_id(previous) else {
            continue;
        };
        let rev = stable_id(&format!(
            "rev:rel:{previous}:resolved:{}:{}",
            input.base_revision, input.idempotency_key
        ));
        tombstones.push(ctx.relation(
            relation_type,
            from_rid,
            to_rid,
            &rev,
            vec![
                ("resolved-at-revision", st(input.base_revision)),
                ("status", sym("resolved")),
            ],
        ));
        resolved_relations += 1;
    }
    let new_relations = current_relation_ids
        .difference(input.previous_relation_ids)
        .count();

    let mut records = unit_records;
    records.extend(cluster_records);
    records.extend(relation_records);
    records.extend(tombstones);

    MnemeLifecycleOutput {
        command: command_document(
            input.base_revision,
            input.scope_class,
            input.scope_local,
            input.idempotency_key,
            records,
        ),
        current_unit_ext_ids,
        current_relation_ids,
        new_relations,
        resolved_relations,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::index::CloneMatch;

    fn unit(repo: &str, path: &str, symbol: &str, start: usize) -> CodeUnitRef {
        CodeUnitRef {
            repo: repo.to_owned(),
            path: path.to_owned(),
            kind: UnitKind::Function,
            symbol: symbol.to_owned(),
            start_line: start,
            end_line: start + 9,
            line_count: 10,
            token_count: 80,
            blake3: format!("{:0>64}", format!("{repo}{symbol}").len()),
            strict_blake3: String::new(),
            literal_blake3: String::new(),
            is_test: false,
            role: Default::default(),
            visibility: Default::default(),
            package_name: None,
        }
    }

    fn clone_match(
        left: CodeUnitRef,
        right: CodeUnitRef,
        jaccard: f64,
        kind: ExactMatchKind,
    ) -> CloneMatch {
        CloneMatch {
            kind: UnitKind::Function,
            jaccard,
            containment: 0.8,
            shared_shingles: 20,
            exact_ast_match: kind,
            left,
            right,
        }
    }

    fn cluster(id: &str, members: Vec<CodeUnitRef>) -> SeamCluster {
        SeamCluster {
            id: id.to_owned(),
            kind: UnitKind::Function,
            exact_kind: ExactMatchKind::ExactNormalizedAst,
            member_count: members.len(),
            repo_count: 2,
            crate_count: 2,
            avg_lines: 10,
            duplicated_lines: 10,
            min_jaccard: 1.0,
            avg_jaccard: 1.0,
            roi_score: 20.25,
            members,
            category: Default::default(),
        }
    }

    fn report(matches: Vec<CloneMatch>, clusters: Vec<SeamCluster>) -> AnalysisReport {
        AnalysisReport {
            schema_version: 2,
            files_indexed: 3,
            files_skipped_parse_error: 0,
            units_indexed: 3,
            matches,
            repeated_types: Vec::new(),
            clusters,
            structural_type_clusters: Vec::new(),
        }
    }

    fn two_match_report() -> AnalysisReport {
        report(
            vec![
                CloneMatch {
                    containment: 1.0,
                    shared_shingles: 40,
                    ..clone_match(
                        unit("repo-a", "src/a.rs", "parse", 3),
                        unit("repo-b", "src/b.rs", "parse", 7),
                        1.0,
                        ExactMatchKind::ExactNormalizedAst,
                    )
                },
                clone_match(
                    unit("repo-a", "src/a.rs", "parse", 3),
                    unit("repo-c", "lib/c.rs", "parse_it", 1),
                    0.61234,
                    ExactMatchKind::NearClone,
                ),
            ],
            Vec::new(),
        )
    }

    fn lifecycle(
        report: &AnalysisReport,
        prev_units: &BTreeSet<String>,
        prev_relations: &BTreeSet<String>,
    ) -> MnemeLifecycleOutput {
        build_workspace_command_v2(&MnemeLifecycleInput {
            report,
            previous_unit_ext_ids: prev_units,
            previous_relation_ids: prev_relations,
            base_revision: "rev-2",
            scope_class: "project",
            scope_local: "vein",
            idempotency_key: "key-2",
            recorded_at_ns: 99,
            recorded_order: 3,
        })
    }

    fn records(command: &Value) -> &[Value] {
        command["records"].as_array().map_or(&[], Vec::as_slice)
    }

    fn record_type(record: &Value) -> &str {
        record["fields"][1]["v"].as_str().unwrap_or_default()
    }

    fn record_id(record: &Value) -> &str {
        record["fields"][2]["fields"][0]["v"]
            .as_str()
            .unwrap_or_default()
    }

    fn payload_entry<'a>(record: &'a Value, key: &str) -> Option<&'a Value> {
        record["fields"][7]["entries"]
            .as_array()?
            .iter()
            .find(|e| e["key"]["v"] == key)
            .map(|e| &e["value"])
    }

    fn property<'a>(record: &'a Value, key: &str) -> Option<&'a Value> {
        payload_entry(record, "properties")?["entries"]
            .as_array()?
            .iter()
            .find(|e| e["key"]["v"] == key)
            .map(|e| &e["value"])
    }

    fn of_type<'a>(command: &'a Value, record_type_name: &str, kind: &str) -> Vec<&'a Value> {
        let type_key = if record_type_name == "entity" {
            "entity-type"
        } else {
            "relation-type"
        };
        records(command)
            .iter()
            .filter(|r| record_type(r) == record_type_name)
            .filter(|r| payload_entry(r, type_key).is_some_and(|t| t["v"] == kind))
            .collect()
    }

    #[test]
    fn v1_output_is_byte_identical_to_pre_v2_emitter() {
        let v = build_workspace_command(
            &two_match_report(),
            "rev-1",
            "project",
            "vein",
            "key-1",
            42,
            7,
        );
        let s = serde_json::to_string(&v).unwrap();
        // BLAKE3 of the v1 emitter's output for this fixture, captured before the v2 refactor.
        assert_eq!(
            blake3::hash(s.as_bytes()).to_hex().as_str(),
            "601df9be2b4e96f65a264f80f9ead56b34d9fe825e5f287932e80bba60f6efd7"
        );
    }

    #[test]
    fn v2_shares_unit_and_relation_records_with_v1() {
        let r = two_match_report();
        let v1 = build_workspace_command(&r, "rev-1", "project", "vein", "key-1", 42, 7);
        let v2 = lifecycle(&r, &BTreeSet::new(), &BTreeSet::new()).command;

        assert_eq!(v2["format"], "mneme.workspace-command");
        let v1_units = of_type(&v1, "entity", "code_unit");
        let v2_units = of_type(&v2, "entity", "code_unit");
        assert_eq!(v1_units.len(), 3);
        let ids = |rs: &[&Value]| {
            rs.iter()
                .map(|r| record_id(r).to_owned())
                .collect::<Vec<_>>()
        };
        assert_eq!(ids(&v1_units), ids(&v2_units));
        let v1_rels = of_type(&v1, "relation", SIMILAR_STRUCTURE);
        let v2_rels = of_type(&v2, "relation", SIMILAR_STRUCTURE);
        assert_eq!(ids(&v1_rels), ids(&v2_rels));
        assert_eq!(
            property(v2_rels[0], "exact-kind").unwrap()["v"],
            "exact-normalized-ast"
        );
        assert_eq!(
            property(v2_rels[1], "exact-kind").unwrap()["v"],
            "near-clone"
        );
        assert_eq!(property(v2_rels[1], "status").unwrap()["v"], "proposed");
        assert_eq!(property(v2_rels[1], "jaccard").unwrap()["v"], "0.612");
    }

    #[test]
    fn v2_emits_seam_cluster_entities_and_membership() {
        let members = vec![
            unit("repo-a", "src/a.rs", "parse", 3),
            unit("repo-b", "src/b.rs", "parse", 7),
        ];
        let mut r = two_match_report();
        r.clusters = vec![cluster("00112233aabbccdd", members)];
        let out = lifecycle(&r, &BTreeSet::new(), &BTreeSet::new());

        let clusters = of_type(&out.command, "entity", "seam_cluster");
        assert_eq!(clusters.len(), 1);
        let c = clusters[0];
        assert_eq!(property(c, "member-count").unwrap()["v"], "2");
        assert_eq!(property(c, "repo-count").unwrap()["v"], "2");
        assert_eq!(property(c, "roi-score").unwrap()["v"], "20.250");
        assert_eq!(
            property(c, "canonical-hash").unwrap()["v"],
            "00112233aabbccdd"
        );
        assert_eq!(of_type(&out.command, "relation", MEMBER_OF).len(), 2);
        assert_eq!(out.current_unit_ext_ids.len(), 3);
        assert_eq!(out.current_relation_ids.len(), 4);
        assert_eq!(out.new_relations, 4);
        assert_eq!(out.resolved_relations, 0);
    }

    #[test]
    fn disappeared_seam_is_emitted_as_resolved() {
        let first = lifecycle(&two_match_report(), &BTreeSet::new(), &BTreeSet::new());
        let gone_rel = of_type(&first.command, "relation", SIMILAR_STRUCTURE)[1];

        let mut fixed = two_match_report();
        fixed.matches.truncate(1);
        let second = lifecycle(
            &fixed,
            &first.current_unit_ext_ids,
            &first.current_relation_ids,
        );

        assert_eq!(second.new_relations, 0);
        assert_eq!(second.resolved_relations, 1);
        assert_eq!(second.current_relation_ids.len(), 1);
        let rels = of_type(&second.command, "relation", SIMILAR_STRUCTURE);
        assert_eq!(rels.len(), 2);
        let tomb = rels[1];
        assert_eq!(
            record_id(tomb),
            record_id(gone_rel),
            "tombstone revises the same record"
        );
        assert_eq!(property(tomb, "status").unwrap()["v"], "resolved");
        assert_eq!(
            property(tomb, "resolved-at-revision").unwrap()["v"],
            "rev-2"
        );
        assert_eq!(payload_entry(tomb, "from"), payload_entry(gone_rel, "from"));
        assert_eq!(payload_entry(tomb, "to"), payload_entry(gone_rel, "to"));
        assert_ne!(
            tomb["fields"][3], gone_rel["fields"][3],
            "resolution is a new revision"
        );

        // Steady state: nothing new, nothing resolved.
        let third = lifecycle(
            &fixed,
            &second.current_unit_ext_ids,
            &second.current_relation_ids,
        );
        assert_eq!((third.new_relations, third.resolved_relations), (0, 0));
    }

    #[test]
    fn malformed_previous_relation_ids_are_skipped() {
        let prev: BTreeSet<String> = [
            "garbage".to_owned(),
            "a:b:c:d".to_owned(),
            "x::y".to_owned(),
        ]
        .into_iter()
        .collect();
        let out = lifecycle(&two_match_report(), &BTreeSet::new(), &prev);
        assert_eq!(out.resolved_relations, 0);
        assert!(
            records(&out.command)
                .iter()
                .all(|r| property(r, "status").is_none_or(|s| s["v"] != "resolved"))
        );
    }

    #[test]
    fn v2_is_deterministic_and_dedupes_repeated_pairs() {
        let mut r = two_match_report();
        r.matches.push(r.matches[0].clone());
        let a = lifecycle(&r, &BTreeSet::new(), &BTreeSet::new());
        let b = lifecycle(&r, &BTreeSet::new(), &BTreeSet::new());
        assert_eq!(a, b);
        assert_eq!(of_type(&a.command, "relation", SIMILAR_STRUCTURE).len(), 2);
    }

    #[test]
    fn short_unit_hash_does_not_panic() {
        let mut r = two_match_report();
        r.matches[0].left.blake3 = "abc".to_owned();
        let v = build_workspace_command(&r, "rev", "project", "vein", "k", 0, 0);
        assert_eq!(records(&v).len(), 6);
    }

    #[test]
    fn v2_emits_type_shape_clusters_and_resolves_them_on_removal() {
        let mut r = report(Vec::new(), Vec::new());
        r.structural_type_clusters = vec![StructuralTypeCluster {
            shape_blake3: "deadbeef00112233445566778899aabb".to_owned(),
            kind: TypeDeclKind::Struct,
            canonical_signature: "struct { String, u64 }".to_owned(),
            member_count: 2,
            repo_count: 2,
            language: Some(crate::lang::SourceLanguage::Rust),
            members: vec![
                TypeMemberRef {
                    repo: "kiln".to_owned(),
                    path: "src/lease.rs".to_owned(),
                    name: "LeaseWindow".to_owned(),
                    line: 14,
                    serde_attrs: vec!["Serialize".to_owned()],
                    role: Default::default(),
                },
                TypeMemberRef {
                    repo: "rats".to_owned(),
                    path: "ratcore/src/window.rs".to_owned(),
                    name: "FrameSpan".to_owned(),
                    line: 22,
                    serde_attrs: Vec::new(),
                    role: Default::default(),
                },
            ],
        }];

        let first = lifecycle(&r, &BTreeSet::new(), &BTreeSet::new());
        let shapes = of_type(&first.command, "entity", "type_shape_cluster");
        assert_eq!(shapes.len(), 1);
        assert_eq!(
            property(shapes[0], "canonical-signature").unwrap()["v"],
            "struct { String, u64 }"
        );
        assert_eq!(property(shapes[0], "repo-count").unwrap()["v"], "2");
        assert_eq!(of_type(&first.command, "entity", "type_unit").len(), 2);
        let iso_rels = of_type(&first.command, "relation", ISOMORPHIC_TYPE_SHAPE);
        assert_eq!(iso_rels.len(), 2);
        assert_eq!(property(iso_rels[0], "status").unwrap()["v"], "proposed");
        assert_eq!(first.new_relations, 2);

        let empty = report(Vec::new(), Vec::new());
        let second = lifecycle(
            &empty,
            &first.current_unit_ext_ids,
            &first.current_relation_ids,
        );
        assert_eq!(second.resolved_relations, 2);
        let resolved = of_type(&second.command, "relation", ISOMORPHIC_TYPE_SHAPE);
        assert_eq!(resolved.len(), 2);
        assert!(
            resolved
                .iter()
                .all(|rel| property(rel, "status").unwrap()["v"] == "resolved")
        );
    }
}
