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

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use serde_json::{Value, json};

use crate::algo_equiv::AlgoEquivalenceMatch;
use crate::cluster::{SeamCategory, SeamCluster, StructuralTypeCluster, TypeMemberRef};
use crate::fleet_index::{FleetLeafEntry, FleetLeafIndex};
use crate::index::{AnalysisReport, CloneMatch, CodeUnitRef};
use crate::nickel_rust_equiv::RustNickelDriftFinding;
use crate::normalize::TypeDeclKind;
use crate::semantic_drift::{DriftRelation, DriftSite, SemanticDriftFinding};
use crate::vein_shared::{exact_kind_str, type_kind_label, unit_kind_label};

const SIMILAR_STRUCTURE: &str = "similar_structure";
const MEMBER_OF: &str = "member_of";
const ISOMORPHIC_TYPE_SHAPE: &str = "isomorphic_type_shape";
const ALGORITHMICALLY_EQUIVALENT: &str = "algorithmically_equivalent";
const STRICTLY_WEAKER_THAN: &str = "strictly_weaker_than";
const STRICTLY_STRONGER_THAN: &str = "strictly_stronger_than";
const INCOMPARABLE_WITH: &str = "incomparable_with";
const RUST_NICKEL_EQUIVALENT: &str = "rust_nickel_equivalent";
const NICKEL_WEAKER_THAN: &str = "nickel_weaker_than";
const RUST_WEAKER_THAN: &str = "rust_weaker_than";
const CANONICAL_PRIMITIVE: &str = "canonical_primitive";
const CONSOLIDATION_OUTCOME: &str = "consolidation_outcome";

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

fn boolean(v: bool) -> Value {
    json!({ "t": "bool", "v": v })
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
        self.record_with_predecessor(record_type, rid, rev, None, payload)
    }

    fn record_with_predecessor(
        &self,
        record_type: &str,
        rid: &str,
        rev: &str,
        predecessor: Option<&str>,
        payload: Value,
    ) -> Value {
        let pred = match predecessor {
            Some(prev_rev) => rec("revision-id", vec![st(prev_rev)]),
            None => sym("none"),
        };
        rec(
            "mneme-record",
            vec![
                int(1),
                sym(record_type),
                rec("record-id", vec![st(rid)]),
                rec("revision-id", vec![st(rev)]),
                pred,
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
        self.relation_with_predecessor(relation_type, from_rid, to_rid, rev, None, properties)
    }

    fn relation_with_predecessor(
        &self,
        relation_type: &str,
        from_rid: &str,
        to_rid: &str,
        rev: &str,
        predecessor: Option<&str>,
        properties: Vec<(&str, Value)>,
    ) -> Value {
        let rid = relation_record_id(relation_type, from_rid, to_rid);
        self.record_with_predecessor(
            "relation",
            &rid,
            rev,
            predecessor,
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

fn language_str(lang: Option<crate::lang::SourceLanguage>) -> &'static str {
    match lang {
        Some(crate::lang::SourceLanguage::Rust) => "rust",
        Some(crate::lang::SourceLanguage::Nix) => "nix",
        Some(crate::lang::SourceLanguage::Nickel) => "nickel",
        Some(crate::lang::SourceLanguage::Python) => "python",
        Some(crate::lang::SourceLanguage::TypeScript) => "typescript",
        Some(crate::lang::SourceLanguage::Lean) => "lean",
        Some(crate::lang::SourceLanguage::Nssa) => "nssa",
        Some(crate::lang::SourceLanguage::C) => "c",
        Some(crate::lang::SourceLanguage::Go) => "go",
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
        type_kind_label(kind),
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
                    ("kind", sym(type_kind_label(kind))),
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
    let kind = type_kind_label(c.kind);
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
                    ("kind", sym(unit_kind_label(c.kind))),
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
        let prev_rev = stable_id(&format!("rev:rel:{relation_type}:{from_rid}:{to_rid}:v1"));
        let rev = stable_id(&format!(
            "rev:rel:{previous}:resolved:{}:{}",
            input.base_revision, input.idempotency_key
        ));
        tombstones.push(ctx.relation_with_predecessor(
            relation_type,
            from_rid,
            to_rid,
            &rev,
            Some(&prev_rev),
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

/// Serializable lifecycle state persisted between runs (`--mneme-prev-state`).
#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct MnemeLifecycleState {
    #[serde(default)]
    pub unit_ext_ids: BTreeSet<String>,
    #[serde(default)]
    pub relation_ids: BTreeSet<String>,
}

// ---------------------------------------------------------------------------
// Wave 39: Epistemic v3 Provenance & FleetLeafIndex Primitives
// ---------------------------------------------------------------------------

/// Summary of one proof-carrying consolidation or drift-fixpoint run emitted as an
/// epistemic `outcome` record (`consolidation_outcome`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct MnemeConsolidationOutcome {
    pub shared_crate_name: String,
    pub applied: bool,
    pub consolidated_classes: usize,
    pub lean_verified_members: usize,
    pub rewritten_functions: usize,
    pub adopted_drift_functions: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof_cert_path: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kamacite_receipt_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub compiler_lab_audit_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean_version: Option<String>,
}

/// Inputs to [`build_epistemic_workspace_command`]: algorithmic equivalences,
/// semantic drift findings, Rust ↔ Nickel drift findings, `FleetLeafIndex` canonical
/// primitives, and proof-carrying consolidation outcomes.
#[derive(Debug, Clone, Copy)]
pub struct MnemeEpistemicInput<'a> {
    pub algo_matches: &'a [AlgoEquivalenceMatch],
    pub semantic_drift: &'a [SemanticDriftFinding],
    pub rust_nickel_drift: &'a [RustNickelDriftFinding],
    pub fleet_index: Option<&'a FleetLeafIndex>,
    pub consolidation_outcomes: &'a [MnemeConsolidationOutcome],
    pub lean_verified: bool,
    pub lean_version: Option<&'a str>,
    pub kamacite_receipt_blake3: Option<&'a str>,
    pub compiler_lab_audit_blake3: Option<&'a str>,
    pub base_revision: &'a str,
    pub scope_class: &'a str,
    pub scope_local: &'a str,
    pub idempotency_key: &'a str,
    pub recorded_at_ns: u64,
    pub recorded_order: u64,
}

fn site_code_unit_ext_id(repo: &str, path: &str, symbol: &str, hash: &str) -> String {
    let short = hash.get(..12).unwrap_or(hash);
    format!("code-unit:{repo}:{path}:{symbol}:{short}")
}

fn drift_site_hash(site: &DriftSite, algo_hash: &str) -> String {
    if !algo_hash.is_empty() {
        return algo_hash.to_owned();
    }
    blake3::hash(format!("{}:{}:{}:{}", site.repo, site.path, site.symbol, site.line).as_bytes())
        .to_hex()
        .to_string()
}

fn push_optional_evidence_props(
    props: &mut Vec<(&str, Value)>,
    kamacite_receipt_blake3: Option<&str>,
    compiler_lab_audit_blake3: Option<&str>,
    lean_version: Option<&str>,
) {
    if let Some(hash) = kamacite_receipt_blake3.filter(|s| !s.is_empty()) {
        props.push(("kamacite-receipt-blake3", st(hash)));
    }
    if let Some(hash) = compiler_lab_audit_blake3.filter(|s| !s.is_empty()) {
        props.push(("compiler-lab-audit-blake3", st(hash)));
    }
    if let Some(ver) = lean_version.filter(|s| !s.is_empty()) {
        props.push(("lean-version", st(ver)));
    }
}

fn algo_signature_key(m: &AlgoEquivalenceMatch, algo_hash: &str) -> String {
    if let Some(proof) = m.lean_proof.as_deref()
        && let Some(line) = proof.lines().find(|l| l.trim_start().starts_with("def "))
        && let Some((_, rest)) = line.split_once(':')
    {
        let sig = rest.split(":=").next().unwrap_or(rest).trim();
        if !sig.is_empty() {
            return sig.to_owned();
        }
    }
    let short = algo_hash.get(..16).unwrap_or(algo_hash);
    format!("algo:{short}")
}

/// Build an epistemic v3 `mneme.workspace-command` Preserves-shaped JSON document with
/// distinct epistemic record kinds (`observation`, `hypothesis`, `assertion`, `outcome`).
pub fn build_epistemic_workspace_command(input: &MnemeEpistemicInput<'_>) -> Value {
    let (records, _) = build_epistemic_records(input, None);
    command_document(
        input.base_revision,
        input.scope_class,
        input.scope_local,
        input.idempotency_key,
        records,
    )
}

// ---------------------------------------------------------------------------
// Wave 41: Native Mneme External Miner (`mneme.miner-proposal.v1`)
// ---------------------------------------------------------------------------

/// External miner proposal format identifier accepted by `mneme miner run`.
pub const MINER_PROPOSAL_FORMAT: &str = "mneme.miner-proposal";
/// External miner proposal schema version.
pub const MINER_PROPOSAL_VERSION: u32 = 1;
/// Stable miner identifier reported by Vein in `mneme.miner-proposal.v1`.
pub const VEIN_MINER_ID: &str = "vein";
/// Default 32-hex genesis workspace revision used when `--base-rev` is empty.
pub const GENESIS_BASE_REVISION: &str = "00000000000000000000000000000000";

fn normalize_miner_base_revision(base_revision: &str) -> &str {
    let trimmed = base_revision.trim();
    if trimmed.is_empty() {
        GENESIS_BASE_REVISION
    } else {
        trimmed
    }
}

fn scoped_entity_record_id(pin_base_rev: Option<&str>, ext: &str) -> String {
    match pin_base_rev {
        Some(base_rev) => stable_id(&format!("miner:{base_rev}:entity:{ext}")),
        None => entity_record_id(ext),
    }
}

fn scoped_relation_record_id(
    pin_base_rev: Option<&str>,
    relation_type: &str,
    from_rid: &str,
    to_rid: &str,
) -> String {
    match pin_base_rev {
        Some(base_rev) => stable_id(&format!(
            "miner:{base_rev}:rel:{relation_type}:{from_rid}:{to_rid}"
        )),
        None => relation_record_id(relation_type, from_rid, to_rid),
    }
}

fn miner_cursor_from_fingerprints(fingerprints: &BTreeSet<String>) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"vein-miner-cursor-v1\n");
    for fp in fingerprints {
        hasher.update(fp.as_bytes());
        hasher.update(b"\n");
    }
    let hex = hasher.finalize().to_hex();
    let short = hex.as_str().get(..16).unwrap_or(hex.as_str());
    format!("vein-miner-v1:{short}")
}

fn miner_proposal_document(
    base_revision: &str,
    new_cursor: &str,
    records: Vec<Value>,
    diag_code: &str,
    diag_message: &str,
) -> Value {
    let work_units = records.len() as u64;
    json!({
        "format": MINER_PROPOSAL_FORMAT,
        "version": MINER_PROPOSAL_VERSION,
        "minerId": VEIN_MINER_ID,
        "minerVersion": env!("CARGO_PKG_VERSION"),
        "baseRevision": base_revision,
        "newCursor": new_cursor,
        "records": records,
        "sourceBlobs": [],
        "diagnostics": [{
            "level": "info",
            "code": diag_code,
            "message": diag_message,
            "workUnits": work_units,
        }],
    })
}

fn build_epistemic_records(
    input: &MnemeEpistemicInput<'_>,
    pin_base_rev: Option<&str>,
) -> (Vec<Value>, BTreeSet<String>) {
    let ctx = RecordContext::new(
        input.scope_class,
        input.scope_local,
        input.recorded_at_ns,
        input.recorded_order,
    );
    let mut entity_records = Vec::new();
    let mut epistemic_records = Vec::new();
    let mut emitted_entities = BTreeSet::new();
    let mut emitted_relations = BTreeSet::new();
    let mut cursor_fingerprints = BTreeSet::new();

    let mut ensure_site =
        |repo: &str, path: &str, symbol: &str, line: usize, hash: &str| -> String {
            let ext = site_code_unit_ext_id(repo, path, symbol, hash);
            let rid = scoped_entity_record_id(pin_base_rev, &ext);
            if emitted_entities.insert(ext.clone()) {
                let rev = match pin_base_rev {
                    Some(base_rev) => stable_id(&format!("rev:miner:{base_rev}:{ext}:v1")),
                    None => stable_id(&format!("rev:{ext}:v1")),
                };
                let label = format!("{repo}/{path}::{symbol} (L{line})");
                let mut props = vec![
                    ("blake3", st(hash)),
                    ("external-id", st(&ext)),
                    ("line", int(line as u64)),
                    ("path", st(path)),
                    ("repo", st(repo)),
                    ("symbol", st(symbol)),
                ];
                if let Some(base_rev) = pin_base_rev {
                    props.push(("base-revision", st(base_rev)));
                }
                entity_records.push(ctx.record(
                    "entity",
                    &rid,
                    &rev,
                    dict(vec![
                        ("entity-type", sym("code_unit")),
                        ("label", st(&label)),
                        ("properties", dict(props)),
                    ]),
                ));
            }
            rid
        };

    let push_rel = |epistemic_records: &mut Vec<Value>,
                    epistemic_kind: &str,
                    relation_type: &str,
                    from_rid: &str,
                    to_rid: &str,
                    rev_seed: &str,
                    mut properties: Vec<(&str, Value)>| {
        if let Some(base_rev) = pin_base_rev {
            properties.push(("base-revision", st(base_rev)));
        }
        let rid = scoped_relation_record_id(pin_base_rev, relation_type, from_rid, to_rid);
        let rev = match pin_base_rev {
            Some(base_rev) => stable_id(&format!("miner:{base_rev}:{rev_seed}")),
            None => stable_id(rev_seed),
        };
        properties.push(("epistemic-kind", sym(epistemic_kind)));
        epistemic_records.push(ctx.record(
            "relation",
            &rid,
            &rev,
            dict(vec![
                ("from", local_ref(from_rid)),
                ("properties", dict(properties)),
                ("relation-type", sym(relation_type)),
                ("to", local_ref(to_rid)),
            ]),
        ));
    };

    // 1. `algorithmically_equivalent` assertions from `AlgoEquivalenceMatch`.
    for m in input.algo_matches {
        let algo_hash = blake3::hash(m.canonical_ir.as_bytes()).to_hex().to_string();
        let sig_key = algo_signature_key(m, &algo_hash);
        let l_rid = ensure_site(
            &m.left_repo,
            &m.left_path,
            &m.left_symbol,
            m.left_line,
            &algo_hash,
        );
        let r_rid = ensure_site(
            &m.right_repo,
            &m.right_path,
            &m.right_symbol,
            m.right_line,
            &algo_hash,
        );
        let rel_key = relation_lifecycle_id(ALGORITHMICALLY_EQUIVALENT, &l_rid, &r_rid);
        if emitted_relations.insert(rel_key) {
            cursor_fingerprints.insert(format!(
                "algo:{}:{}:{}<>{}:{}:{}:{algo_hash}",
                m.left_repo, m.left_path, m.left_symbol, m.right_repo, m.right_path, m.right_symbol
            ));
            let lean_verified = input.lean_verified || m.lean_proof.is_some();
            let mut props = vec![
                ("algo-hash", st(&algo_hash)),
                ("has-lean-proof", boolean(m.lean_proof.is_some())),
                ("lean-verified", boolean(lean_verified)),
                ("signature-key", st(&sig_key)),
                ("syntactic-match", boolean(m.syntactic_match)),
            ];
            push_optional_evidence_props(
                &mut props,
                input.kamacite_receipt_blake3,
                input.compiler_lab_audit_blake3,
                input.lean_version,
            );
            push_rel(
                &mut epistemic_records,
                "assertion",
                ALGORITHMICALLY_EQUIVALENT,
                &l_rid,
                &r_rid,
                &format!("rev:epistemic:{ALGORITHMICALLY_EQUIVALENT}:{l_rid}:{r_rid}:{algo_hash}"),
                props,
            );
        }
    }

    // 2. `strictly_weaker_than` / `incomparable_with` from `SemanticDriftFinding`.
    for f in input.semantic_drift {
        let rel_type = match f.relation {
            DriftRelation::StrictlyWeaker => STRICTLY_WEAKER_THAN,
            DriftRelation::StrictlyStronger => STRICTLY_STRONGER_THAN,
            DriftRelation::Incomparable => INCOMPARABLE_WITH,
            DriftRelation::ProvenEquivalent => ALGORITHMICALLY_EQUIVALENT,
        };
        let verified_hc = f.high_confidence
            && (f.counterexample.is_some()
                || f.full_input_witness.is_some()
                || f.relation == DriftRelation::ProvenEquivalent);
        let epistemic_kind = if verified_hc {
            "assertion"
        } else {
            "hypothesis"
        };
        let mut drift_rids = Vec::new();
        for site in &f.drift_sites {
            let h = drift_site_hash(site, &f.drift_algo_hash);
            drift_rids.push(ensure_site(
                &site.repo,
                &site.path,
                &site.symbol,
                site.line,
                &h,
            ));
        }
        let mut canon_rids = Vec::new();
        for site in &f.canonical_sites {
            let h = drift_site_hash(site, &f.canonical_algo_hash);
            canon_rids.push(ensure_site(
                &site.repo,
                &site.path,
                &site.symbol,
                site.line,
                &h,
            ));
        }
        for d_rid in &drift_rids {
            for c_rid in &canon_rids {
                let rel_key = relation_lifecycle_id(rel_type, d_rid, c_rid);
                if emitted_relations.insert(rel_key) {
                    cursor_fingerprints.insert(format!(
                        "drift:{rel_type}:{}:{}:{}",
                        f.drift_algo_hash, f.canonical_algo_hash, f.signature_key
                    ));
                    let mut props = vec![
                        ("canonical-algo-hash", st(&f.canonical_algo_hash)),
                        ("drift-algo-hash", st(&f.drift_algo_hash)),
                        ("high-confidence", boolean(f.high_confidence)),
                        ("signature-key", st(&f.signature_key)),
                        (
                            "token-similarity",
                            st(&format!("{:.3}", f.token_similarity)),
                        ),
                    ];
                    if let Some(cex) = f.counterexample.as_deref() {
                        props.push(("counterexample", st(cex)));
                    }
                    if let Some(witness) = f.full_input_witness.as_deref() {
                        props.push(("full-input-witness", st(witness)));
                    }
                    push_optional_evidence_props(
                        &mut props,
                        input.kamacite_receipt_blake3,
                        input.compiler_lab_audit_blake3,
                        input.lean_version,
                    );
                    push_rel(
                        &mut epistemic_records,
                        epistemic_kind,
                        rel_type,
                        d_rid,
                        c_rid,
                        &format!(
                            "rev:epistemic:{rel_type}:{d_rid}:{c_rid}:{}",
                            f.drift_algo_hash
                        ),
                        props,
                    );
                }
            }
        }
    }

    // 3. `rust_nickel_equivalent` / `nickel_weaker_than` from `RustNickelDriftFinding`.
    for f in input.rust_nickel_drift {
        let rust_hash = blake3::hash(f.rust_ir.as_bytes()).to_hex().to_string();
        let nickel_hash = blake3::hash(f.nickel_ir.as_bytes()).to_hex().to_string();
        let rust_rid = ensure_site(
            &f.rust_site.repo,
            &f.rust_site.path,
            &f.rust_site.symbol,
            f.rust_site.line,
            &rust_hash,
        );
        let nickel_rid = ensure_site(
            &f.nickel_site.repo,
            &f.nickel_site.path,
            &f.nickel_site.symbol,
            f.nickel_site.line,
            &nickel_hash,
        );
        let (rel_type, from_rid, to_rid) = match f.relation {
            DriftRelation::ProvenEquivalent => (RUST_NICKEL_EQUIVALENT, &rust_rid, &nickel_rid),
            DriftRelation::StrictlyWeaker => (NICKEL_WEAKER_THAN, &nickel_rid, &rust_rid),
            DriftRelation::StrictlyStronger => (RUST_WEAKER_THAN, &rust_rid, &nickel_rid),
            DriftRelation::Incomparable => (INCOMPARABLE_WITH, &rust_rid, &nickel_rid),
        };
        let epistemic_kind = if f.relation == DriftRelation::ProvenEquivalent || f.high_confidence {
            "assertion"
        } else {
            "hypothesis"
        };
        let rel_key = relation_lifecycle_id(rel_type, from_rid, to_rid);
        if emitted_relations.insert(rel_key) {
            cursor_fingerprints.insert(format!(
                "rn:{rel_type}:{rust_hash}:{nickel_hash}:{}",
                f.signature_key
            ));
            let mut props = vec![
                ("high-confidence", boolean(f.high_confidence)),
                ("nickel-ir", st(&f.nickel_ir)),
                ("rust-ir", st(&f.rust_ir)),
                ("signature-key", st(&f.signature_key)),
            ];
            if let Some(cex) = f.counterexample.as_deref() {
                props.push(("counterexample", st(cex)));
            }
            if let Some(witness) = f.full_input_witness.as_deref() {
                props.push(("full-input-witness", st(witness)));
            }
            push_optional_evidence_props(
                &mut props,
                input.kamacite_receipt_blake3,
                input.compiler_lab_audit_blake3,
                input.lean_version,
            );
            push_rel(
                &mut epistemic_records,
                epistemic_kind,
                rel_type,
                from_rid,
                to_rid,
                &format!("rev:epistemic:{rel_type}:{from_rid}:{to_rid}:{rust_hash}:{nickel_hash}"),
                props,
            );
        }
    }

    // 4. `canonical_primitive` entities from `FleetLeafIndex`.
    if let Some(fleet) = input.fleet_index {
        let mut sorted_entries: Vec<&FleetLeafEntry> = fleet.entries.iter().collect();
        sorted_entries.sort_by(|a, b| {
            (&a.crate_name, &a.qualified_path, &a.ast_hash).cmp(&(
                &b.crate_name,
                &b.qualified_path,
                &b.ast_hash,
            ))
        });
        for entry in sorted_entries {
            let ext = format!(
                "canonical-primitive:{}:{}",
                entry.crate_name, entry.qualified_path
            );
            if emitted_entities.insert(ext.clone()) {
                cursor_fingerprints.insert(format!("{ext}:{}", entry.ast_hash));
                let rid = scoped_entity_record_id(pin_base_rev, &ext);
                let rev = match pin_base_rev {
                    Some(base_rev) => {
                        stable_id(&format!("rev:miner:{base_rev}:{ext}:{}:v1", entry.ast_hash))
                    }
                    None => stable_id(&format!("rev:{ext}:{}:v1", entry.ast_hash)),
                };
                let kamacite_seed = format!(
                    "kamacite:fn:{}:{}:{}",
                    entry.crate_name, entry.qualified_path, entry.ast_hash
                );
                let kamacite_addr = blake3::hash(kamacite_seed.as_bytes()).to_hex().to_string();
                let summary = format!(
                    "{}::{} — {} ({}/{}:L{}-L{})",
                    entry.crate_name,
                    entry.qualified_path,
                    entry.signature,
                    entry.repo,
                    entry.source_path,
                    entry.start_line,
                    entry.end_line
                );
                let label = format!("{}::{}", entry.crate_name, entry.qualified_path);
                let mut cp_props = vec![
                    ("blake3", st(&entry.ast_hash)),
                    ("crate-name", st(&entry.crate_name)),
                    ("epistemic-kind", sym("observation")),
                    ("external-id", st(&ext)),
                    ("fn-name", st(&entry.fn_name)),
                    ("kamacite-function-address", st(&kamacite_addr)),
                    ("kamacite-function-address-seed", st(&kamacite_seed)),
                    ("literal-blind-blake3", st(&entry.literal_blind_hash)),
                    ("package-name", st(&entry.package_name)),
                    ("qualified-path", st(&entry.qualified_path)),
                    ("repo", st(&entry.repo)),
                    ("signature", st(&entry.signature)),
                    ("source-path", st(&entry.source_path)),
                    ("summary", st(&summary)),
                    ("symbol", st(&entry.qualified_path)),
                ];
                if let Some(base_rev) = pin_base_rev {
                    cp_props.push(("base-revision", st(base_rev)));
                }
                entity_records.push(ctx.record(
                    "entity",
                    &rid,
                    &rev,
                    dict(vec![
                        ("entity-type", sym(CANONICAL_PRIMITIVE)),
                        ("label", st(&label)),
                        ("properties", dict(cp_props)),
                    ]),
                ));

                let obs_rid = match pin_base_rev {
                    Some(base_rev) => stable_id(&format!(
                        "miner:{base_rev}:obs:fleet-index:{rid}:{}",
                        entry.ast_hash
                    )),
                    None => stable_id(&format!("obs:fleet-index:{rid}:{}", entry.ast_hash)),
                };
                let obs_rev = match pin_base_rev {
                    Some(base_rev) => stable_id(&format!("rev:miner:{base_rev}:obs:{obs_rid}:v1")),
                    None => stable_id(&format!("rev:obs:{obs_rid}:v1")),
                };
                let obs_label = format!(
                    "observed primitive {}::{}",
                    entry.crate_name, entry.qualified_path
                );
                let mut obs_props = vec![
                    ("blake3", st(&entry.ast_hash)),
                    ("crate-name", st(&entry.crate_name)),
                    ("epistemic-kind", sym("observation")),
                    ("external-id", st(&ext)),
                    ("signature", st(&entry.signature)),
                    ("subject-record-id", st(&rid)),
                ];
                if let Some(base_rev) = pin_base_rev {
                    obs_props.push(("base-revision", st(base_rev)));
                }
                epistemic_records.push(ctx.record(
                    "entity",
                    &obs_rid,
                    &obs_rev,
                    dict(vec![
                        ("entity-type", sym("fleet_primitive_observation")),
                        ("label", st(&obs_label)),
                        ("properties", dict(obs_props)),
                    ]),
                ));
            }
        }
    }

    // 5. `consolidation_outcome` records carrying Kamacite receipt & compiler-lab audit BLAKE3.
    for (idx, outcome) in input.consolidation_outcomes.iter().enumerate() {
        let kamacite_hash = outcome
            .kamacite_receipt_blake3
            .as_deref()
            .or(input.kamacite_receipt_blake3);
        let clab_hash = outcome
            .compiler_lab_audit_blake3
            .as_deref()
            .or(input.compiler_lab_audit_blake3);
        let lean_ver = outcome.lean_version.as_deref().or(input.lean_version);
        cursor_fingerprints.insert(format!(
            "outcome:{}:{}:{}:{}:{}",
            outcome.shared_crate_name,
            outcome.applied,
            outcome.consolidated_classes,
            outcome.lean_verified_members,
            outcome.rewritten_functions
        ));
        let rid = match pin_base_rev {
            Some(base_rev) => stable_id(&format!(
                "miner:{base_rev}:outcome:{CONSOLIDATION_OUTCOME}:{}:{}:{idx}",
                outcome.shared_crate_name, input.idempotency_key
            )),
            None => stable_id(&format!(
                "outcome:{CONSOLIDATION_OUTCOME}:{}:{}:{idx}",
                outcome.shared_crate_name, input.idempotency_key
            )),
        };
        let rev = match pin_base_rev {
            Some(base_rev) => stable_id(&format!(
                "rev:miner:{base_rev}:outcome:{rid}:{}",
                outcome.applied
            )),
            None => stable_id(&format!(
                "rev:outcome:{rid}:{}:{}",
                input.base_revision, outcome.applied
            )),
        };
        let label = format!(
            "consolidation `{}` ({} classes, {} Lean-verified, {} rewritten)",
            outcome.shared_crate_name,
            outcome.consolidated_classes,
            outcome.lean_verified_members,
            outcome.rewritten_functions
        );
        let mut props = vec![
            (
                "adopted-drift-functions",
                int(outcome.adopted_drift_functions as u64),
            ),
            ("applied", boolean(outcome.applied)),
            (
                "consolidated-classes",
                int(outcome.consolidated_classes as u64),
            ),
            ("epistemic-kind", sym("outcome")),
            (
                "lean-verified-members",
                int(outcome.lean_verified_members as u64),
            ),
            (
                "rewritten-functions",
                int(outcome.rewritten_functions as u64),
            ),
            ("shared-crate-name", st(&outcome.shared_crate_name)),
        ];
        if let Some(base_rev) = pin_base_rev {
            props.push(("base-revision", st(base_rev)));
        }
        if let Some(cert_path) = outcome.proof_cert_path.as_deref() {
            props.push(("proof-cert-path", st(cert_path)));
        }
        push_optional_evidence_props(&mut props, kamacite_hash, clab_hash, lean_ver);
        epistemic_records.push(ctx.record(
            "entity",
            &rid,
            &rev,
            dict(vec![
                ("entity-type", sym(CONSOLIDATION_OUTCOME)),
                ("label", st(&label)),
                ("properties", dict(props)),
            ]),
        ));
    }

    let mut records = entity_records;
    records.extend(epistemic_records);
    cursor_fingerprints.extend(emitted_entities);
    (records, cursor_fingerprints)
}

/// Build a native `mneme.miner-proposal.v1` JSON document from epistemic findings
/// (algorithmic equivalence, semantic drift, Rust ↔ Nickel drift, `FleetLeafIndex`, and
/// consolidation outcomes), suitable for direct atomic ingestion via `mneme miner run`.
///
/// Every record is emitted as a non-destructive addition (`predecessor: none`) with
/// revision-pinned record IDs so repeated runs over overlapping repos into the same vault
/// never collide with `invalid-predecessor`, while preserving canonical `external-id`,
/// `base-revision`, `full-input-witness`, `kamacite-receipt-blake3`, and
/// `compiler-lab-audit-blake3` provenance in record properties.
pub fn build_miner_proposal_v1(input: &MnemeEpistemicInput<'_>) -> Value {
    let base_rev = normalize_miner_base_revision(input.base_revision);
    let (records, fingerprints) = build_epistemic_records(input, Some(base_rev));
    let new_cursor = miner_cursor_from_fingerprints(&fingerprints);
    let message = format!(
        "mined {} epistemic record(s) (algo={}, drift={}, rust_nickel={}, outcomes={})",
        records.len(),
        input.algo_matches.len(),
        input.semantic_drift.len(),
        input.rust_nickel_drift.len(),
        input.consolidation_outcomes.len()
    );
    miner_proposal_document(
        base_rev,
        &new_cursor,
        records,
        "vein.miner.epistemic",
        &message,
    )
}

/// Inputs to [`build_report_miner_proposal_v1`] for emitting default-scan seams,
/// clusters, and structural type clusters as `mneme.miner-proposal.v1`.
#[derive(Debug, Clone, Copy)]
pub struct MnemeReportMinerInput<'a> {
    pub report: &'a AnalysisReport,
    pub base_revision: &'a str,
    pub scope_class: &'a str,
    pub scope_local: &'a str,
    pub recorded_at_ns: u64,
    pub recorded_order: u64,
}

/// Build a native `mneme.miner-proposal.v1` JSON document from a default-scan
/// [`AnalysisReport`] (code units, seam clusters, structural type clusters, and strictly
/// `proposed` relations), with revision-pinned record IDs and `predecessor: none`.
pub fn build_report_miner_proposal_v1(input: &MnemeReportMinerInput<'_>) -> Value {
    let base_rev = normalize_miner_base_revision(input.base_revision);
    let report = input.report;
    let ctx = RecordContext::new(
        input.scope_class,
        input.scope_local,
        input.recorded_at_ns,
        input.recorded_order,
    );

    let mut unit_records = Vec::new();
    let mut emitted_units = BTreeSet::new();
    let mut fingerprints = BTreeSet::new();

    let mut ensure_unit = |u: &CodeUnitRef| -> String {
        let ext = unit_ext_id(u);
        let rid = scoped_entity_record_id(Some(base_rev), &ext);
        if emitted_units.insert(ext.clone()) {
            let rev = stable_id(&format!("rev:miner:{base_rev}:{ext}:v1"));
            let label = format!(
                "{}/{}::{} (L{}-L{})",
                u.repo, u.path, u.symbol, u.start_line, u.end_line
            );
            unit_records.push(ctx.record(
                "entity",
                &rid,
                &rev,
                dict(vec![
                    ("entity-type", sym("code_unit")),
                    ("label", st(&label)),
                    (
                        "properties",
                        dict(vec![
                            ("base-revision", st(base_rev)),
                            ("blake3", st(&u.blake3)),
                            ("external-id", st(&ext)),
                            ("path", st(&u.path)),
                            ("repo", st(&u.repo)),
                            ("symbol", st(&u.symbol)),
                        ]),
                    ),
                ]),
            ));
        }
        rid
    };

    let mut emitted_relations = BTreeSet::new();
    let mut relation_records = Vec::new();

    for m in &report.matches {
        let l_rid = ensure_unit(&m.left);
        let r_rid = ensure_unit(&m.right);
        let rel_key = relation_lifecycle_id(SIMILAR_STRUCTURE, &l_rid, &r_rid);
        if emitted_relations.insert(rel_key) {
            fingerprints.insert(format!(
                "sim:{}:{}",
                unit_ext_id(&m.left),
                unit_ext_id(&m.right)
            ));
            let rid = scoped_relation_record_id(Some(base_rev), SIMILAR_STRUCTURE, &l_rid, &r_rid);
            let rev = stable_id(&format!(
                "rev:miner:{base_rev}:rel:{SIMILAR_STRUCTURE}:{l_rid}:{r_rid}:v1"
            ));
            relation_records.push(ctx.record(
                "relation",
                &rid,
                &rev,
                dict(vec![
                    ("from", local_ref(&l_rid)),
                    (
                        "properties",
                        dict(vec![
                            ("base-revision", st(base_rev)),
                            ("containment", st(&format!("{:.3}", m.containment))),
                            ("exact-kind", sym(exact_kind_str(m.exact_ast_match))),
                            ("jaccard", st(&format!("{:.3}", m.jaccard))),
                            ("status", sym("proposed")),
                        ]),
                    ),
                    ("relation-type", sym(SIMILAR_STRUCTURE)),
                    ("to", local_ref(&r_rid)),
                ]),
            ));
        }
    }

    let mut cluster_records = Vec::new();
    for c in &report.clusters {
        let ext = format!("seam-cluster:{}", c.id);
        let cluster_rid = scoped_entity_record_id(Some(base_rev), &ext);
        let rev = stable_id(&format!("rev:miner:{base_rev}:{ext}:{}:v1", c.member_count));
        let symbol = c.members.first().map_or("", |m| m.symbol.as_str());
        let label = format!(
            "seam {} `{symbol}` ({} members, {} repos)",
            c.id, c.member_count, c.repo_count
        );
        fingerprints.insert(ext.clone());
        cluster_records.push(ctx.record(
            "entity",
            &cluster_rid,
            &rev,
            dict(vec![
                ("entity-type", sym("seam_cluster")),
                ("label", st(&label)),
                (
                    "properties",
                    dict(vec![
                        ("base-revision", st(base_rev)),
                        ("canonical-hash", st(&c.id)),
                        ("category", sym(seam_category_str(c.category))),
                        ("crate-count", int(c.crate_count as u64)),
                        ("duplicated-lines", int(c.duplicated_lines as u64)),
                        ("exact-kind", sym(exact_kind_str(c.exact_kind))),
                        ("external-id", st(&ext)),
                        ("kind", sym(unit_kind_label(c.kind))),
                        ("member-count", int(c.member_count as u64)),
                        ("repo-count", int(c.repo_count as u64)),
                        ("roi-score", st(&format!("{:.3}", c.roi_score))),
                    ]),
                ),
            ]),
        ));
        for member in &c.members {
            let unit_rid = ensure_unit(member);
            if emitted_relations.insert(relation_lifecycle_id(MEMBER_OF, &unit_rid, &cluster_rid)) {
                let rid =
                    scoped_relation_record_id(Some(base_rev), MEMBER_OF, &unit_rid, &cluster_rid);
                let rel_rev = stable_id(&format!(
                    "rev:miner:{base_rev}:rel:{MEMBER_OF}:{unit_rid}:{cluster_rid}:v1"
                ));
                relation_records.push(ctx.record(
                    "relation",
                    &rid,
                    &rel_rev,
                    dict(vec![
                        ("from", local_ref(&unit_rid)),
                        (
                            "properties",
                            dict(vec![
                                ("base-revision", st(base_rev)),
                                ("status", sym("proposed")),
                            ]),
                        ),
                        ("relation-type", sym(MEMBER_OF)),
                        ("to", local_ref(&cluster_rid)),
                    ]),
                ));
            }
        }
    }

    for tc in &report.structural_type_clusters {
        let short = tc.shape_blake3.get(..16).unwrap_or(&tc.shape_blake3);
        let lang = language_str(tc.language);
        let kind = type_kind_label(tc.kind);
        let ext = format!("type-shape-cluster:{lang}:{kind}:{short}");
        let cluster_rid = scoped_entity_record_id(Some(base_rev), &ext);
        let rev = stable_id(&format!(
            "rev:miner:{base_rev}:{ext}:{}:v1",
            tc.member_count
        ));
        let sample = tc.members.first().map_or("", |m| m.name.as_str());
        let label = format!(
            "platonic {kind} `{sample}` ({} members, {} repos)",
            tc.member_count, tc.repo_count
        );
        fingerprints.insert(ext.clone());
        cluster_records.push(ctx.record(
            "entity",
            &cluster_rid,
            &rev,
            dict(vec![
                ("entity-type", sym("type_shape_cluster")),
                ("label", st(&label)),
                (
                    "properties",
                    dict(vec![
                        ("base-revision", st(base_rev)),
                        ("canonical-signature", st(&tc.canonical_signature)),
                        ("external-id", st(&ext)),
                        ("kind", sym(kind)),
                        ("language", sym(lang)),
                        ("member-count", int(tc.member_count as u64)),
                        ("repo-count", int(tc.repo_count as u64)),
                        ("shape-blake3", st(&tc.shape_blake3)),
                    ]),
                ),
            ]),
        ));
        for member in &tc.members {
            let member_ext = type_unit_ext_id(member, &tc.shape_blake3);
            let unit_rid = scoped_entity_record_id(Some(base_rev), &member_ext);
            if emitted_units.insert(member_ext.clone()) {
                fingerprints.insert(member_ext.clone());
                let member_rev = stable_id(&format!("rev:miner:{base_rev}:{member_ext}:v1"));
                let member_label = format!(
                    "{}/{}::{} ({kind} L{})",
                    member.repo, member.path, member.name, member.line
                );
                unit_records.push(ctx.record(
                    "entity",
                    &unit_rid,
                    &member_rev,
                    dict(vec![
                        ("entity-type", sym("type_unit")),
                        ("label", st(&member_label)),
                        (
                            "properties",
                            dict(vec![
                                ("base-revision", st(base_rev)),
                                ("external-id", st(&member_ext)),
                                ("kind", sym(kind)),
                                ("language", sym(lang)),
                                ("line", int(member.line as u64)),
                                ("name", st(&member.name)),
                                ("path", st(&member.path)),
                                ("repo", st(&member.repo)),
                                ("shape-blake3", st(&tc.shape_blake3)),
                            ]),
                        ),
                    ]),
                ));
            }
            if emitted_relations.insert(relation_lifecycle_id(
                ISOMORPHIC_TYPE_SHAPE,
                &unit_rid,
                &cluster_rid,
            )) {
                let rid = scoped_relation_record_id(
                    Some(base_rev),
                    ISOMORPHIC_TYPE_SHAPE,
                    &unit_rid,
                    &cluster_rid,
                );
                let rel_rev = stable_id(&format!(
                    "rev:miner:{base_rev}:rel:{ISOMORPHIC_TYPE_SHAPE}:{unit_rid}:{cluster_rid}:v1"
                ));
                relation_records.push(ctx.record(
                    "relation",
                    &rid,
                    &rel_rev,
                    dict(vec![
                        ("from", local_ref(&unit_rid)),
                        (
                            "properties",
                            dict(vec![
                                ("base-revision", st(base_rev)),
                                ("shape-blake3", st(&tc.shape_blake3)),
                                ("status", sym("proposed")),
                            ]),
                        ),
                        ("relation-type", sym(ISOMORPHIC_TYPE_SHAPE)),
                        ("to", local_ref(&cluster_rid)),
                    ]),
                ));
            }
        }
    }

    let mut records = unit_records;
    records.extend(cluster_records);
    records.extend(relation_records);
    fingerprints.extend(emitted_units);
    let new_cursor = miner_cursor_from_fingerprints(&fingerprints);
    let message = format!(
        "mined {} seam record(s) (matches={}, clusters={}, type_clusters={})",
        records.len(),
        report.matches.len(),
        report.clusters.len(),
        report.structural_type_clusters.len()
    );
    miner_proposal_document(base_rev, &new_cursor, records, "vein.miner.scan", &message)
}

// ---------------------------------------------------------------------------
// Wave 39: Transitive Cross-Repo Datalog Closure & Evidence-Ancestry Invalidation
// ---------------------------------------------------------------------------

/// Bounded Datalog rules for Mneme cross-repo transitive equivalence, transitive drift
/// propagation, and evidence-ancestry proof staleness invalidation.
pub const MNEME_VEIN_DATALOG_RULES: &str = r#"% Bounded Datalog rules for vein <-> mneme epistemic graph closure.
equiv(A, B) :- algorithmically_equivalent(A, B).
equiv(A, B) :- rust_nickel_equivalent(A, B).
equiv(B, A) :- equiv(A, B).
equiv(A, C) :- equiv(A, B), equiv(B, C).

strictly_weaker(A, B) :- strictly_weaker_than(A, B).
strictly_weaker(A, B) :- nickel_weaker_than(A, B).

transitively_weaker(A, C) :- equiv(A, B), strictly_weaker(B, C).
transitively_weaker(A, D) :- equiv(A, B), strictly_weaker(B, C), validates(C, D).
transitively_weaker(A, D) :- strictly_weaker(A, C), validates(C, D).

stale_assertion(P) :- proof_depends_on(P, E), invalidated_entity(E).
stale_assertion(P) :- proof_lean_version(P, V), current_lean_version(C), V != C.
"#;

const MAX_EQUIV_CLOSURE_HOPS: usize = 8;
const MAX_VALIDATES_CLOSURE_HOPS: usize = 4;

/// Relation kind participating in cross-repo transitive drift Datalog closure.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
#[serde(rename_all = "snake_case")]
pub enum MnemeRelationKind {
    AlgorithmicallyEquivalent,
    RustNickelEquivalent,
    StrictlyWeakerThan,
    NickelWeakerThan,
    Validates,
}

/// One ground relation fact in the Mneme fleet epistemic graph.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct MnemeRelationFact {
    pub kind: MnemeRelationKind,
    pub from_entity: String,
    pub to_entity: String,
    pub repo: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub evidence_blake3: Option<String>,
}

/// Deterministic multi-hop transitive drift derivation produced by
/// [`infer_transitive_fleet_drift`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct TransitiveDriftDerivation {
    pub weaker_entity: String,
    pub target_entity: String,
    pub derivation_chain: Vec<MnemeRelationFact>,
    pub repos_spanned: BTreeSet<String>,
}

/// Deterministically infer bounded multi-hop cross-repo transitive drift derivations from
/// Mneme relation facts, returning each derived `(weaker_entity, target_entity)` pair with
/// its full derivation chain and spanned repositories.
pub fn infer_transitive_fleet_drift(facts: &[MnemeRelationFact]) -> Vec<TransitiveDriftDerivation> {
    let mut sorted_facts: Vec<MnemeRelationFact> = facts.to_vec();
    sorted_facts.sort();
    sorted_facts.dedup();

    let mut equiv_adj: BTreeMap<String, Vec<(String, MnemeRelationFact)>> = BTreeMap::new();
    let mut validates_adj: BTreeMap<String, Vec<(String, MnemeRelationFact)>> = BTreeMap::new();
    let mut weaker_facts: Vec<MnemeRelationFact> = Vec::new();
    let mut all_nodes: BTreeSet<String> = BTreeSet::new();

    for fact in &sorted_facts {
        all_nodes.insert(fact.from_entity.clone());
        all_nodes.insert(fact.to_entity.clone());
        match fact.kind {
            MnemeRelationKind::AlgorithmicallyEquivalent
            | MnemeRelationKind::RustNickelEquivalent => {
                equiv_adj
                    .entry(fact.from_entity.clone())
                    .or_default()
                    .push((fact.to_entity.clone(), fact.clone()));
                equiv_adj
                    .entry(fact.to_entity.clone())
                    .or_default()
                    .push((fact.from_entity.clone(), fact.clone()));
            }
            MnemeRelationKind::StrictlyWeakerThan | MnemeRelationKind::NickelWeakerThan => {
                weaker_facts.push(fact.clone());
            }
            MnemeRelationKind::Validates => {
                validates_adj
                    .entry(fact.from_entity.clone())
                    .or_default()
                    .push((fact.to_entity.clone(), fact.clone()));
            }
        }
    }

    // Bounded BFS for shortest equivalence paths `A ->* B`.
    let mut equiv_paths: BTreeMap<(String, String), Vec<MnemeRelationFact>> = BTreeMap::new();
    for start in &all_nodes {
        let mut visited: BTreeSet<String> = BTreeSet::new();
        visited.insert(start.clone());
        equiv_paths.insert((start.clone(), start.clone()), Vec::new());
        let mut queue: VecDeque<(String, Vec<MnemeRelationFact>)> = VecDeque::new();
        queue.push_back((start.clone(), Vec::new()));
        while let Some((curr, path)) = queue.pop_front() {
            if path.len() >= MAX_EQUIV_CLOSURE_HOPS {
                continue;
            }
            if let Some(neighbors) = equiv_adj.get(&curr) {
                for (next, edge) in neighbors {
                    if visited.insert(next.clone()) {
                        let mut next_path = path.clone();
                        next_path.push(edge.clone());
                        equiv_paths.insert((start.clone(), next.clone()), next_path.clone());
                        queue.push_back((next.clone(), next_path));
                    }
                }
            }
        }
    }

    // Bounded BFS for `validates` reachability `C ->+ D`.
    let mut validates_paths: BTreeMap<String, Vec<(String, Vec<MnemeRelationFact>)>> =
        BTreeMap::new();
    for start in validates_adj.keys() {
        let mut visited: BTreeSet<String> = BTreeSet::new();
        visited.insert(start.clone());
        let mut reached = Vec::new();
        let mut queue: VecDeque<(String, Vec<MnemeRelationFact>)> = VecDeque::new();
        queue.push_back((start.clone(), Vec::new()));
        while let Some((curr, path)) = queue.pop_front() {
            if path.len() >= MAX_VALIDATES_CLOSURE_HOPS {
                continue;
            }
            if let Some(neighbors) = validates_adj.get(&curr) {
                for (next, edge) in neighbors {
                    if visited.insert(next.clone()) {
                        let mut next_path = path.clone();
                        next_path.push(edge.clone());
                        reached.push((next.clone(), next_path.clone()));
                        queue.push_back((next.clone(), next_path));
                    }
                }
            }
        }
        validates_paths.insert(start.clone(), reached);
    }

    let mut derived: BTreeMap<(String, String), TransitiveDriftDerivation> = BTreeMap::new();
    let mut record_derivation = |weaker: String, target: String, chain: Vec<MnemeRelationFact>| {
        if weaker == target || chain.len() < 2 {
            return;
        }
        let repos_spanned: BTreeSet<String> = chain
            .iter()
            .filter(|f| !f.repo.is_empty())
            .map(|f| f.repo.clone())
            .collect();
        let candidate = TransitiveDriftDerivation {
            weaker_entity: weaker.clone(),
            target_entity: target.clone(),
            derivation_chain: chain,
            repos_spanned,
        };
        let key = (weaker, target);
        match derived.get(&key) {
            Some(existing)
                if existing.derivation_chain.len() < candidate.derivation_chain.len()
                    || (existing.derivation_chain.len() == candidate.derivation_chain.len()
                        && existing.derivation_chain <= candidate.derivation_chain) => {}
            _ => {
                derived.insert(key, candidate);
            }
        }
    };

    for wf in &weaker_facts {
        for ((a, b), eq_chain) in &equiv_paths {
            if b != &wf.from_entity {
                continue;
            }
            // Rule 1: equiv(A, B) [>=1 hop] ∧ strictly_weaker(B, C) => transitively_weaker(A, C)
            if !eq_chain.is_empty() {
                let mut chain = eq_chain.clone();
                chain.push(wf.clone());
                record_derivation(a.clone(), wf.to_entity.clone(), chain);
            }
            // Rule 2: equiv*(A, B) ∧ strictly_weaker(B, C) ∧ validates+(C, D) => transitively_weaker(A, D)
            if let Some(val_targets) = validates_paths.get(&wf.to_entity) {
                for (d, val_chain) in val_targets {
                    let mut chain = eq_chain.clone();
                    chain.push(wf.clone());
                    chain.extend(val_chain.iter().cloned());
                    record_derivation(a.clone(), d.clone(), chain);
                }
            }
        }
    }

    derived.into_values().collect()
}

/// Epistemic proof assertion metadata used for evidence-ancestry staleness checks.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct MnemeProofAssertion {
    pub assertion_id: String,
    pub depends_on_entities: BTreeSet<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean_version: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kamacite_receipt_blake3: Option<String>,
}

/// Return deterministically sorted assertion IDs whose proof evidence is stale because
/// either an upstream entity changed (`invalidated_entities`) or the Lean 4 toolchain
/// version upgraded (`current_lean_version`).
pub fn find_stale_proof_assertions(
    assertions: &[MnemeProofAssertion],
    invalidated_entities: &BTreeSet<String>,
    current_lean_version: Option<&str>,
) -> Vec<String> {
    let cur_lean = current_lean_version
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let mut stale = BTreeSet::new();
    for assertion in assertions {
        let entity_invalidated = assertion
            .depends_on_entities
            .iter()
            .any(|e| invalidated_entities.contains(e));
        let lean_mismatched = match (cur_lean, assertion.lean_version.as_deref()) {
            (Some(cur), Some(recorded)) => recorded.trim() != cur,
            _ => false,
        };
        if entity_invalidated || lean_mismatched {
            stale.insert(assertion.assertion_id.clone());
        }
    }
    stale.into_iter().collect()
}

// ---------------------------------------------------------------------------
// Wave 39: Bidirectional Feedback (`--mneme-decisions`)
// ---------------------------------------------------------------------------

fn default_decision_status() -> String {
    "rejected".to_owned()
}

/// One human decision entry loaded from `--mneme-decisions <PATH>`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct MnemeDecisionEntry {
    #[serde(default = "default_decision_status")]
    pub decision: String,
    #[serde(default)]
    pub symbol: Option<String>,
    #[serde(default)]
    pub repo: Option<String>,
    #[serde(default)]
    pub path: Option<String>,
    #[serde(default)]
    pub cluster_hash_prefix: Option<String>,
    #[serde(default)]
    pub relation_id: Option<String>,
    #[serde(default)]
    pub rationale: Option<String>,
}

#[derive(serde::Deserialize)]
#[serde(untagged)]
enum MnemeDecisionsWire {
    Wrapped { decisions: Vec<MnemeDecisionEntry> },
    List(Vec<MnemeDecisionEntry>),
}

/// Pure zero-I/O filter built from human-rejected Mneme seam/drift decisions.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MnemeDecisionFilter {
    pub rejected_symbols: BTreeMap<String, String>,
    pub rejected_sites: BTreeMap<(String, String, String), String>,
    pub rejected_cluster_prefixes: BTreeMap<String, String>,
    pub rejected_relation_ids: BTreeMap<String, String>,
}

fn is_rejection_decision(decision: &str) -> bool {
    matches!(
        decision.trim().to_ascii_lowercase().as_str(),
        "rejected" | "reject" | "dismissed" | "suppressed" | "wontfix" | "ignore" | "ignored"
    )
}

/// Parse human seam/drift rejection decisions JSON (`{ "decisions": [...] }` or `[...]`)
/// into a deterministic [`MnemeDecisionFilter`].
pub fn parse_mneme_decisions_json(json: &str) -> Result<MnemeDecisionFilter, String> {
    let wire: MnemeDecisionsWire =
        serde_json::from_str(json).map_err(|e| format!("invalid Mneme decisions JSON: {e}"))?;
    let entries = match wire {
        MnemeDecisionsWire::Wrapped { decisions } => decisions,
        MnemeDecisionsWire::List(decisions) => decisions,
    };
    let mut filter = MnemeDecisionFilter::default();
    for entry in entries {
        if !is_rejection_decision(&entry.decision) {
            continue;
        }
        let rationale = entry.rationale.unwrap_or_default();
        if let (Some(repo), Some(path), Some(symbol)) = (
            entry
                .repo
                .as_deref()
                .map(str::trim)
                .filter(|s| !s.is_empty()),
            entry
                .path
                .as_deref()
                .map(str::trim)
                .filter(|s| !s.is_empty()),
            entry
                .symbol
                .as_deref()
                .map(str::trim)
                .filter(|s| !s.is_empty()),
        ) {
            filter.rejected_sites.insert(
                (repo.to_owned(), path.to_owned(), symbol.to_owned()),
                rationale.clone(),
            );
        } else if let Some(symbol) = entry
            .symbol
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            filter
                .rejected_symbols
                .insert(symbol.to_owned(), rationale.clone());
        }
        if let Some(prefix) = entry
            .cluster_hash_prefix
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            filter
                .rejected_cluster_prefixes
                .insert(prefix.to_owned(), rationale.clone());
        }
        if let Some(rel_id) = entry
            .relation_id
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            filter
                .rejected_relation_ids
                .insert(rel_id.to_owned(), rationale);
        }
    }
    Ok(filter)
}

impl MnemeDecisionFilter {
    /// Returns `true` when no rejection rules are active.
    pub fn is_empty(&self) -> bool {
        self.rejected_symbols.is_empty()
            && self.rejected_sites.is_empty()
            && self.rejected_cluster_prefixes.is_empty()
            && self.rejected_relation_ids.is_empty()
    }

    /// Returns `true` if `(repo, path, symbol)` is suppressed by a rejected site or symbol.
    pub fn matches_site(&self, repo: &str, path: &str, symbol: &str) -> bool {
        if self.rejected_symbols.contains_key(symbol) {
            return true;
        }
        if let Some(leaf) = symbol.rsplit("::").next()
            && self.rejected_symbols.contains_key(leaf)
        {
            return true;
        }
        self.rejected_sites
            .contains_key(&(repo.to_owned(), path.to_owned(), symbol.to_owned()))
    }

    /// Returns `true` if a cluster or hash ID starts with any rejected prefix.
    pub fn matches_cluster_id(&self, cluster_id: &str) -> bool {
        self.rejected_cluster_prefixes
            .keys()
            .any(|prefix| cluster_id.starts_with(prefix))
    }

    /// Returns `true` if `relation_id` is explicitly rejected.
    pub fn matches_relation_id(&self, relation_id: &str) -> bool {
        self.rejected_relation_ids.contains_key(relation_id)
    }

    /// Filter human-rejected matches and clusters out of `report`. Returns the total number
    /// of suppressed matches and clusters.
    pub fn filter_analysis_report(&self, report: &mut AnalysisReport) -> usize {
        if self.is_empty() {
            return 0;
        }
        let matches_before = report.matches.len();
        report.matches.retain(|m| {
            if self.matches_site(&m.left.repo, &m.left.path, &m.left.symbol)
                || self.matches_site(&m.right.repo, &m.right.path, &m.right.symbol)
            {
                return false;
            }
            let l_rid = entity_record_id(&unit_ext_id(&m.left));
            let r_rid = entity_record_id(&unit_ext_id(&m.right));
            let lifecycle_id = relation_lifecycle_id(SIMILAR_STRUCTURE, &l_rid, &r_rid);
            let rec_id = relation_record_id(SIMILAR_STRUCTURE, &l_rid, &r_rid);
            !self.matches_relation_id(&lifecycle_id) && !self.matches_relation_id(&rec_id)
        });
        let suppressed_matches = matches_before.saturating_sub(report.matches.len());

        let clusters_before = report.clusters.len();
        report.clusters.retain_mut(|c| {
            if self.matches_cluster_id(&c.id) {
                return false;
            }
            c.members
                .retain(|m| !self.matches_site(&m.repo, &m.path, &m.symbol));
            c.member_count = c.members.len();
            c.members.len() >= 2
        });
        let suppressed_clusters = clusters_before.saturating_sub(report.clusters.len());
        suppressed_matches + suppressed_clusters
    }

    /// Filter human-rejected semantic drift findings. Returns the number suppressed.
    pub fn filter_semantic_drift(&self, findings: &mut Vec<SemanticDriftFinding>) -> usize {
        if self.is_empty() {
            return 0;
        }
        let before = findings.len();
        findings.retain(|f| {
            if self.matches_cluster_id(&f.canonical_algo_hash)
                || self.matches_cluster_id(&f.drift_algo_hash)
            {
                return false;
            }
            if f.shared_names
                .iter()
                .any(|name| self.rejected_symbols.contains_key(name))
            {
                return false;
            }
            let any_site_rejected = f
                .canonical_sites
                .iter()
                .chain(f.drift_sites.iter())
                .any(|s| self.matches_site(&s.repo, &s.path, &s.symbol));
            if any_site_rejected {
                return false;
            }
            let rel_type = match f.relation {
                DriftRelation::StrictlyWeaker => STRICTLY_WEAKER_THAN,
                DriftRelation::StrictlyStronger => STRICTLY_STRONGER_THAN,
                DriftRelation::Incomparable => INCOMPARABLE_WITH,
                DriftRelation::ProvenEquivalent => ALGORITHMICALLY_EQUIVALENT,
            };
            for ds in &f.drift_sites {
                let d_rid = entity_record_id(&site_code_unit_ext_id(
                    &ds.repo,
                    &ds.path,
                    &ds.symbol,
                    &drift_site_hash(ds, &f.drift_algo_hash),
                ));
                for cs in &f.canonical_sites {
                    let c_rid = entity_record_id(&site_code_unit_ext_id(
                        &cs.repo,
                        &cs.path,
                        &cs.symbol,
                        &drift_site_hash(cs, &f.canonical_algo_hash),
                    ));
                    let lid = relation_lifecycle_id(rel_type, &d_rid, &c_rid);
                    let rid = relation_record_id(rel_type, &d_rid, &c_rid);
                    if self.matches_relation_id(&lid) || self.matches_relation_id(&rid) {
                        return false;
                    }
                }
            }
            true
        });
        before.saturating_sub(findings.len())
    }

    /// Filter human-rejected Rust ↔ Nickel drift findings. Returns the number suppressed.
    pub fn filter_rust_nickel_drift(&self, findings: &mut Vec<RustNickelDriftFinding>) -> usize {
        if self.is_empty() {
            return 0;
        }
        let before = findings.len();
        findings.retain(|f| {
            if self.matches_site(&f.rust_site.repo, &f.rust_site.path, &f.rust_site.symbol)
                || self.matches_site(
                    &f.nickel_site.repo,
                    &f.nickel_site.path,
                    &f.nickel_site.symbol,
                )
            {
                return false;
            }
            let rust_hash = blake3::hash(f.rust_ir.as_bytes()).to_hex().to_string();
            let nickel_hash = blake3::hash(f.nickel_ir.as_bytes()).to_hex().to_string();
            let rust_rid = entity_record_id(&site_code_unit_ext_id(
                &f.rust_site.repo,
                &f.rust_site.path,
                &f.rust_site.symbol,
                &rust_hash,
            ));
            let nickel_rid = entity_record_id(&site_code_unit_ext_id(
                &f.nickel_site.repo,
                &f.nickel_site.path,
                &f.nickel_site.symbol,
                &nickel_hash,
            ));
            let (rel_type, from_rid, to_rid) = match f.relation {
                DriftRelation::ProvenEquivalent => (RUST_NICKEL_EQUIVALENT, &rust_rid, &nickel_rid),
                DriftRelation::StrictlyWeaker => (NICKEL_WEAKER_THAN, &nickel_rid, &rust_rid),
                DriftRelation::StrictlyStronger => (RUST_WEAKER_THAN, &rust_rid, &nickel_rid),
                DriftRelation::Incomparable => (INCOMPARABLE_WITH, &rust_rid, &nickel_rid),
            };
            let lid = relation_lifecycle_id(rel_type, from_rid, to_rid);
            let rid = relation_record_id(rel_type, from_rid, to_rid);
            !self.matches_relation_id(&lid) && !self.matches_relation_id(&rid)
        });
        before.saturating_sub(findings.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::index::{CloneMatch, ExactMatchKind};
    use crate::normalize::UnitKind;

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

    #[test]
    fn v3_epistemic_emits_all_four_kinds_with_kamacite_and_fleet_primitives() {
        let algo = vec![AlgoEquivalenceMatch {
            left_repo: "repo-a".to_owned(),
            left_path: "src/hex.rs".to_owned(),
            left_symbol: "is_hex_a".to_owned(),
            left_line: 10,
            right_repo: "repo-b".to_owned(),
            right_path: "src/hex.rs".to_owned(),
            right_symbol: "is_hex_b".to_owned(),
            right_line: 20,
            canonical_ir: "(all $P0 (is_ascii_hexdigit $E0))".to_owned(),
            syntactic_match: false,
            proof_test: None,
            vermilion_proof: None,
            lean_proof: Some("def is_hex_a (s : List UInt8) : Bool := true".to_owned()),
        }];

        let drift = vec![
            SemanticDriftFinding {
                canonical_algo_hash: "aaaa1111bbbb2222".to_owned(),
                drift_algo_hash: "cccc3333dddd4444".to_owned(),
                relation: DriftRelation::StrictlyWeaker,
                signature_key: "(&str) -> bool".to_owned(),
                shared_names: vec!["is_blake3_hex".to_owned()],
                token_similarity: 0.85,
                canonical_ir: "canon".to_owned(),
                drift_ir: "drift".to_owned(),
                canonical_sites: vec![DriftSite {
                    repo: "content-identity-core".to_owned(),
                    path: "src/lib.rs".to_owned(),
                    symbol: "is_blake3_hex".to_owned(),
                    line: 12,
                }],
                drift_sites: vec![DriftSite {
                    repo: "kiln".to_owned(),
                    path: "src/id.rs".to_owned(),
                    symbol: "is_blake3_hex".to_owned(),
                    line: 44,
                }],
                counterexample: Some("b = 0x41 ('A')".to_owned()),
                full_input_witness: Some("A".repeat(64)),
                high_confidence: true,
            },
            SemanticDriftFinding {
                canonical_algo_hash: "eeee5555ffff6666".to_owned(),
                drift_algo_hash: "7777888899990000".to_owned(),
                relation: DriftRelation::Incomparable,
                signature_key: "(u64) -> bool".to_owned(),
                shared_names: Vec::new(),
                token_similarity: 0.60,
                canonical_ir: "c2".to_owned(),
                drift_ir: "d2".to_owned(),
                canonical_sites: vec![DriftSite {
                    repo: "repo-a".to_owned(),
                    path: "src/a.rs".to_owned(),
                    symbol: "check_a".to_owned(),
                    line: 1,
                }],
                drift_sites: vec![DriftSite {
                    repo: "repo-b".to_owned(),
                    path: "src/b.rs".to_owned(),
                    symbol: "check_b".to_owned(),
                    line: 2,
                }],
                counterexample: None,
                full_input_witness: None,
                high_confidence: false,
            },
        ];

        let rn_drift = vec![
            RustNickelDriftFinding {
                rust_site: DriftSite {
                    repo: "kiln".to_owned(),
                    path: "src/id.rs".to_owned(),
                    symbol: "is_blake3_hex".to_owned(),
                    line: 10,
                },
                nickel_site: DriftSite {
                    repo: "kiln".to_owned(),
                    path: "contracts/id.ncl".to_owned(),
                    symbol: "Blake3Hex".to_owned(),
                    line: 5,
                },
                relation: DriftRelation::StrictlyWeaker,
                signature_key: "(&str) -> bool".to_owned(),
                shared_stems: vec!["blake3".to_owned()],
                rust_ir: "rust_ir".to_owned(),
                nickel_ir: "nickel_ir".to_owned(),
                counterexample: Some("b = 0x41".to_owned()),
                full_input_witness: Some("A".repeat(64)),
                high_confidence: true,
            },
            RustNickelDriftFinding {
                rust_site: DriftSite {
                    repo: "cairn".to_owned(),
                    path: "src/slug.rs".to_owned(),
                    symbol: "is_slug".to_owned(),
                    line: 3,
                },
                nickel_site: DriftSite {
                    repo: "cairn".to_owned(),
                    path: "contracts/slug.ncl".to_owned(),
                    symbol: "Slug".to_owned(),
                    line: 3,
                },
                relation: DriftRelation::ProvenEquivalent,
                signature_key: "(&str) -> bool".to_owned(),
                shared_stems: vec!["slug".to_owned()],
                rust_ir: "slug_ir".to_owned(),
                nickel_ir: "slug_ir".to_owned(),
                counterexample: None,
                full_input_witness: None,
                high_confidence: true,
            },
        ];

        let fleet: FleetLeafIndex = serde_json::from_value(json!({
            "schema_version": 1,
            "shingle_width": 5,
            "crates": [{
                "name": "content_identity_core",
                "package_name": "content-identity-core",
                "repo": "content-identity-core",
                "exported_fn_count": 1,
                "exported_type_count": 0
            }],
            "entries": [{
                "crate_name": "content_identity_core",
                "package_name": "content-identity-core",
                "repo": "content-identity-core",
                "qualified_path": "is_blake3_hex",
                "fn_name": "is_blake3_hex",
                "signature": "pub fn is_blake3_hex(s: &str) -> bool",
                "param_count": 1,
                "source_path": "src/lib.rs",
                "start_line": 10,
                "end_line": 14,
                "token_count": 16,
                "ast_hash": "0123456789abcdef0123456789abcdef",
                "literal_blind_hash": "fedcba9876543210fedcba9876543210",
                "shingles": [1, 2, 3],
                "unit_kind": "function"
            }],
            "type_entries": []
        }))
        .unwrap();

        let outcomes = vec![MnemeConsolidationOutcome {
            shared_crate_name: "vein-shared-core".to_owned(),
            applied: true,
            consolidated_classes: 2,
            lean_verified_members: 4,
            rewritten_functions: 3,
            adopted_drift_functions: 1,
            proof_cert_path: Some("crates/vein-shared-core/proofs/EquivCerts.lean".to_owned()),
            kamacite_receipt_blake3: Some("kamacite_blake3_deadbeef".to_owned()),
            compiler_lab_audit_blake3: Some("clab_blake3_cafebabe".to_owned()),
            lean_version: Some("4.16.0".to_owned()),
        }];

        let cmd = build_epistemic_workspace_command(&MnemeEpistemicInput {
            algo_matches: &algo,
            semantic_drift: &drift,
            rust_nickel_drift: &rn_drift,
            fleet_index: Some(&fleet),
            consolidation_outcomes: &outcomes,
            lean_verified: true,
            lean_version: Some("4.16.0"),
            kamacite_receipt_blake3: Some("kamacite_blake3_deadbeef"),
            compiler_lab_audit_blake3: Some("clab_blake3_cafebabe"),
            base_revision: "rev-w39",
            scope_class: "project",
            scope_local: "onix-engineering",
            idempotency_key: "w39-test",
            recorded_at_ns: 12345,
            recorded_order: 1,
        });

        assert_eq!(cmd["format"], "mneme.workspace-command");
        let epistemic_rels = |kind: &str, rel_type: &str| -> Vec<&Value> {
            of_type(&cmd, "relation", rel_type)
                .into_iter()
                .filter(|r| property(r, "epistemic-kind").is_some_and(|v| v["v"] == kind))
                .collect()
        };
        let algo_assertions = epistemic_rels("assertion", ALGORITHMICALLY_EQUIVALENT);
        assert_eq!(algo_assertions.len(), 1);
        assert_eq!(
            property(algo_assertions[0], "lean-verified").unwrap()["v"],
            true
        );
        assert_eq!(
            property(algo_assertions[0], "kamacite-receipt-blake3").unwrap()["v"],
            "kamacite_blake3_deadbeef"
        );
        assert_eq!(
            property(algo_assertions[0], "compiler-lab-audit-blake3").unwrap()["v"],
            "clab_blake3_cafebabe"
        );

        let weaker_assertions = epistemic_rels("assertion", STRICTLY_WEAKER_THAN);
        assert_eq!(weaker_assertions.len(), 1);
        assert_eq!(
            property(weaker_assertions[0], "full-input-witness").unwrap()["v"],
            "A".repeat(64)
        );
        assert_eq!(
            property(weaker_assertions[0], "counterexample").unwrap()["v"],
            "b = 0x41 ('A')"
        );

        let incomp_hypotheses = epistemic_rels("hypothesis", INCOMPARABLE_WITH);
        assert_eq!(incomp_hypotheses.len(), 1);

        assert_eq!(epistemic_rels("assertion", NICKEL_WEAKER_THAN).len(), 1);
        assert_eq!(epistemic_rels("assertion", RUST_NICKEL_EQUIVALENT).len(), 1);

        let prims = of_type(&cmd, "entity", CANONICAL_PRIMITIVE);
        assert_eq!(prims.len(), 1);
        assert_eq!(
            property(prims[0], "crate-name").unwrap()["v"],
            "content_identity_core"
        );
        assert!(
            property(prims[0], "kamacite-function-address-seed").unwrap()["v"]
                .as_str()
                .unwrap()
                .starts_with("kamacite:fn:content_identity_core:is_blake3_hex:")
        );

        let obs = of_type(&cmd, "entity", "fleet_primitive_observation");
        assert_eq!(obs.len(), 1);
        assert_eq!(
            property(obs[0], "epistemic-kind").unwrap()["v"],
            "observation"
        );

        let outcome_recs = of_type(&cmd, "entity", CONSOLIDATION_OUTCOME);
        assert_eq!(outcome_recs.len(), 1);
        assert_eq!(
            property(outcome_recs[0], "epistemic-kind").unwrap()["v"],
            "outcome"
        );
        assert_eq!(
            property(outcome_recs[0], "kamacite-receipt-blake3").unwrap()["v"],
            "kamacite_blake3_deadbeef"
        );
        assert_eq!(
            property(outcome_recs[0], "compiler-lab-audit-blake3").unwrap()["v"],
            "clab_blake3_cafebabe"
        );
    }

    #[test]
    fn transitive_fleet_drift_infers_three_repo_chain_deterministically() {
        assert!(MNEME_VEIN_DATALOG_RULES.contains("equiv(A, C) :- equiv(A, B), equiv(B, C)."));
        assert!(MNEME_VEIN_DATALOG_RULES.contains(
            "transitively_weaker(A, D) :- equiv(A, B), strictly_weaker(B, C), validates(C, D)."
        ));

        let facts = vec![
            MnemeRelationFact {
                kind: MnemeRelationKind::AlgorithmicallyEquivalent,
                from_entity: "repo-a::parse_id".to_owned(),
                to_entity: "repo-b::parse_id".to_owned(),
                repo: "repo-a".to_owned(),
                evidence_blake3: Some("ev1".to_owned()),
            },
            MnemeRelationFact {
                kind: MnemeRelationKind::StrictlyWeakerThan,
                from_entity: "repo-b::parse_id".to_owned(),
                to_entity: "repo-c::canonical_id".to_owned(),
                repo: "repo-b".to_owned(),
                evidence_blake3: Some("ev2".to_owned()),
            },
            MnemeRelationFact {
                kind: MnemeRelationKind::Validates,
                from_entity: "repo-c::canonical_id".to_owned(),
                to_entity: "repo-c::IdContract".to_owned(),
                repo: "repo-c".to_owned(),
                evidence_blake3: Some("ev3".to_owned()),
            },
        ];

        let mut reversed = facts.clone();
        reversed.reverse();
        let d1 = infer_transitive_fleet_drift(&facts);
        let d2 = infer_transitive_fleet_drift(&reversed);
        assert_eq!(d1, d2, "transitive closure must be input-order independent");

        let three_hop = d1
            .iter()
            .find(|d| {
                d.weaker_entity == "repo-a::parse_id" && d.target_entity == "repo-c::IdContract"
            })
            .expect("expected 3-hop derivation repo-a::parse_id -> repo-c::IdContract");
        assert_eq!(three_hop.derivation_chain.len(), 3);
        assert_eq!(
            three_hop.repos_spanned,
            BTreeSet::from([
                "repo-a".to_owned(),
                "repo-b".to_owned(),
                "repo-c".to_owned()
            ])
        );
    }

    #[test]
    fn stale_proof_assertions_detect_entity_change_and_lean_upgrade() {
        let assertions = vec![
            MnemeProofAssertion {
                assertion_id: "assert-fresh".to_owned(),
                depends_on_entities: BTreeSet::from(["entity-a".to_owned()]),
                lean_version: Some("4.16.0".to_owned()),
                kamacite_receipt_blake3: Some("r1".to_owned()),
            },
            MnemeProofAssertion {
                assertion_id: "assert-changed-entity".to_owned(),
                depends_on_entities: BTreeSet::from(["entity-b".to_owned()]),
                lean_version: Some("4.16.0".to_owned()),
                kamacite_receipt_blake3: Some("r2".to_owned()),
            },
            MnemeProofAssertion {
                assertion_id: "assert-old-lean".to_owned(),
                depends_on_entities: BTreeSet::from(["entity-c".to_owned()]),
                lean_version: Some("4.15.0".to_owned()),
                kamacite_receipt_blake3: Some("r3".to_owned()),
            },
        ];
        let invalidated = BTreeSet::from(["entity-b".to_owned()]);
        let stale = find_stale_proof_assertions(&assertions, &invalidated, Some("4.16.0"));
        assert_eq!(
            stale,
            vec![
                "assert-changed-entity".to_owned(),
                "assert-old-lean".to_owned()
            ]
        );
    }

    #[test]
    fn mneme_decision_filter_suppresses_rejected_seams_and_drifts_only() {
        let json = r#"{
            "decisions": [
                {
                    "decision": "rejected",
                    "repo": "repo-a",
                    "path": "src/a.rs",
                    "symbol": "parse",
                    "rationale": "intentional domain divergence"
                },
                {
                    "decision": "accepted",
                    "symbol": "keep_me",
                    "rationale": "approved seam should not be filtered"
                },
                {
                    "decision": "dismissed",
                    "cluster_hash_prefix": "deadbeef",
                    "rationale": "known false positive cluster"
                },
                {
                    "decision": "rejected",
                    "symbol": "legacy_hex",
                    "rationale": "backwards-compat uppercase hex required"
                }
            ]
        }"#;
        let filter = parse_mneme_decisions_json(json).expect("valid decisions JSON");
        assert!(!filter.is_empty());
        assert!(!filter.matches_site("any", "src/x.rs", "keep_me"));

        let mut rep = two_match_report();
        rep.clusters = vec![cluster(
            "deadbeef00112233",
            vec![
                unit("repo-x", "src/x.rs", "keep_me", 1),
                unit("repo-y", "src/y.rs", "keep_me", 1),
            ],
        )];
        let suppressed = filter.filter_analysis_report(&mut rep);
        assert_eq!(suppressed, 3);
        assert!(rep.matches.is_empty());
        assert!(rep.clusters.is_empty());

        let mut sd = vec![SemanticDriftFinding {
            canonical_algo_hash: "1111".to_owned(),
            drift_algo_hash: "2222".to_owned(),
            relation: DriftRelation::StrictlyWeaker,
            signature_key: "(&str) -> bool".to_owned(),
            shared_names: vec!["legacy_hex".to_owned()],
            token_similarity: 0.9,
            canonical_ir: "c".to_owned(),
            drift_ir: "d".to_owned(),
            canonical_sites: vec![DriftSite {
                repo: "r1".to_owned(),
                path: "src/lib.rs".to_owned(),
                symbol: "legacy_hex".to_owned(),
                line: 1,
            }],
            drift_sites: vec![DriftSite {
                repo: "r2".to_owned(),
                path: "src/lib.rs".to_owned(),
                symbol: "legacy_hex".to_owned(),
                line: 1,
            }],
            counterexample: Some("A".to_owned()),
            full_input_witness: None,
            high_confidence: true,
        }];
        assert_eq!(filter.filter_semantic_drift(&mut sd), 1);
        assert!(sd.is_empty());

        let mut rn = vec![RustNickelDriftFinding {
            rust_site: DriftSite {
                repo: "r1".to_owned(),
                path: "src/lib.rs".to_owned(),
                symbol: "legacy_hex".to_owned(),
                line: 1,
            },
            nickel_site: DriftSite {
                repo: "r1".to_owned(),
                path: "contracts/id.ncl".to_owned(),
                symbol: "LegacyHex".to_owned(),
                line: 1,
            },
            relation: DriftRelation::StrictlyWeaker,
            signature_key: "(&str) -> bool".to_owned(),
            shared_stems: vec!["hex".to_owned()],
            rust_ir: "r".to_owned(),
            nickel_ir: "n".to_owned(),
            counterexample: None,
            full_input_witness: None,
            high_confidence: true,
        }];
        assert_eq!(filter.filter_rust_nickel_drift(&mut rn), 1);
        assert!(rn.is_empty());
    }

    #[test]
    fn wave41_build_miner_proposal_v1_preserves_provenance_and_pins_revisions() {
        let drift = vec![SemanticDriftFinding {
            canonical_algo_hash: "aaaa111122223333".to_owned(),
            drift_algo_hash: "bbbb444455556666".to_owned(),
            relation: DriftRelation::StrictlyWeaker,
            signature_key: "(&str) -> bool".to_owned(),
            shared_names: vec!["is_valid_id".to_owned()],
            token_similarity: 0.92,
            canonical_ir: "canonical".to_owned(),
            drift_ir: "drift".to_owned(),
            canonical_sites: vec![DriftSite {
                repo: "repo-a".to_owned(),
                path: "src/lib.rs".to_owned(),
                symbol: "is_valid_id".to_owned(),
                line: 10,
            }],
            drift_sites: vec![DriftSite {
                repo: "repo-b".to_owned(),
                path: "src/lib.rs".to_owned(),
                symbol: "is_valid_id".to_owned(),
                line: 20,
            }],
            counterexample: Some("A".to_owned()),
            full_input_witness: Some("s = \"ABC\"".to_owned()),
            high_confidence: true,
        }];
        let outcomes = vec![MnemeConsolidationOutcome {
            shared_crate_name: "fleet-shared".to_owned(),
            applied: true,
            consolidated_classes: 2,
            lean_verified_members: 2,
            rewritten_functions: 4,
            adopted_drift_functions: 1,
            proof_cert_path: Some("proofs/cert.lean".to_owned()),
            kamacite_receipt_blake3: Some("krcpt1111".to_owned()),
            compiler_lab_audit_blake3: Some("clab2222".to_owned()),
            lean_version: Some("4.16.0".to_owned()),
        }];

        let rev0 = "00000000000000000000000000000000";
        let rev1 = "11111111111111111111111111111111";
        let p0 = build_miner_proposal_v1(&MnemeEpistemicInput {
            algo_matches: &[],
            semantic_drift: &drift,
            rust_nickel_drift: &[],
            fleet_index: None,
            consolidation_outcomes: &outcomes,
            lean_verified: true,
            lean_version: Some("4.16.0"),
            kamacite_receipt_blake3: Some("krcpt1111"),
            compiler_lab_audit_blake3: Some("clab2222"),
            base_revision: "",
            scope_class: "project",
            scope_local: "fleet",
            idempotency_key: "run-1",
            recorded_at_ns: 1_700_000_000_000,
            recorded_order: 1,
        });
        let p1 = build_miner_proposal_v1(&MnemeEpistemicInput {
            algo_matches: &[],
            semantic_drift: &drift,
            rust_nickel_drift: &[],
            fleet_index: None,
            consolidation_outcomes: &outcomes,
            lean_verified: true,
            lean_version: Some("4.16.0"),
            kamacite_receipt_blake3: Some("krcpt1111"),
            compiler_lab_audit_blake3: Some("clab2222"),
            base_revision: rev1,
            scope_class: "project",
            scope_local: "fleet",
            idempotency_key: "run-2",
            recorded_at_ns: 1_700_000_000_001,
            recorded_order: 2,
        });

        // Strict `mneme.miner-proposal.v1` top-level keys only (deny_unknown_fields).
        let obj = p0.as_object().expect("proposal object");
        let keys: BTreeSet<&str> = obj.keys().map(String::as_str).collect();
        let expected_keys: BTreeSet<&str> = [
            "format",
            "version",
            "minerId",
            "minerVersion",
            "baseRevision",
            "newCursor",
            "records",
            "sourceBlobs",
            "diagnostics",
        ]
        .into_iter()
        .collect();
        assert_eq!(keys, expected_keys);
        assert_eq!(p0["format"], "mneme.miner-proposal");
        assert_eq!(p0["version"], 1);
        assert_eq!(p0["minerId"], "vein");
        assert_eq!(p0["baseRevision"], rev0);
        assert_eq!(p1["baseRevision"], rev1);
        // Content-addressed cursor is invariant across baseRevision changes for identical findings.
        assert_eq!(p0["newCursor"], p1["newCursor"]);
        assert!(
            p0["newCursor"]
                .as_str()
                .is_some_and(|c| c.starts_with("vein-miner-v1:"))
        );

        let r0 = p0["records"].as_array().expect("records p0");
        let r1 = p1["records"].as_array().expect("records p1");
        assert_eq!(r0.len(), 4); // 2 code_unit + 1 strictly_weaker_than + 1 consolidation_outcome
        assert_eq!(r1.len(), 4);

        // Every record must have predecessor == none.
        for rec in r0.iter().chain(r1.iter()) {
            assert_eq!(rec["fields"][4]["t"], "symbol");
            assert_eq!(rec["fields"][4]["v"], "none");
        }

        // Record IDs must be completely disjoint across distinct base revisions.
        let ids0: BTreeSet<&str> = r0
            .iter()
            .filter_map(|r| r["fields"][2]["fields"][0]["v"].as_str())
            .collect();
        let ids1: BTreeSet<&str> = r1
            .iter()
            .filter_map(|r| r["fields"][2]["fields"][0]["v"].as_str())
            .collect();
        assert!(ids0.is_disjoint(&ids1));

        // Provenance properties are preserved on the drift relation.
        let drift_rel = r0
            .iter()
            .find(|r| r["fields"][1]["v"] == "relation")
            .expect("drift relation");
        let prop = |key: &str| -> Option<&str> {
            drift_rel["fields"][7]["entries"]
                .as_array()?
                .iter()
                .find(|e| e["key"]["v"] == "properties")?["value"]["entries"]
                .as_array()?
                .iter()
                .find(|e| e["key"]["v"] == key)?["value"]["v"]
                .as_str()
        };
        assert_eq!(prop("base-revision"), Some(rev0));
        assert_eq!(prop("full-input-witness"), Some("s = \"ABC\""));
        assert_eq!(prop("kamacite-receipt-blake3"), Some("krcpt1111"));
        assert_eq!(prop("compiler-lab-audit-blake3"), Some("clab2222"));
        assert_eq!(prop("lean-version"), Some("4.16.0"));
    }

    #[test]
    fn wave41_build_report_miner_proposal_v1_emits_seams_and_clusters() {
        let mut rep = two_match_report();
        rep.clusters = vec![cluster(
            "cluster-abc",
            vec![
                unit("repo-a", "src/a.rs", "parse", 3),
                unit("repo-b", "src/b.rs", "parse", 7),
            ],
        )];
        let p0 = build_report_miner_proposal_v1(&MnemeReportMinerInput {
            report: &rep,
            base_revision: "00000000000000000000000000000000",
            scope_class: "project",
            scope_local: "fleet",
            recorded_at_ns: 100,
            recorded_order: 1,
        });
        let p1 = build_report_miner_proposal_v1(&MnemeReportMinerInput {
            report: &rep,
            base_revision: "22222222222222222222222222222222",
            scope_class: "project",
            scope_local: "fleet",
            recorded_at_ns: 200,
            recorded_order: 2,
        });
        assert_eq!(p0["format"], "mneme.miner-proposal");
        assert_eq!(p0["version"], 1);
        assert_eq!(p0["newCursor"], p1["newCursor"]);
        let recs0 = p0["records"].as_array().expect("records");
        assert!(recs0.len() >= 6);
        let entity_ids: BTreeSet<&str> = recs0
            .iter()
            .filter(|r| r["fields"][1]["v"] == "entity")
            .filter_map(|r| r["fields"][2]["fields"][0]["v"].as_str())
            .collect();
        // Every relation's `from` and `to` local-ref must resolve to an emitted entity.
        for rel in recs0.iter().filter(|r| r["fields"][1]["v"] == "relation") {
            let entries = rel["fields"][7]["entries"].as_array().expect("entries");
            let from_id = entries
                .iter()
                .find(|e| e["key"]["v"] == "from")
                .and_then(|e| e["value"]["fields"][0]["fields"][0]["v"].as_str())
                .expect("from id");
            let to_id = entries
                .iter()
                .find(|e| e["key"]["v"] == "to")
                .and_then(|e| e["value"]["fields"][0]["fields"][0]["v"].as_str())
                .expect("to id");
            assert!(entity_ids.contains(from_id));
            assert!(entity_ids.contains(to_id));
        }
    }
}
