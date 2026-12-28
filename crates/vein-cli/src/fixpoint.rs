//! Fixed-point extraction state, deterministic candidate blocking keys, and repo snapshot
//! hashing for `vein --extract --apply --fixpoint`.

use std::collections::BTreeMap;

use vein_core::UnitKind;
use vein_core::extract::{ExtractionAction, ExtractionActionKind, FileEditKind, SourceKey};
use vein_core::index::CodeUnitRef;

/// Termination status of a `--fixpoint` extraction run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FixpointStatus {
    /// Zero candidate extractions remained (or a pass produced zero net byte changes).
    Converged,
    /// Candidate extractions remained, but every candidate was previously blocked or rolled
    /// back / failed cleanly without applying.
    AllRemainingBlocked,
    /// Reached `--max-passes` while edits were still being applied.
    MaxPassesReached,
}

impl FixpointStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Converged => "converged",
            Self::AllRemainingBlocked => "all_remaining_blocked",
            Self::MaxPassesReached => "max_passes_reached",
        }
    }
}

/// Per-pass accounting for a `--fixpoint` run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixpointPassSummary {
    pub pass: usize,
    pub planned: usize,
    pub applied: usize,
    pub rolled_back: usize,
    pub blocked_skipped: usize,
}

impl FixpointPassSummary {
    pub fn to_json(&self) -> serde_json::Value {
        serde_json::json!({
            "pass": self.pass,
            "planned": self.planned,
            "applied": self.applied,
            "rolled_back": self.rolled_back,
            "blocked_skipped": self.blocked_skipped,
        })
    }
}

/// Cumulative fixed-point summary emitted in human and `--json` output.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixpointSummary {
    pub fixpoint_status: FixpointStatus,
    pub passes_executed: usize,
    pub total_plans_applied: usize,
    pub total_plans_rolled_back: usize,
    pub total_files_modified: usize,
    pub initial_clusters: usize,
    pub final_clusters: usize,
    pub initial_non_ws_bytes: usize,
    pub final_non_ws_bytes: usize,
    pub passes: Vec<FixpointPassSummary>,
}

impl FixpointSummary {
    pub fn to_json_fields(&self) -> serde_json::Map<String, serde_json::Value> {
        let mut map = serde_json::Map::new();
        map.insert(
            "fixpoint_status".to_owned(),
            serde_json::Value::String(self.fixpoint_status.as_str().to_owned()),
        );
        map.insert("passes_executed".to_owned(), self.passes_executed.into());
        map.insert(
            "total_plans_applied".to_owned(),
            self.total_plans_applied.into(),
        );
        map.insert(
            "total_plans_rolled_back".to_owned(),
            self.total_plans_rolled_back.into(),
        );
        map.insert(
            "total_files_modified".to_owned(),
            self.total_files_modified.into(),
        );
        map.insert("initial_clusters".to_owned(), self.initial_clusters.into());
        map.insert("final_clusters".to_owned(), self.final_clusters.into());
        map.insert(
            "initial_non_ws_bytes".to_owned(),
            self.initial_non_ws_bytes.into(),
        );
        map.insert(
            "final_non_ws_bytes".to_owned(),
            self.final_non_ws_bytes.into(),
        );
        map.insert(
            "passes".to_owned(),
            serde_json::Value::Array(
                self.passes
                    .iter()
                    .map(FixpointPassSummary::to_json)
                    .collect(),
            ),
        );
        map
    }
}

fn action_kind_tag(kind: ExtractionActionKind) -> &'static str {
    match kind {
        ExtractionActionKind::SameFileDelegate => "same-file-delegate",
        ExtractionActionKind::SameCrateExtractToModule => "same-crate-extract-to-module",
        ExtractionActionKind::ParameterizedDelegate => "parameterized-delegate",
        ExtractionActionKind::SameImplMethodDelegate => "same-impl-method-delegate",
        ExtractionActionKind::InlineAndRemovePrivate => "inline-and-remove-private",
        ExtractionActionKind::CrossCrateExtract => "cross-crate-extract",
        ExtractionActionKind::NewSharedCrateExtract => "new-shared-crate-extract",
        ExtractionActionKind::ClosureParameterizedDelegate => "closure-parameterized-delegate",
        ExtractionActionKind::SubBlockExtract => "sub-block-extract",
        ExtractionActionKind::CrossStructFieldHelper => "cross-struct-field-helper",
        ExtractionActionKind::CrossStructTraitExtract => "cross-struct-trait-extract",
        ExtractionActionKind::NickelContractExtract => "nickel-contract-extract",
        ExtractionActionKind::LeanSharedExtract => "lean-shared-extract",
        ExtractionActionKind::LeanParameterizedExtract => "lean-parameterized-extract",
        ExtractionActionKind::LeanTacticMacroExtract => "lean-tactic-macro-extract",
        ExtractionActionKind::DelegateToDependency => "delegate-to-dependency",
    }
}

fn unit_kind_tag(kind: UnitKind) -> &'static str {
    match kind {
        UnitKind::Function => "function",
        UnitKind::Method => "method",
        UnitKind::File => "file",
        UnitKind::Block => "block",
    }
}

fn edit_kind_tag(kind: FileEditKind) -> &'static str {
    match kind {
        FileEditKind::ReplaceSpan => "replace-span",
        FileEditKind::CreateFile => "create-file",
        FileEditKind::CreateOrAppendFile => "create-or-append-file",
        FileEditKind::EnsureLine => "ensure-line",
        FileEditKind::EnsureHeader => "ensure-header",
        FileEditKind::EnsureImport => "ensure-import",
        FileEditKind::EnsureDependency => "ensure-dependency",
    }
}

fn update_len_prefixed(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    hasher.update(&(bytes.len() as u64).to_le_bytes());
    hasher.update(bytes);
}

/// Normalize a unit symbol so line-number shifts caused by unrelated edits in the same file
/// do not alter the blocking key of a previously failed candidate.
fn line_invariant_symbol(unit: &CodeUnitRef) -> &str {
    if unit.kind == UnitKind::Block
        && let Some((prefix, _)) = unit.symbol.rsplit_once("@L")
    {
        return prefix;
    }
    unit.symbol.as_str()
}

fn hash_unit_ref(hasher: &mut blake3::Hasher, unit: &CodeUnitRef) {
    update_len_prefixed(hasher, unit.repo.as_bytes());
    update_len_prefixed(hasher, unit.path.as_bytes());
    update_len_prefixed(hasher, unit_kind_tag(unit.kind).as_bytes());
    update_len_prefixed(hasher, line_invariant_symbol(unit).as_bytes());
    update_len_prefixed(hasher, unit.blake3.as_bytes());
    update_len_prefixed(hasher, unit.strict_blake3.as_bytes());
}

/// Deterministic BLAKE3 identity of an [`ExtractionAction`] for anti-loop blocking across
/// `--fixpoint` passes.
///
/// Intentionally excludes positional `action.id`, line ranges (including `@L<start>-L<end>`
/// suffixes on [`UnitKind::Block`] symbols), and byte spans so an action that rolled back on
/// pass `k` is still recognized and skipped on pass `k + 1` even when another independent
/// action shifted offsets in the same file.
pub fn action_block_key(action: &ExtractionAction) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"vein-fixpoint-action-key/v1\0");
    update_len_prefixed(&mut hasher, action_kind_tag(action.kind).as_bytes());
    hash_unit_ref(&mut hasher, &action.canonical);
    hash_unit_ref(&mut hasher, &action.duplicate);

    let mut edit_sigs: Vec<(&str, &str, &str, &str)> = action
        .edits
        .iter()
        .map(|edit| {
            (
                edit.repo.as_str(),
                edit.path.as_str(),
                edit_kind_tag(edit.kind),
                edit.replacement.as_str(),
            )
        })
        .collect();
    edit_sigs.sort_unstable();
    hasher.update(&(edit_sigs.len() as u64).to_le_bytes());
    for (repo, path, kind, replacement) in edit_sigs {
        update_len_prefixed(&mut hasher, repo.as_bytes());
        update_len_prefixed(&mut hasher, path.as_bytes());
        update_len_prefixed(&mut hasher, kind.as_bytes());
        update_len_prefixed(&mut hasher, replacement.as_bytes());
    }
    hasher.finalize().to_hex().to_string()
}

/// Deterministic BLAKE3 digest over a sorted repository file snapshot.
pub fn snapshot_sources_blake3(files: &BTreeMap<SourceKey, Vec<u8>>) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"vein-fixpoint-repo-snapshot/v1\0");
    hasher.update(&(files.len() as u64).to_le_bytes());
    for ((repo, path), bytes) in files {
        update_len_prefixed(&mut hasher, repo.as_bytes());
        update_len_prefixed(&mut hasher, path.as_bytes());
        update_len_prefixed(&mut hasher, bytes);
    }
    hasher.finalize().to_hex().to_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    use vein_core::extract::FileEdit;
    use vein_core::{SourceRole, Visibility};

    fn unit(symbol: &str, kind: UnitKind, start_line: usize, blake3: &str) -> CodeUnitRef {
        CodeUnitRef {
            repo: "demo".to_owned(),
            path: "src/lib.rs".to_owned(),
            kind,
            symbol: symbol.to_owned(),
            start_line,
            end_line: start_line + 10,
            line_count: 11,
            token_count: 30,
            blake3: blake3.to_owned(),
            strict_blake3: format!("strict-{blake3}"),
            literal_blake3: format!("lit-{blake3}"),
            is_test: false,
            role: SourceRole::FirstParty,
            visibility: Visibility::Public,
            package_name: None,
        }
    }

    fn sample_action(
        id: &str,
        kind: ExtractionActionKind,
        canonical: CodeUnitRef,
        duplicate: CodeUnitRef,
        start_byte: usize,
        replacement: &str,
    ) -> ExtractionAction {
        ExtractionAction {
            id: id.to_owned(),
            kind,
            canonical,
            duplicate,
            edits: vec![FileEdit {
                repo: "demo".to_owned(),
                path: "src/lib.rs".to_owned(),
                kind: FileEditKind::ReplaceSpan,
                start_byte,
                end_byte: start_byte + 40,
                replacement: replacement.to_owned(),
                description: "delegate".to_owned(),
            }],
            summary: "summary".to_owned(),
            preview_diff: String::new(),
        }
    }

    #[test]
    fn action_block_key_is_invariant_to_id_and_line_or_byte_shifts() {
        let a1 = sample_action(
            "extract-1",
            ExtractionActionKind::SameFileDelegate,
            unit("alpha", UnitKind::Function, 1, "h1"),
            unit("beta", UnitKind::Function, 20, "h1"),
            100,
            "{ alpha(x) }",
        );
        let a2 = sample_action(
            "extract-9",
            ExtractionActionKind::SameFileDelegate,
            unit("alpha", UnitKind::Function, 12, "h1"),
            unit("beta", UnitKind::Function, 35, "h1"),
            245,
            "{ alpha(x) }",
        );
        assert_eq!(action_block_key(&a1), action_block_key(&a2));

        // Block symbols embed `@L<start>-L<end>`; shifts must still yield the same block key.
        let b1 = sample_action(
            "extract-1",
            ExtractionActionKind::SubBlockExtract,
            unit("alpha#for@L5-L12", UnitKind::Block, 5, "hb"),
            unit("beta#for@L25-L32", UnitKind::Block, 25, "hb"),
            80,
            "alpha_block_shared(x);",
        );
        let b2 = sample_action(
            "extract-3",
            ExtractionActionKind::SubBlockExtract,
            unit("alpha#for@L15-L22", UnitKind::Block, 15, "hb"),
            unit("beta#for@L40-L47", UnitKind::Block, 40, "hb"),
            320,
            "alpha_block_shared(x);",
        );
        assert_eq!(action_block_key(&b1), action_block_key(&b2));
    }

    #[test]
    fn action_block_key_distinguishes_changed_targets_hashes_and_kinds() {
        let base = sample_action(
            "extract-1",
            ExtractionActionKind::SameFileDelegate,
            unit("alpha", UnitKind::Function, 1, "h1"),
            unit("beta", UnitKind::Function, 20, "h1"),
            100,
            "{ alpha(x) }",
        );
        let diff_dup = sample_action(
            "extract-1",
            ExtractionActionKind::SameFileDelegate,
            unit("alpha", UnitKind::Function, 1, "h1"),
            unit("gamma", UnitKind::Function, 20, "h1"),
            100,
            "{ alpha(x) }",
        );
        let diff_hash = sample_action(
            "extract-1",
            ExtractionActionKind::SameFileDelegate,
            unit("alpha", UnitKind::Function, 1, "h2"),
            unit("beta", UnitKind::Function, 20, "h2"),
            100,
            "{ alpha(x) }",
        );
        let diff_kind = sample_action(
            "extract-1",
            ExtractionActionKind::InlineAndRemovePrivate,
            unit("alpha", UnitKind::Function, 1, "h1"),
            unit("beta", UnitKind::Function, 20, "h1"),
            100,
            "{ alpha(x) }",
        );
        assert_ne!(action_block_key(&base), action_block_key(&diff_dup));
        assert_ne!(action_block_key(&base), action_block_key(&diff_hash));
        assert_ne!(action_block_key(&base), action_block_key(&diff_kind));
    }

    #[test]
    fn snapshot_sources_blake3_detects_mutations_and_new_files() {
        let mut snap = BTreeMap::new();
        snap.insert(
            ("demo".to_owned(), "src/lib.rs".to_owned()),
            b"fn a() {}".to_vec(),
        );
        let h1 = snapshot_sources_blake3(&snap);
        assert_eq!(h1, snapshot_sources_blake3(&snap));

        snap.insert(
            ("demo".to_owned(), "src/lib.rs".to_owned()),
            b"fn a() { }".to_vec(),
        );
        let h2 = snapshot_sources_blake3(&snap);
        assert_ne!(h1, h2);

        snap.insert(
            ("demo".to_owned(), "src/shared.rs".to_owned()),
            b"pub fn s() {}".to_vec(),
        );
        let h3 = snapshot_sources_blake3(&snap);
        assert_ne!(h2, h3);
    }
}
