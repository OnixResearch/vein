//! Extraction plan execution: dry-run, apply, and optimistic batch verification with
//! binary-search bisection rollback.
//!
//! With verification enabled, all `K` actions are first applied together and verified
//! once. If that batch fails, the group is split in half and each half is settled
//! recursively against the already-accepted state, so every independently valid action
//! is kept and only failing actions are rolled back byte-for-byte, in `O(f log K)`
//! verification runs for `f` failing actions (1 run when everything passes).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::process::Command;

use vein_core::extract::{ExtractionAction, ExtractionPlan, FileEdit, SourceKey, apply_file_edits};

use crate::cli::{ExtractMode, VerifyMode};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ActionStatus {
    DryRun,
    AppliedUnverified,
    AppliedVerified,
    RolledBack(String),
    Failed(String),
}

#[derive(Debug, Clone)]
pub struct ActionOutcome {
    pub id: String,
    pub summary: String,
    pub status: ActionStatus,
}

impl ActionOutcome {
    pub fn to_json(&self) -> serde_json::Value {
        let mut value = serde_json::json!({
            "id": self.id,
            "summary": self.summary,
        });
        let extra = match &self.status {
            ActionStatus::DryRun => serde_json::json!({ "status": "dry-run" }),
            ActionStatus::AppliedUnverified => {
                serde_json::json!({ "status": "applied", "verified": false })
            }
            ActionStatus::AppliedVerified => {
                serde_json::json!({ "status": "applied", "verified": true })
            }
            ActionStatus::RolledBack(err) => {
                serde_json::json!({ "status": "rolled-back", "error": err })
            }
            ActionStatus::Failed(err) => serde_json::json!({ "status": "failed", "error": err }),
        };
        if let (Some(obj), serde_json::Value::Object(extra)) = (value.as_object_mut(), extra) {
            obj.extend(extra);
        }
        value
    }
}

/// Runs a verification step in a repository root.
pub trait Verifier {
    fn verify(&mut self, working_dir: &Path) -> Result<(), String>;
}

/// Verifier backed by `cargo check --all-targets` or a custom `sh -c` command.
struct CommandVerifier<'a> {
    mode: &'a VerifyMode,
}

impl Verifier for CommandVerifier<'_> {
    fn verify(&mut self, working_dir: &Path) -> Result<(), String> {
        let output = match self.mode {
            VerifyMode::Off => return Ok(()),
            VerifyMode::CargoCheck => Command::new("cargo")
                .args(["check", "--all-targets"])
                .current_dir(working_dir)
                .output()
                .map_err(|e| format!("failed to spawn `cargo check --all-targets`: {e}"))?,
            VerifyMode::CustomCommand(cmd) => Command::new("sh")
                .args(["-c", cmd])
                .current_dir(working_dir)
                .output()
                .map_err(|e| format!("failed to spawn verify command `{cmd}`: {e}"))?,
        };
        if output.status.success() {
            return Ok(());
        }
        let stderr = String::from_utf8_lossy(&output.stderr);
        let snippet = stderr.lines().take(8).collect::<Vec<_>>().join("\n");
        Err(format!(
            "verification exited with {}:\n{snippet}",
            output.status
        ))
    }
}

/// Filesystem context shared by every action.
pub struct ApplyCtx<'a> {
    pub repo_roots: &'a BTreeMap<String, PathBuf>,
    pub original_sources: &'a BTreeMap<SourceKey, String>,
}

/// Execute `plan` according to `mode`, returning one outcome per action in plan order.
pub fn execute_plan(
    plan: &ExtractionPlan,
    mode: ExtractMode,
    verify_mode: &VerifyMode,
    ctx: &ApplyCtx<'_>,
) -> Vec<ActionOutcome> {
    if mode != ExtractMode::Apply {
        return plan
            .actions
            .iter()
            .map(|a| outcome(a, ActionStatus::DryRun))
            .collect();
    }
    let mut command_verifier = CommandVerifier { mode: verify_mode };
    let verifier: Option<&mut dyn Verifier> = match verify_mode {
        VerifyMode::Off => None,
        VerifyMode::CargoCheck | VerifyMode::CustomCommand(_) => Some(&mut command_verifier),
    };
    apply_actions(&plan.actions, ctx, verifier).0
}

fn outcome(action: &ExtractionAction, status: ActionStatus) -> ActionOutcome {
    ActionOutcome {
        id: action.id.clone(),
        summary: action.summary.clone(),
        status,
    }
}

/// Apply `actions` with optimistic batching and bisection; also returns the number of
/// verification runs performed.
pub fn apply_actions(
    actions: &[ExtractionAction],
    ctx: &ApplyCtx<'_>,
    verifier: Option<&mut dyn Verifier>,
) -> (Vec<ActionOutcome>, usize) {
    let mut applier = Applier {
        actions,
        ctx,
        verifier,
        accepted: BTreeMap::new(),
        statuses: vec![None; actions.len()],
        verify_runs: 0,
    };
    let all: Vec<usize> = (0..actions.len()).collect();
    applier.settle(&all);
    let outcomes = actions
        .iter()
        .zip(applier.statuses)
        .map(|(action, status)| {
            outcome(
                action,
                status
                    .unwrap_or_else(|| ActionStatus::Failed("action was not processed".to_owned())),
            )
        })
        .collect();
    (outcomes, applier.verify_runs)
}

/// Why applying a group of actions failed.
enum GroupFailure {
    /// Edits could not be rendered (overlap, bad span, unknown repo); nothing touched disk.
    Render(String),
    /// Files were written and then restored (write error or failed verification).
    RolledBack(String),
}

/// A candidate file state rendered from original + accepted + group edits.
struct RenderedFile {
    key: SourceKey,
    abs_path: PathBuf,
    content: String,
}

struct Applier<'a, 'v> {
    actions: &'a [ExtractionAction],
    ctx: &'a ApplyCtx<'a>,
    verifier: Option<&'v mut dyn Verifier>,
    /// Edits of accepted actions per file; disk always equals original + accepted.
    accepted: BTreeMap<SourceKey, Vec<FileEdit>>,
    statuses: Vec<Option<ActionStatus>>,
    verify_runs: usize,
}

impl Applier<'_, '_> {
    fn settle(&mut self, group: &[usize]) {
        let failure = match self.try_group(group) {
            Ok(()) => {
                self.accept(group);
                return;
            }
            Err(failure) => failure,
        };
        match group {
            [] => {}
            [single] => {
                self.statuses[*single] = Some(match failure {
                    GroupFailure::Render(err) => ActionStatus::Failed(err),
                    GroupFailure::RolledBack(err) => ActionStatus::RolledBack(err),
                });
            }
            _ => {
                let (left, right) = group.split_at(group.len() / 2);
                self.settle(left);
                self.settle(right);
            }
        }
    }

    fn accept(&mut self, group: &[usize]) {
        let status = if self.verifier.is_some() {
            ActionStatus::AppliedVerified
        } else {
            ActionStatus::AppliedUnverified
        };
        for &idx in group {
            for edit in &self.actions[idx].edits {
                self.accepted
                    .entry((edit.repo.clone(), edit.path.clone()))
                    .or_default()
                    .push(edit.clone());
            }
            self.statuses[idx] = Some(status.clone());
        }
    }

    fn try_group(&mut self, group: &[usize]) -> Result<(), GroupFailure> {
        if group.is_empty() {
            return Ok(());
        }
        let rendered = self.render(group).map_err(GroupFailure::Render)?;

        if let Err(err) = write_files(&rendered) {
            return Err(GroupFailure::RolledBack(self.restore_with(&rendered, err)));
        }

        let dirs: BTreeSet<PathBuf> = group
            .iter()
            .map(|&idx| {
                self.ctx
                    .repo_roots
                    .get(&self.actions[idx].canonical.repo)
                    .cloned()
                    .unwrap_or_else(|| PathBuf::from("."))
            })
            .collect();
        if let Some(verifier) = self.verifier.as_mut() {
            for dir in &dirs {
                self.verify_runs += 1;
                if let Err(err) = verifier.verify(dir) {
                    return Err(GroupFailure::RolledBack(self.restore_with(&rendered, err)));
                }
            }
        }
        Ok(())
    }

    fn render(&self, group: &[usize]) -> Result<Vec<RenderedFile>, String> {
        let mut new_edits: BTreeMap<SourceKey, Vec<&FileEdit>> = BTreeMap::new();
        for &idx in group {
            for edit in &self.actions[idx].edits {
                new_edits
                    .entry((edit.repo.clone(), edit.path.clone()))
                    .or_default()
                    .push(edit);
            }
        }

        new_edits
            .into_iter()
            .map(|(key, edits)| {
                let root = self
                    .ctx
                    .repo_roots
                    .get(&key.0)
                    .ok_or_else(|| format!("unknown repository root for `{}`", key.0))?;
                let mut combined: Vec<&FileEdit> = self
                    .accepted
                    .get(&key)
                    .map(|v| v.iter().collect())
                    .unwrap_or_default();
                combined.extend(edits);
                let original = self.ctx.original_sources.get(&key).map(String::as_str);
                let content = apply_file_edits(original, &combined)?;
                Ok(RenderedFile {
                    abs_path: root.join(&key.1),
                    key,
                    content,
                })
            })
            .collect()
    }

    /// Restore every file in `touched` to original + accepted state, appending any
    /// restore failures to `err`.
    fn restore_with(&self, touched: &[RenderedFile], err: String) -> String {
        let restore_errors: Vec<String> = touched
            .iter()
            .filter_map(|file| self.restore_file(file).err())
            .collect();
        if restore_errors.is_empty() {
            err
        } else {
            format!("{err}\nrollback errors:\n{}", restore_errors.join("\n"))
        }
    }

    fn restore_file(&self, file: &RenderedFile) -> Result<(), String> {
        let original = self.ctx.original_sources.get(&file.key).map(String::as_str);
        let prior: Vec<&FileEdit> = self
            .accepted
            .get(&file.key)
            .map(|v| v.iter().collect())
            .unwrap_or_default();
        if original.is_none() && prior.is_empty() {
            return match fs::remove_file(&file.abs_path) {
                Ok(()) => Ok(()),
                Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
                Err(e) => Err(format!("failed to remove {}: {e}", file.abs_path.display())),
            };
        }
        let restored = apply_file_edits(original, &prior)?;
        fs::write(&file.abs_path, restored)
            .map_err(|e| format!("failed to restore {}: {e}", file.abs_path.display()))
    }
}

fn write_files(rendered: &[RenderedFile]) -> Result<(), String> {
    for file in rendered {
        if let Some(parent) = file.abs_path.parent() {
            fs::create_dir_all(parent).map_err(|e| {
                format!(
                    "failed to create parent dir for {}: {e}",
                    file.abs_path.display()
                )
            })?;
        }
        fs::write(&file.abs_path, &file.content)
            .map_err(|e| format!("failed to write {}: {e}", file.abs_path.display()))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};
    use vein_core::UnitKind;
    use vein_core::extract::{ExtractionActionKind, FileEditKind};
    use vein_core::index::CodeUnitRef;

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Self {
            let nonce = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let path = std::env::temp_dir().join(format!(
                "vein-runner-{label}-{}-{nonce}",
                std::process::id()
            ));
            fs::create_dir_all(path.join("src")).unwrap();
            Self(path)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    /// Fails whenever `src/lib.rs` contains `BAD`.
    #[derive(Default)]
    struct MarkerVerifier {
        calls: usize,
    }

    impl Verifier for MarkerVerifier {
        fn verify(&mut self, dir: &Path) -> Result<(), String> {
            self.calls += 1;
            let content = fs::read_to_string(dir.join("src/lib.rs")).unwrap();
            if content.contains("BAD") {
                Err("marker found".to_owned())
            } else {
                Ok(())
            }
        }
    }

    const ORIGINAL: &str = "slot0;\nslot1;\nslot2;\nslot3;\n";

    fn unit() -> CodeUnitRef {
        CodeUnitRef {
            repo: "demo".to_owned(),
            path: "src/lib.rs".to_owned(),
            kind: UnitKind::Function,
            symbol: "f".to_owned(),
            start_line: 1,
            end_line: 1,
            line_count: 1,
            token_count: 1,
            blake3: String::new(),
            strict_blake3: String::new(),
            literal_blake3: String::new(),
            is_test: false,
        }
    }

    /// Action replacing `slot{slot}` with `replacement`.
    fn action(slot: usize, replacement: &str) -> ExtractionAction {
        let start = slot * 7;
        ExtractionAction {
            id: format!("extract-{}", slot + 1),
            kind: ExtractionActionKind::SameFileDelegate,
            canonical: unit(),
            duplicate: unit(),
            edits: vec![FileEdit {
                repo: "demo".to_owned(),
                path: "src/lib.rs".to_owned(),
                kind: FileEditKind::ReplaceSpan,
                start_byte: start,
                end_byte: start + 5,
                replacement: replacement.to_owned(),
                description: String::new(),
            }],
            summary: format!("slot {slot}"),
            preview_diff: String::new(),
        }
    }

    fn run(actions: &[ExtractionAction]) -> (Vec<ActionStatus>, usize, String) {
        let dir = TempDir::new("bisect");
        let lib = dir.0.join("src/lib.rs");
        fs::write(&lib, ORIGINAL).unwrap();
        let repo_roots = BTreeMap::from([("demo".to_owned(), dir.0.clone())]);
        let original_sources = BTreeMap::from([(
            ("demo".to_owned(), "src/lib.rs".to_owned()),
            ORIGINAL.to_owned(),
        )]);
        let ctx = ApplyCtx {
            repo_roots: &repo_roots,
            original_sources: &original_sources,
        };
        let mut verifier = MarkerVerifier::default();
        let (outcomes, runs) = apply_actions(actions, &ctx, Some(&mut verifier));
        assert_eq!(runs, verifier.calls);
        let statuses = outcomes.into_iter().map(|o| o.status).collect();
        (statuses, runs, fs::read_to_string(&lib).unwrap())
    }

    #[test]
    fn passing_batch_is_verified_once() {
        let actions: Vec<_> = (0..4).map(|i| action(i, &format!("ok{i}"))).collect();
        let (statuses, runs, content) = run(&actions);
        assert_eq!(runs, 1);
        assert!(statuses.iter().all(|s| *s == ActionStatus::AppliedVerified));
        assert_eq!(content, "ok0;\nok1;\nok2;\nok3;\n");
    }

    #[test]
    fn failing_batch_bisects_and_rolls_back_only_the_bad_action() {
        let actions = vec![
            action(0, "ok0"),
            action(1, "ok1"),
            action(2, "BAD2"),
            action(3, "ok3"),
        ];
        let (statuses, runs, content) = run(&actions);
        // batch(fail) -> [0,1](pass) -> [2,3](fail) -> [2](fail) -> [3](pass)
        assert_eq!(runs, 5);
        assert_eq!(statuses[0], ActionStatus::AppliedVerified);
        assert_eq!(statuses[1], ActionStatus::AppliedVerified);
        assert!(matches!(&statuses[2], ActionStatus::RolledBack(e) if e.contains("marker found")));
        assert_eq!(statuses[3], ActionStatus::AppliedVerified);
        assert_eq!(content, "ok0;\nok1;\nslot2;\nok3;\n");
    }

    #[test]
    fn single_failing_action_rolls_back_byte_for_byte() {
        let (statuses, runs, content) = run(&[action(1, "BAD1")]);
        assert_eq!(runs, 1);
        assert!(matches!(statuses[0], ActionStatus::RolledBack(_)));
        assert_eq!(content, ORIGINAL);
    }

    #[test]
    fn overlapping_actions_fail_without_touching_accepted_edits() {
        let mut overlapping = action(1, "zz");
        overlapping.edits[0].start_byte = 8;
        let (statuses, _, content) = run(&[action(1, "ok1"), overlapping]);
        assert_eq!(statuses[0], ActionStatus::AppliedVerified);
        assert!(matches!(&statuses[1], ActionStatus::Failed(e) if e.contains("overlapping")));
        assert_eq!(content, "slot0;\nok1;\nslot2;\nslot3;\n");
    }

    #[test]
    fn outcome_json_schema_is_stable() {
        let o = |status| ActionOutcome {
            id: "extract-1".to_owned(),
            summary: "s".to_owned(),
            status,
        };
        assert_eq!(
            o(ActionStatus::AppliedVerified).to_json(),
            serde_json::json!({"id": "extract-1", "summary": "s", "status": "applied", "verified": true})
        );
        assert_eq!(
            o(ActionStatus::RolledBack("e".to_owned())).to_json(),
            serde_json::json!({"id": "extract-1", "summary": "s", "status": "rolled-back", "error": "e"})
        );
        assert_eq!(
            o(ActionStatus::DryRun).to_json(),
            serde_json::json!({"id": "extract-1", "summary": "s", "status": "dry-run"})
        );
    }
}
