//! Extraction plan execution: dry-run, apply, and optimistic batch verification with
//! binary-search bisection rollback.
//!
//! With verification enabled, all `K` actions are first applied together and verified
//! once. If that batch fails, the group is split in half and each half is settled
//! recursively against the already-accepted state, so every independently valid action
//! is kept and only failing actions are rolled back byte-for-byte, in `O(f log K)`
//! verification runs for `f` failing actions (1 run when everything passes).
//!
//! Safety: before a group writes anything, every destination path is checked (relative,
//! no `..`, no symlinked component) and its on-disk bytes must equal original + accepted
//! edits (or be absent for unscanned, newly created files); otherwise the group fails
//! untouched. Rollback restores exactly the bytes snapshotted right before the write, and
//! a failed rollback halts the whole run with [`ActionStatus::RollbackFailed`].

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::ErrorKind;
use std::path::{Component, Path, PathBuf};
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
    /// Restoring at least one file after a failed write/verification failed. The run was
    /// halted immediately; `unrestored_paths` may hold partially applied edits.
    RollbackFailed {
        error: String,
        unrestored_paths: Vec<String>,
    },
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
            ActionStatus::RollbackFailed {
                error,
                unrestored_paths,
            } => serde_json::json!({
                "status": "rollback-failed",
                "error": error,
                "unrestored_paths": unrestored_paths,
            }),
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

/// Status message for actions left unsettled because an earlier rollback failed.
const NOT_ATTEMPTED: &str = "not attempted: aborted after rollback failure";

/// Apply `actions` with optimistic batching and bisection; also returns the number of
/// verification runs performed.
///
/// Halts as soon as any rollback fails: the failing group is marked
/// [`ActionStatus::RollbackFailed`] and every unsettled action is reported as not attempted.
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
        aborted: false,
    };
    let all: Vec<usize> = (0..actions.len()).collect();
    applier.settle(&all);
    let unsettled = if applier.aborted {
        NOT_ATTEMPTED
    } else {
        "action was not processed"
    };
    let outcomes = actions
        .iter()
        .zip(applier.statuses)
        .map(|(action, status)| {
            outcome(
                action,
                status.unwrap_or_else(|| ActionStatus::Failed(unsettled.to_owned())),
            )
        })
        .collect();
    (outcomes, applier.verify_runs)
}

/// Why applying a group of actions failed.
enum GroupFailure {
    /// Edits could not be rendered (overlap, bad span, unknown repo) or a pre-write safety
    /// check failed (unsafe path, symlink, unexpected on-disk state); nothing touched disk.
    Rejected(String),
    /// Files were written and then restored exactly (write error or failed verification).
    RolledBack(String),
    /// Restoring at least one path failed; disk state is unknown, so the run must halt.
    RollbackFailed {
        error: String,
        unrestored_paths: Vec<String>,
    },
}

/// A candidate file state rendered from original + accepted + group edits.
struct RenderedFile {
    abs_path: PathBuf,
    /// Bytes the file must hold on disk before writing: original + accepted edits, or
    /// `None` when the file was neither scanned nor created by an accepted action.
    expected: Option<String>,
    content: String,
}

/// On-disk state of a destination captured right before a group writes it.
#[derive(Debug)]
enum PreWriteSnapshot {
    Absent,
    Present(Vec<u8>),
}

/// Everything a group write changed, so rollback restores exactly the pre-write state.
#[derive(Default)]
struct WriteJournal {
    /// Files in write order with their snapshot from before the write.
    files: Vec<(PathBuf, PreWriteSnapshot)>,
    /// Directories newly created for those files, parents before children.
    created_dirs: Vec<PathBuf>,
}

struct Applier<'a, 'v> {
    actions: &'a [ExtractionAction],
    ctx: &'a ApplyCtx<'a>,
    verifier: Option<&'v mut dyn Verifier>,
    /// Edits of accepted actions per file; disk always equals original + accepted.
    accepted: BTreeMap<SourceKey, Vec<FileEdit>>,
    statuses: Vec<Option<ActionStatus>>,
    verify_runs: usize,
    /// Set once a rollback failed; no further group is attempted.
    aborted: bool,
}

impl Applier<'_, '_> {
    fn settle(&mut self, group: &[usize]) {
        if self.aborted || group.is_empty() {
            return;
        }
        let (err, rolled_back) = match self.try_group(group) {
            Ok(()) => {
                self.accept(group);
                return;
            }
            Err(GroupFailure::Rejected(err)) => (err, false),
            Err(GroupFailure::RolledBack(err)) => (err, true),
            Err(GroupFailure::RollbackFailed {
                error,
                unrestored_paths,
            }) => {
                self.aborted = true;
                for &idx in group {
                    self.statuses[idx] = Some(ActionStatus::RollbackFailed {
                        error: error.clone(),
                        unrestored_paths: unrestored_paths.clone(),
                    });
                }
                return;
            }
        };
        match group {
            [single] => {
                self.statuses[*single] = Some(if rolled_back {
                    ActionStatus::RolledBack(err)
                } else {
                    ActionStatus::Failed(err)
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
        let rendered = self.render(group).map_err(GroupFailure::Rejected)?;
        let verify_dirs = collect_verify_dirs(self.actions, group, self.ctx.repo_roots)
            .map_err(GroupFailure::Rejected)?;
        // Check every destination before writing any of them.
        let snapshots = rendered
            .iter()
            .map(check_disk_state)
            .collect::<Result<Vec<_>, _>>()
            .map_err(GroupFailure::Rejected)?;
        // Whenever verification is enabled and a group edits or creates any `Cargo.toml`,
        // snapshot `<repo_root>/Cargo.lock` (present or absent) so rollback restores or
        // removes lockfile mutations produced by `cargo check`.
        let lockfile_snapshots = if self.verifier.is_some() {
            let rendered_paths: BTreeSet<&Path> =
                rendered.iter().map(|r| r.abs_path.as_path()).collect();
            snapshot_cargo_lockfiles(self.actions, group, self.ctx.repo_roots, &rendered_paths)
                .map_err(GroupFailure::Rejected)?
        } else {
            Vec::new()
        };

        let mut journal = WriteJournal::default();
        if let Err(err) = write_files(&rendered, snapshots, &mut journal) {
            return Err(rollback(&journal, err));
        }
        journal.files.extend(lockfile_snapshots);

        if let Some(verifier) = self.verifier.as_mut() {
            for dir in &verify_dirs {
                self.verify_runs += 1;
                if let Err(err) = verifier.verify(dir) {
                    return Err(rollback(&journal, err));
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
                let root = self.ctx.repo_roots.get(&key.0).ok_or_else(|| {
                    format!(
                        "refusing to edit repository `{}`: unknown or read-only repository root",
                        key.0
                    )
                })?;
                let abs_path = safe_destination(root, &key.1)?;
                let mut combined: Vec<&FileEdit> = self
                    .accepted
                    .get(&key)
                    .map(|v| v.iter().collect())
                    .unwrap_or_default();
                let original = self.ctx.original_sources.get(&key).map(String::as_str);
                let expected = if original.is_some() || !combined.is_empty() {
                    Some(apply_file_edits(original, &combined)?)
                } else {
                    None
                };
                combined.extend(edits);
                let content = apply_file_edits(original, &combined)?;
                Ok(RenderedFile {
                    abs_path,
                    expected,
                    content,
                })
            })
            .collect()
    }
}

/// Collect the unique writable repository roots touched by every edit in `group`.
///
/// Fails with a clear error if any edit targets a repository missing from `repo_roots`
/// (acting as a defense-in-depth guard against writing to read-only dependencies).
fn collect_verify_dirs(
    actions: &[ExtractionAction],
    group: &[usize],
    repo_roots: &BTreeMap<String, PathBuf>,
) -> Result<BTreeSet<PathBuf>, String> {
    let mut dirs = BTreeSet::new();
    for &idx in group {
        for edit in &actions[idx].edits {
            let root = repo_roots.get(&edit.repo).ok_or_else(|| {
                format!(
                    "refusing to verify or edit repository `{}`: unknown or read-only repository root",
                    edit.repo
                )
            })?;
            dirs.insert(root.clone());
        }
    }
    Ok(dirs)
}

fn is_cargo_manifest_path(rel_path: &str) -> bool {
    Path::new(rel_path)
        .file_name()
        .and_then(|name| name.to_str())
        == Some("Cargo.toml")
}

/// Snapshot `<repo_root>/Cargo.lock` for every repository in `group` whose edits touch or
/// create any `Cargo.toml` file (unless `Cargo.lock` is already in `rendered_paths`).
fn snapshot_cargo_lockfiles(
    actions: &[ExtractionAction],
    group: &[usize],
    repo_roots: &BTreeMap<String, PathBuf>,
    rendered_paths: &BTreeSet<&Path>,
) -> Result<Vec<(PathBuf, PreWriteSnapshot)>, String> {
    let mut manifest_roots = BTreeSet::new();
    for &idx in group {
        for edit in &actions[idx].edits {
            if is_cargo_manifest_path(&edit.path)
                && let Some(root) = repo_roots.get(&edit.repo)
            {
                manifest_roots.insert(root.clone());
            }
        }
    }
    let mut snapshots = Vec::with_capacity(manifest_roots.len());
    for root in manifest_roots {
        let lock_path = safe_destination(&root, "Cargo.lock")?;
        if rendered_paths.contains(lock_path.as_path()) {
            continue;
        }
        let snapshot = read_snapshot(&lock_path)?;
        snapshots.push((lock_path, snapshot));
    }
    Ok(snapshots)
}

/// Resolve `rel` under `root`, rejecting absolute paths and `..` components, and refusing
/// to write through any existing symlink between `root` and the destination (inclusive).
fn safe_destination(root: &Path, rel: &str) -> Result<PathBuf, String> {
    let mut parts = Vec::new();
    for component in Path::new(rel).components() {
        match component {
            Component::Normal(part) => parts.push(part),
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "refusing unsafe destination path `{rel}`: must be relative to the repository root without `..`"
                ));
            }
        }
    }
    if parts.is_empty() {
        return Err(format!("refusing empty destination path `{rel}`"));
    }
    let mut abs_path = root.to_path_buf();
    let mut exists = true;
    for part in parts {
        abs_path.push(part);
        if !exists {
            continue;
        }
        match fs::symlink_metadata(&abs_path) {
            Ok(meta) if meta.file_type().is_symlink() => {
                return Err(format!(
                    "refusing to write through symlink: {}",
                    abs_path.display()
                ));
            }
            Ok(_) => {}
            Err(e) if e.kind() == ErrorKind::NotFound => exists = false,
            Err(e) => return Err(format!("failed to inspect {}: {e}", abs_path.display())),
        }
    }
    Ok(abs_path)
}

fn read_snapshot(path: &Path) -> Result<PreWriteSnapshot, String> {
    match fs::read(path) {
        Ok(bytes) => Ok(PreWriteSnapshot::Present(bytes)),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(PreWriteSnapshot::Absent),
        Err(e) => Err(format!(
            "failed to read {} before writing: {e}",
            path.display()
        )),
    }
}

/// Snapshot `file`'s destination, refusing unless disk holds exactly the expected state.
fn check_disk_state(file: &RenderedFile) -> Result<PreWriteSnapshot, String> {
    let snapshot = read_snapshot(&file.abs_path)?;
    match (&file.expected, &snapshot) {
        (None, PreWriteSnapshot::Absent) => Ok(snapshot),
        (None, PreWriteSnapshot::Present(_)) => Err(format!(
            "destination already exists on disk outside scanned sources: {}",
            file.abs_path.display()
        )),
        (Some(expected), PreWriteSnapshot::Present(bytes)) if bytes == expected.as_bytes() => {
            Ok(snapshot)
        }
        (Some(_), _) => Err(format!(
            "file modified on disk since scanning: {}",
            file.abs_path.display()
        )),
    }
}

/// Ancestors of `dir` (inclusive) that do not exist yet, parents first.
fn missing_dirs(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut missing = Vec::new();
    let mut current = Some(dir);
    while let Some(path) = current {
        match fs::symlink_metadata(path) {
            Ok(_) => break,
            Err(e) if e.kind() == ErrorKind::NotFound => {
                missing.push(path.to_path_buf());
                current = path.parent();
            }
            Err(e) => return Err(format!("failed to inspect {}: {e}", path.display())),
        }
    }
    missing.reverse();
    Ok(missing)
}

fn write_files(
    rendered: &[RenderedFile],
    snapshots: Vec<PreWriteSnapshot>,
    journal: &mut WriteJournal,
) -> Result<(), String> {
    for (file, snapshot) in rendered.iter().zip(snapshots) {
        if let Some(parent) = file.abs_path.parent() {
            journal.created_dirs.extend(missing_dirs(parent)?);
            fs::create_dir_all(parent).map_err(|e| {
                format!(
                    "failed to create parent dir for {}: {e}",
                    file.abs_path.display()
                )
            })?;
        }
        journal.files.push((file.abs_path.clone(), snapshot));
        fs::write(&file.abs_path, &file.content)
            .map_err(|e| format!("failed to write {}: {e}", file.abs_path.display()))?;
    }
    Ok(())
}

fn restore_snapshot(path: &Path, snapshot: &PreWriteSnapshot) -> Result<(), String> {
    match snapshot {
        PreWriteSnapshot::Absent => match fs::remove_file(path) {
            Ok(()) => Ok(()),
            Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
            Err(e) => Err(format!("failed to remove {}: {e}", path.display())),
        },
        PreWriteSnapshot::Present(bytes) => {
            fs::write(path, bytes).map_err(|e| format!("failed to restore {}: {e}", path.display()))
        }
    }
}

/// Restore every journaled file to its pre-write snapshot and remove newly created
/// directories that are empty again. Any restore failure yields `RollbackFailed`.
fn rollback(journal: &WriteJournal, err: String) -> GroupFailure {
    let mut errors = Vec::new();
    let mut unrestored = BTreeSet::new();
    for (path, snapshot) in journal.files.iter().rev() {
        if let Err(e) = restore_snapshot(path, snapshot) {
            errors.push(e);
            unrestored.insert(path.display().to_string());
        }
    }
    for dir in journal.created_dirs.iter().rev() {
        match fs::remove_dir(dir) {
            Ok(()) => {}
            Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::DirectoryNotEmpty) => {}
            Err(e) => {
                errors.push(format!(
                    "failed to remove created directory {}: {e}",
                    dir.display()
                ));
                unrestored.insert(dir.display().to_string());
            }
        }
    }
    if errors.is_empty() {
        GroupFailure::RolledBack(err)
    } else {
        GroupFailure::RollbackFailed {
            error: format!("{err}\nrollback errors:\n{}", errors.join("\n")),
            unrestored_paths: unrestored.into_iter().collect(),
        }
    }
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
            role: Default::default(),
            visibility: Default::default(),
            package_name: None,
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

    /// A temp repo `demo` whose `src/lib.rs` holds `ORIGINAL`, as scanned.
    struct Fixture {
        dir: TempDir,
        repo_roots: BTreeMap<String, PathBuf>,
        original_sources: BTreeMap<SourceKey, String>,
    }

    impl Fixture {
        fn new(label: &str) -> Self {
            let dir = TempDir::new(label);
            fs::write(dir.0.join("src/lib.rs"), ORIGINAL).unwrap();
            let repo_roots = BTreeMap::from([("demo".to_owned(), dir.0.clone())]);
            let original_sources = BTreeMap::from([(
                ("demo".to_owned(), "src/lib.rs".to_owned()),
                ORIGINAL.to_owned(),
            )]);
            Self {
                dir,
                repo_roots,
                original_sources,
            }
        }

        fn path(&self, rel: &str) -> PathBuf {
            self.dir.0.join(rel)
        }

        fn apply(
            &self,
            actions: &[ExtractionAction],
            verifier: Option<&mut dyn Verifier>,
        ) -> (Vec<ActionStatus>, usize) {
            let ctx = ApplyCtx {
                repo_roots: &self.repo_roots,
                original_sources: &self.original_sources,
            };
            let (outcomes, runs) = apply_actions(actions, &ctx, verifier);
            (outcomes.into_iter().map(|o| o.status).collect(), runs)
        }
    }

    fn run(actions: &[ExtractionAction]) -> (Vec<ActionStatus>, usize, String) {
        let fixture = Fixture::new("bisect");
        let mut verifier = MarkerVerifier::default();
        let (statuses, runs) = fixture.apply(actions, Some(&mut verifier));
        assert_eq!(runs, verifier.calls);
        let content = fs::read_to_string(fixture.path("src/lib.rs")).unwrap();
        (statuses, runs, content)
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

    #[test]
    fn rollback_failed_json_schema() {
        let o = ActionOutcome {
            id: "extract-1".to_owned(),
            summary: "s".to_owned(),
            status: ActionStatus::RollbackFailed {
                error: "e".to_owned(),
                unrestored_paths: vec!["/r/src/lib.rs".to_owned()],
            },
        };
        assert_eq!(
            o.to_json(),
            serde_json::json!({
                "id": "extract-1",
                "summary": "s",
                "status": "rollback-failed",
                "error": "e",
                "unrestored_paths": ["/r/src/lib.rs"],
            })
        );
    }

    /// Action creating `src/vein_shared.rs` (never scanned) and delegating slot 0 to it.
    fn create_shared_action() -> ExtractionAction {
        let mut create = action(0, "ok0");
        create.edits.push(FileEdit {
            repo: "demo".to_owned(),
            path: "src/vein_shared.rs".to_owned(),
            kind: FileEditKind::CreateOrAppendFile,
            start_byte: 0,
            end_byte: 0,
            replacement: "pub fn shared() {}\n".to_owned(),
            description: String::new(),
        });
        create
    }

    #[test]
    fn new_file_creation_refuses_to_clobber_unscanned_existing_file() {
        let fixture = Fixture::new("clobber");
        let shared = fixture.path("src/vein_shared.rs");
        fs::write(&shared, "SENTINEL: hand-written, excluded from scan\n").unwrap();
        let mut verifier = MarkerVerifier::default();

        let (statuses, runs) = fixture.apply(&[create_shared_action()], Some(&mut verifier));

        assert_eq!(runs, 0);
        assert!(
            matches!(&statuses[0], ActionStatus::Failed(e) if e.contains("already exists") && e.contains("vein_shared.rs")),
            "{statuses:?}"
        );
        assert_eq!(
            fs::read_to_string(&shared).unwrap(),
            "SENTINEL: hand-written, excluded from scan\n"
        );
        assert_eq!(
            fs::read_to_string(fixture.path("src/lib.rs")).unwrap(),
            ORIGINAL
        );
    }

    #[test]
    fn new_file_is_removed_with_its_new_directory_on_rollback() {
        let fixture = Fixture::new("new-dir");
        let mut create = create_shared_action();
        create.edits[1].path = "src/gen/deep/vein_shared.rs".to_owned();
        create.edits[0].replacement = "BAD0".to_owned();
        let mut verifier = MarkerVerifier::default();

        let (statuses, _) = fixture.apply(&[create], Some(&mut verifier));

        assert!(
            matches!(statuses[0], ActionStatus::RolledBack(_)),
            "{statuses:?}"
        );
        assert!(!fixture.path("src/gen").exists());
        assert_eq!(
            fs::read_to_string(fixture.path("src/lib.rs")).unwrap(),
            ORIGINAL
        );
    }

    #[test]
    fn file_modified_on_disk_after_scan_is_not_overwritten() {
        let fixture = Fixture::new("modified");
        let lib = fixture.path("src/lib.rs");
        let edited = format!("{ORIGINAL}// edited after scan\n");
        fs::write(&lib, &edited).unwrap();
        let mut verifier = MarkerVerifier::default();

        let (statuses, runs) = fixture.apply(&[action(1, "ok1")], Some(&mut verifier));

        assert_eq!(runs, 0);
        assert!(
            matches!(&statuses[0], ActionStatus::Failed(e) if e.contains("modified on disk")),
            "{statuses:?}"
        );
        assert_eq!(fs::read_to_string(&lib).unwrap(), edited);
    }

    #[test]
    fn unsafe_destination_paths_are_rejected_before_writing() {
        let fixture = Fixture::new("unsafe");
        let mut escape = create_shared_action();
        escape.edits[1].path = "../escape.rs".to_owned();
        let mut absolute = create_shared_action();
        absolute.edits[1].path = fixture.path("abs.rs").display().to_string();

        let (statuses, _) = fixture.apply(&[escape], None);
        assert!(
            matches!(&statuses[0], ActionStatus::Failed(e) if e.contains("unsafe destination"))
        );
        let (statuses, _) = fixture.apply(&[absolute], None);
        assert!(
            matches!(&statuses[0], ActionStatus::Failed(e) if e.contains("unsafe destination"))
        );
        assert!(!fixture.dir.0.parent().unwrap().join("escape.rs").exists());
        assert!(!fixture.path("abs.rs").exists());
        assert_eq!(
            fs::read_to_string(fixture.path("src/lib.rs")).unwrap(),
            ORIGINAL
        );
    }

    #[cfg(unix)]
    #[test]
    fn symlinked_destination_component_is_rejected() {
        let fixture = Fixture::new("symlink");
        let outside = TempDir::new("symlink-target");
        std::os::unix::fs::symlink(&outside.0, fixture.path("src/linked")).unwrap();
        let mut create = create_shared_action();
        create.edits[1].path = "src/linked/vein_shared.rs".to_owned();

        let (statuses, _) = fixture.apply(&[create], None);

        assert!(
            matches!(&statuses[0], ActionStatus::Failed(e) if e.contains("symlink")),
            "{statuses:?}"
        );
        assert!(!outside.0.join("src/vein_shared.rs").exists());
        assert!(!outside.0.join("vein_shared.rs").exists());
    }

    /// Behaves like [`MarkerVerifier`] except on call `sabotage_on`, where it replaces
    /// `src/lib.rs` with a directory and fails, so restoring that file cannot succeed.
    struct SabotageVerifier {
        calls: usize,
        sabotage_on: usize,
    }

    impl Verifier for SabotageVerifier {
        fn verify(&mut self, dir: &Path) -> Result<(), String> {
            self.calls += 1;
            let lib = dir.join("src/lib.rs");
            if self.calls == self.sabotage_on {
                fs::remove_file(&lib).unwrap();
                fs::create_dir(&lib).unwrap();
                return Err("sabotaged".to_owned());
            }
            if fs::read_to_string(&lib).unwrap().contains("BAD") {
                Err("marker found".to_owned())
            } else {
                Ok(())
            }
        }
    }

    fn assert_rollback_failed(status: &ActionStatus, lib: &Path) {
        let lib = lib.display().to_string();
        assert!(
            matches!(
                status,
                ActionStatus::RollbackFailed { error, unrestored_paths }
                    if error.contains("sabotaged") && unrestored_paths == &vec![lib.clone()]
            ),
            "{status:?}"
        );
    }

    #[test]
    fn rollback_failure_halts_without_bisecting() {
        let fixture = Fixture::new("rollback-fail");
        let actions: Vec<_> = (0..4).map(|i| action(i, &format!("ok{i}"))).collect();
        let mut verifier = SabotageVerifier {
            calls: 0,
            sabotage_on: 1,
        };

        let (statuses, runs) = fixture.apply(&actions, Some(&mut verifier));

        assert_eq!(runs, 1);
        assert_eq!(verifier.calls, 1);
        let lib = fixture.path("src/lib.rs");
        for status in &statuses {
            assert_rollback_failed(status, &lib);
        }
    }

    #[test]
    fn rollback_failure_in_subgroup_keeps_accepted_and_skips_rest() {
        let fixture = Fixture::new("rollback-fail-sub");
        let actions = vec![
            action(0, "ok0"),
            action(1, "BAD1"),
            action(2, "ok2"),
            action(3, "ok3"),
        ];
        // batch(fail) -> [0,1](fail) -> [0](pass) -> [1](sabotaged rollback) -> halt
        let mut verifier = SabotageVerifier {
            calls: 0,
            sabotage_on: 4,
        };

        let (statuses, runs) = fixture.apply(&actions, Some(&mut verifier));

        assert_eq!(runs, 4);
        assert_eq!(statuses[0], ActionStatus::AppliedVerified);
        assert_rollback_failed(&statuses[1], &fixture.path("src/lib.rs"));
        for status in &statuses[2..] {
            assert_eq!(*status, ActionStatus::Failed(NOT_ATTEMPTED.to_owned()));
        }
    }

    #[derive(Default)]
    struct RecordingVerifier {
        visited: Vec<PathBuf>,
        fail_dir: Option<PathBuf>,
    }

    impl Verifier for RecordingVerifier {
        fn verify(&mut self, dir: &Path) -> Result<(), String> {
            self.visited.push(dir.to_path_buf());
            if self.fail_dir.as_deref() == Some(dir) {
                Err(format!("failed in {}", dir.display()))
            } else {
                Ok(())
            }
        }
    }

    #[test]
    fn multi_repo_action_verifies_every_edited_repo_and_rolls_back_all() {
        let alpha = TempDir::new("multi-alpha");
        let beta = TempDir::new("multi-beta");
        fs::write(alpha.0.join("src/lib.rs"), ORIGINAL).unwrap();
        fs::write(beta.0.join("src/lib.rs"), ORIGINAL).unwrap();

        let repo_roots = BTreeMap::from([
            ("alpha".to_owned(), alpha.0.clone()),
            ("beta".to_owned(), beta.0.clone()),
        ]);
        let original_sources = BTreeMap::from([
            (
                ("alpha".to_owned(), "src/lib.rs".to_owned()),
                ORIGINAL.to_owned(),
            ),
            (
                ("beta".to_owned(), "src/lib.rs".to_owned()),
                ORIGINAL.to_owned(),
            ),
        ]);

        // canonical.repo is "alpha", while edits touch BOTH "alpha" and "beta".
        let mut cross_action = action(0, "ok0");
        cross_action.canonical.repo = "alpha".to_owned();
        cross_action.edits[0].repo = "alpha".to_owned();
        cross_action.edits.push(FileEdit {
            repo: "beta".to_owned(),
            path: "src/lib.rs".to_owned(),
            kind: FileEditKind::ReplaceSpan,
            start_byte: 0,
            end_byte: 5,
            replacement: "ok0".to_owned(),
            description: String::new(),
        });

        let ctx = ApplyCtx {
            repo_roots: &repo_roots,
            original_sources: &original_sources,
        };

        // Failure in `beta` rolls back both `alpha` and `beta`.
        let mut failing_verifier = RecordingVerifier {
            visited: Vec::new(),
            fail_dir: Some(beta.0.clone()),
        };
        let (outcomes, runs) = apply_actions(
            std::slice::from_ref(&cross_action),
            &ctx,
            Some(&mut failing_verifier),
        );
        assert!(matches!(outcomes[0].status, ActionStatus::RolledBack(_)));
        assert_eq!(runs, failing_verifier.visited.len());
        assert!(failing_verifier.visited.contains(&beta.0));
        assert_eq!(
            fs::read_to_string(alpha.0.join("src/lib.rs")).unwrap(),
            ORIGINAL
        );
        assert_eq!(
            fs::read_to_string(beta.0.join("src/lib.rs")).unwrap(),
            ORIGINAL
        );

        // Passing verification visits BOTH `alpha` and `beta` (never only canonical.repo).
        let mut ok_verifier = RecordingVerifier::default();
        let (outcomes, runs) = apply_actions(&[cross_action], &ctx, Some(&mut ok_verifier));
        assert_eq!(outcomes[0].status, ActionStatus::AppliedVerified);
        assert_eq!(runs, 2);
        let visited_set: BTreeSet<PathBuf> = ok_verifier.visited.into_iter().collect();
        assert_eq!(
            visited_set,
            BTreeSet::from([alpha.0.clone(), beta.0.clone()])
        );
    }

    #[test]
    fn refuses_to_edit_repo_missing_from_repo_roots_read_only_guard() {
        let fixture = Fixture::new("ro-dep");
        let dep_dir = TempDir::new("ro-dep-ext");
        fs::write(dep_dir.0.join("src/lib.rs"), ORIGINAL).unwrap();

        // Action edits both writable `demo` and read-only `dep:cargo:ext@0.1.0` (absent from repo_roots).
        let mut bad = action(0, "ok0");
        bad.edits.push(FileEdit {
            repo: "dep:cargo:ext@0.1.0".to_owned(),
            path: "src/lib.rs".to_owned(),
            kind: FileEditKind::ReplaceSpan,
            start_byte: 0,
            end_byte: 5,
            replacement: "hack".to_owned(),
            description: String::new(),
        });

        let mut verifier = MarkerVerifier::default();
        let (statuses, runs) = fixture.apply(&[bad], Some(&mut verifier));
        assert_eq!(runs, 0);
        assert!(
            matches!(&statuses[0], ActionStatus::Failed(e) if e.contains("dep:cargo:ext@0.1.0")),
            "{statuses:?}"
        );
        // Writable `demo` was untouched too because rejection happened pre-write.
        assert_eq!(
            fs::read_to_string(fixture.path("src/lib.rs")).unwrap(),
            ORIGINAL
        );
        assert_eq!(
            fs::read_to_string(dep_dir.0.join("src/lib.rs")).unwrap(),
            ORIGINAL
        );
    }

    /// Simulates `cargo check` mutating or creating `Cargo.lock` before failing.
    struct LockMutatingVerifier {
        lock_content: String,
        should_fail: bool,
    }

    impl Verifier for LockMutatingVerifier {
        fn verify(&mut self, dir: &Path) -> Result<(), String> {
            fs::write(dir.join("Cargo.lock"), &self.lock_content).unwrap();
            if self.should_fail {
                Err("simulated cargo check failure".to_owned())
            } else {
                Ok(())
            }
        }
    }

    #[test]
    fn cargo_lock_is_restored_or_removed_on_failed_verify_rollback() {
        let manifest_orig = "[workspace]\nmembers = []\n";
        let lock_orig = "# original lockfile\nversion = 4\n";

        // Case 1: existing Cargo.lock is restored byte-for-byte on rollback.
        let mut fixture = Fixture::new("lock-present");
        fs::write(fixture.path("Cargo.toml"), manifest_orig).unwrap();
        fs::write(fixture.path("Cargo.lock"), lock_orig).unwrap();
        fixture.original_sources.insert(
            ("demo".to_owned(), "Cargo.toml".to_owned()),
            manifest_orig.to_owned(),
        );
        let mut edit_manifest = action(0, "ok0");
        edit_manifest.edits.push(FileEdit {
            repo: "demo".to_owned(),
            path: "Cargo.toml".to_owned(),
            kind: FileEditKind::EnsureLine,
            start_byte: 0,
            end_byte: 0,
            replacement: "# added by action".to_owned(),
            description: String::new(),
        });

        let mut verifier = LockMutatingVerifier {
            lock_content: "# dirty lockfile from failed cargo check\n".to_owned(),
            should_fail: true,
        };
        let (statuses, runs) = fixture.apply(&[edit_manifest], Some(&mut verifier));
        assert_eq!(runs, 1);
        assert!(matches!(statuses[0], ActionStatus::RolledBack(_)));
        assert_eq!(
            fs::read_to_string(fixture.path("Cargo.lock")).unwrap(),
            lock_orig
        );
        assert_eq!(
            fs::read_to_string(fixture.path("Cargo.toml")).unwrap(),
            manifest_orig
        );

        // Case 2: absent Cargo.lock created during failed verify is deleted cleanly,
        // and newly created crate directories (`crates/new-lib/src`, `crates/new-lib`, `crates`)
        // are removed cleanly on rollback.
        let mut fixture = Fixture::new("lock-absent-new-crate");
        fs::write(fixture.path("Cargo.toml"), manifest_orig).unwrap();
        fixture.original_sources.insert(
            ("demo".to_owned(), "Cargo.toml".to_owned()),
            manifest_orig.to_owned(),
        );
        let mut new_crate_action = action(0, "ok0");
        new_crate_action.edits.push(FileEdit {
            repo: "demo".to_owned(),
            path: "crates/new-lib/Cargo.toml".to_owned(),
            kind: FileEditKind::CreateOrAppendFile,
            start_byte: 0,
            end_byte: 0,
            replacement: "[package]\nname = \"new-lib\"\nversion = \"0.1.0\"\n".to_owned(),
            description: String::new(),
        });
        new_crate_action.edits.push(FileEdit {
            repo: "demo".to_owned(),
            path: "crates/new-lib/src/lib.rs".to_owned(),
            kind: FileEditKind::CreateOrAppendFile,
            start_byte: 0,
            end_byte: 0,
            replacement: "pub mod vein_shared;\n".to_owned(),
            description: String::new(),
        });
        new_crate_action.edits.push(FileEdit {
            repo: "demo".to_owned(),
            path: "crates/new-lib/src/vein_shared.rs".to_owned(),
            kind: FileEditKind::CreateOrAppendFile,
            start_byte: 0,
            end_byte: 0,
            replacement: "pub fn shared() {}\n".to_owned(),
            description: String::new(),
        });

        let mut verifier = LockMutatingVerifier {
            lock_content: "# generated by cargo check\n".to_owned(),
            should_fail: true,
        };
        let (statuses, runs) = fixture.apply(&[new_crate_action], Some(&mut verifier));
        assert_eq!(runs, 1);
        assert!(matches!(statuses[0], ActionStatus::RolledBack(_)));
        assert!(!fixture.path("Cargo.lock").exists());
        assert!(!fixture.path("crates/new-lib/src/vein_shared.rs").exists());
        assert!(!fixture.path("crates/new-lib/src/lib.rs").exists());
        assert!(!fixture.path("crates/new-lib/Cargo.toml").exists());
        assert!(!fixture.path("crates/new-lib/src").exists());
        assert!(!fixture.path("crates/new-lib").exists());
        assert!(!fixture.path("crates").exists());
        assert_eq!(
            fs::read_to_string(fixture.path("src/lib.rs")).unwrap(),
            ORIGINAL
        );
    }
}
