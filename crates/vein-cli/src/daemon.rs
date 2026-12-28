//! Resident (`<2ms`) Unix-socket guard daemon (`vein daemon`).
//!
//! Keeps [`FleetLeafIndex`] (plus precomputed transitive effect map), [`ValenceProofCache`],
//! [`DriftProbeCache`], and optional [`MnemeDecisionFilter`] hot in RAM, automatically
//! reloading a watched artifact ONLY when its `(mtime, len)` stamp changes on disk.
//!
//! Protocol: newline-delimited JSON RPC (`schema: "vein.daemon.rpc.v1"`):
//! - `{"op":"ping"}` -> `{"ok":true,"schema":"vein.daemon.rpc.v1","fleet_entries":N,"valence_entries":M,"drift_probe_entries":K}`
//! - `{"op":"guard","path":"...","source":"..."}` -> standard `vein guard --json` report
//! - `{"op":"shutdown"}` -> `{"ok":true,"schema":"vein.daemon.rpc.v1","status":"shutting_down"}` and clean exit.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

use clap::Parser;
use vein_core::ca_store::CaArtifactKind;
use vein_core::fleet_index::FleetLeafIndex;
use vein_core::mneme::{MnemeDecisionFilter, parse_mneme_decisions_json};
use vein_core::mneme_guards::CompiledMnemeGuardPack;
use vein_core::valence_cache::ValenceProofCache;

use crate::ca_store::{
    CaDiskStore, MAX_CA_DRIFT_PROBES_BYTES, MAX_CA_FLEET_INDEX_BYTES, MAX_CA_VALENCE_CACHE_BYTES,
    resolve_ca_store_dir,
};
use crate::cache::{DriftProbeCache, default_drift_cache_path};
use crate::guard::{
    GuardEvalInput, default_mneme_guards_path, default_valence_cache_path,
    evaluate_guard_in_memory, load_mneme_compiled_guards_strict,
};

/// Wire schema identifier for `vein daemon` RPC envelopes.
pub const DAEMON_RPC_SCHEMA: &str = "vein.daemon.rpc.v1";

/// Maximum accepted newline-delimited JSON RPC request size (8 MiB).
const MAX_RPC_LINE_BYTES: usize = 8 * 1024 * 1024;

/// Per-connection I/O timeout so a stalled peer cannot wedge the daemon.
const CONNECTION_IO_TIMEOUT: Duration = Duration::from_secs(5);

/// Command-line arguments for `vein daemon`.
#[derive(Debug, Clone, Parser)]
#[command(
    name = "vein daemon",
    about = "Resident (<2ms) Unix-socket guard daemon keeping fleet/Valence/drift caches hot in RAM"
)]
pub struct DaemonArgs {
    /// Unix domain socket path to listen on.
    #[arg(long, value_name = "PATH")]
    pub socket: PathBuf,

    /// Pre-built fleet leaf-crate index JSON (`vein --build-fleet-index`;
    /// falls back to `$VEIN_FLEET_INDEX` when present).
    #[arg(long, value_name = "PATH")]
    pub fleet_index: Option<PathBuf>,

    /// Optional Valence proof-cache JSON (`valence.verification-cache.v1`;
    /// falls back to `$VEIN_VALENCE_CACHE` or `~/.cache/vein/valence-proof-cache.json`).
    #[arg(long, value_name = "PATH")]
    pub valence_cache: Option<PathBuf>,

    /// Optional Lean 4 drift probe cache JSON (`drift-probes-v1.json`;
    /// falls back to `$XDG_CACHE_HOME/vein/drift-probes-v1.json`).
    #[arg(long, value_name = "PATH")]
    pub drift_probes: Option<PathBuf>,

    /// Optional Mneme human-decisions JSON file to suppress rejected seams/drifts.
    #[arg(long, value_name = "PATH")]
    pub mneme_decisions: Option<PathBuf>,

    /// Optional Mneme compiled guards JSON (`mneme-compiled-guards.v1`;
    /// falls back to `$VEIN_MNEME_GUARDS` or `~/.cache/vein/mneme-compiled-guards.json`).
    #[arg(long, value_name = "PATH")]
    pub mneme_guards: Option<PathBuf>,

    /// Path prefix or glob treated as a pure/core scope for `[effect-leak]` checks
    /// (repeatable; `*-core/src/` paths are auto-detected).
    #[arg(long, value_name = "GLOB_OR_PREFIX")]
    pub pure_scope: Vec<String>,

    /// Content-addressed object store directory (`<DIR>/blobs/<blake3>.blob`;
    /// falls back to `$VEIN_CA_STORE` when unset). Watches `vein/refs/<kind>.json`
    /// `(mtime, len)` for hot-reload when explicit asset paths are not provided.
    #[arg(long, value_name = "DIR")]
    pub ca_store: Option<PathBuf>,
}

/// Lightweight `(mtime, len)` file stamp used to avoid disk reads when assets are unchanged.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct FileStamp {
    modified: Option<SystemTime>,
    len: u64,
    #[cfg(unix)]
    ino: u64,
}

impl FileStamp {
    fn of(path: &Path) -> Option<Self> {
        let meta = fs::metadata(path).ok()?;
        if !meta.is_file() {
            return None;
        }
        #[cfg(unix)]
        let ino = {
            use std::os::unix::fs::MetadataExt;
            meta.ino()
        };
        Some(Self {
            modified: meta.modified().ok(),
            len: meta.len(),
            #[cfg(unix)]
            ino,
        })
    }
}

/// Hot in-memory asset paired with its watched on-disk path and `(mtime, len)` stamp.
struct WatchedAsset<T> {
    path: Option<PathBuf>,
    stamp: Option<FileStamp>,
    value: Option<T>,
    reloads: u64,
}

impl<T> WatchedAsset<T> {
    fn empty(path: Option<PathBuf>) -> Self {
        Self {
            path,
            stamp: None,
            value: None,
            reloads: 0,
        }
    }

    /// Load an explicitly requested asset (failing closed if missing or malformed) or an
    /// optional ambient asset (loading softly when present on disk).
    fn load_initial(
        explicit: Option<&Path>,
        ambient: Option<PathBuf>,
        loader: impl Fn(&Path) -> Result<T, String>,
    ) -> Result<Self, String> {
        if let Some(path) = explicit {
            let value = loader(path)?;
            let stamp = FileStamp::of(path);
            return Ok(Self {
                path: Some(path.to_path_buf()),
                stamp,
                value: Some(value),
                reloads: 1,
            });
        }
        let Some(path) = ambient else {
            return Ok(Self::empty(None));
        };
        if let Some(stamp) = FileStamp::of(&path)
            && let Ok(value) = loader(&path)
        {
            return Ok(Self {
                path: Some(path),
                stamp: Some(stamp),
                value: Some(value),
                reloads: 1,
            });
        }
        Ok(Self::empty(Some(path)))
    }

    /// Load an artifact backed by a CA store ref (`vein/refs/<kind>.json`).
    ///
    /// If the ref is absent at startup, returns an empty watcher that hot-reloads as soon as
    /// the ref appears on disk. If the ref is present, verifies and loads it fail-closed.
    fn load_initial_ca(
        ref_path: PathBuf,
        loader: impl Fn() -> Result<Option<T>, String>,
    ) -> Result<Self, String> {
        match fs::symlink_metadata(&ref_path) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Self::empty(Some(ref_path))),
            Err(e) => Err(format!(
                "failed to stat CA artifact ref {}: {e}",
                ref_path.display()
            )),
            Ok(_) => {
                let value = loader()?.ok_or_else(|| {
                    format!(
                        "CA artifact ref {} disappeared during load",
                        ref_path.display()
                    )
                })?;
                let stamp = FileStamp::of(&ref_path);
                Ok(Self {
                    path: Some(ref_path),
                    stamp,
                    value: Some(value),
                    reloads: 1,
                })
            }
        }
    }

    /// Check `stat()` on the watched path and reload ONLY if `(mtime, len)` changed.
    fn refresh_if_changed(&mut self, loader: impl Fn(&Path) -> Result<T, String>) {
        let Some(path) = self.path.as_deref() else {
            return;
        };
        let current = FileStamp::of(path);
        if current == self.stamp {
            return;
        }
        match current {
            None => {
                self.stamp = None;
                self.value = None;
            }
            Some(new_stamp) => {
                // Keep previous valid value if a concurrent writer is mid-update;
                // leaving `stamp` unchanged causes the next request to retry cleanly.
                if let Ok(new_val) = loader(path) {
                    self.stamp = Some(new_stamp);
                    self.value = Some(new_val);
                    self.reloads += 1;
                }
            }
        }
    }

    fn get(&self) -> Option<&T> {
        self.value.as_ref()
    }
}

/// Pre-loaded fleet leaf index paired with its precomputed transitive effect map.
struct HotFleetIndex {
    index: FleetLeafIndex,
    effect_map: BTreeMap<String, (u32, Option<String>)>,
}

impl HotFleetIndex {
    fn load(path: &Path) -> Result<Self, String> {
        let raw = fs::read(path)
            .map_err(|e| format!("failed to read fleet index {}: {e}", path.display()))?;
        Self::from_json_bytes(&raw, &path.display().to_string())
    }

    fn from_json_bytes(raw: &[u8], source_label: &str) -> Result<Self, String> {
        let index = FleetLeafIndex::from_json_bytes(raw)
            .map_err(|e| format!("invalid fleet index {source_label}: {e}"))?;
        let effect_map = index.effect_map();
        Ok(Self { index, effect_map })
    }

    fn load_from_ca(store: &CaDiskStore) -> Result<Option<Self>, String> {
        let Some(raw) =
            store.get_artifact_bytes(CaArtifactKind::FleetIndex, MAX_CA_FLEET_INDEX_BYTES)?
        else {
            return Ok(None);
        };
        let label = store
            .artifact_ref_path(CaArtifactKind::FleetIndex)
            .display()
            .to_string();
        Self::from_json_bytes(&raw, &label).map(Some)
    }
}

fn load_valence_file(path: &Path) -> Result<ValenceProofCache, String> {
    let raw = fs::read(path)
        .map_err(|e| format!("failed to read Valence proof cache {}: {e}", path.display()))?;
    ValenceProofCache::from_json_bytes(&raw)
        .map_err(|e| format!("invalid Valence proof cache {}: {e}", path.display()))
}

fn load_valence_from_ca(store: &CaDiskStore) -> Result<Option<ValenceProofCache>, String> {
    let Some(raw) =
        store.get_artifact_bytes(CaArtifactKind::ValenceCache, MAX_CA_VALENCE_CACHE_BYTES)?
    else {
        return Ok(None);
    };
    ValenceProofCache::from_json_bytes(&raw)
        .map(Some)
        .map_err(|e| format!("invalid CA Valence proof cache: {e}"))
}

fn load_drift_probes_from_ca(store: &CaDiskStore) -> Result<Option<DriftProbeCache>, String> {
    let Some(raw) =
        store.get_artifact_bytes(CaArtifactKind::DriftProbes, MAX_CA_DRIFT_PROBES_BYTES)?
    else {
        return Ok(None);
    };
    let label = store
        .artifact_ref_path(CaArtifactKind::DriftProbes)
        .display()
        .to_string();
    DriftProbeCache::from_json_bytes(&raw, &label).map(Some)
}

fn load_mneme_file(path: &Path) -> Result<MnemeDecisionFilter, String> {
    let text = fs::read_to_string(path)
        .map_err(|e| format!("failed to read Mneme decisions {}: {e}", path.display()))?;
    parse_mneme_decisions_json(&text)
        .map_err(|e| format!("invalid Mneme decisions {}: {e}", path.display()))
}

fn ambient_fleet_index_path() -> Option<PathBuf> {
    std::env::var_os("VEIN_FLEET_INDEX")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
}

fn ambient_valence_cache_path() -> Option<PathBuf> {
    std::env::var_os("VEIN_VALENCE_CACHE")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(default_valence_cache_path)
}

fn ambient_mneme_guards_path() -> Option<PathBuf> {
    std::env::var_os("VEIN_MNEME_GUARDS")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(default_mneme_guards_path)
}

/// Hot resident state shared across every RPC request handled by `vein daemon`.
struct DaemonState {
    ca_store: Option<CaDiskStore>,
    fleet_from_ca: bool,
    valence_from_ca: bool,
    drift_from_ca: bool,
    fleet_index: WatchedAsset<HotFleetIndex>,
    valence_cache: WatchedAsset<ValenceProofCache>,
    drift_probes: WatchedAsset<DriftProbeCache>,
    mneme_decisions: WatchedAsset<MnemeDecisionFilter>,
    mneme_guards: WatchedAsset<CompiledMnemeGuardPack>,
    pure_scope: Vec<String>,
}

impl DaemonState {
    fn from_args(args: &DaemonArgs) -> Result<Self, String> {
        let ca_store = match resolve_ca_store_dir(args.ca_store.as_deref()) {
            Some(dir) => Some(CaDiskStore::open(dir)?),
            None => None,
        };
        let fleet_from_ca = args.fleet_index.is_none() && ca_store.is_some();
        let fleet_index = if let Some(store) = ca_store.as_ref().filter(|_| fleet_from_ca) {
            WatchedAsset::load_initial_ca(
                store.artifact_ref_path(CaArtifactKind::FleetIndex),
                || HotFleetIndex::load_from_ca(store),
            )?
        } else {
            WatchedAsset::load_initial(
                args.fleet_index.as_deref(),
                ambient_fleet_index_path(),
                HotFleetIndex::load,
            )?
        };

        let valence_from_ca = args.valence_cache.is_none() && ca_store.is_some();
        let valence_cache = if let Some(store) = ca_store.as_ref().filter(|_| valence_from_ca) {
            WatchedAsset::load_initial_ca(
                store.artifact_ref_path(CaArtifactKind::ValenceCache),
                || load_valence_from_ca(store),
            )?
        } else {
            WatchedAsset::load_initial(
                args.valence_cache.as_deref(),
                ambient_valence_cache_path(),
                load_valence_file,
            )?
        };

        let drift_from_ca = args.drift_probes.is_none() && ca_store.is_some();
        let drift_probes = if let Some(store) = ca_store.as_ref().filter(|_| drift_from_ca) {
            WatchedAsset::load_initial_ca(
                store.artifact_ref_path(CaArtifactKind::DriftProbes),
                || load_drift_probes_from_ca(store),
            )?
        } else {
            WatchedAsset::load_initial(
                args.drift_probes.as_deref(),
                default_drift_cache_path(),
                DriftProbeCache::load_strict,
            )?
        };

        let mneme_decisions =
            WatchedAsset::load_initial(args.mneme_decisions.as_deref(), None, load_mneme_file)?;
        let mneme_guards = WatchedAsset::load_initial(
            args.mneme_guards.as_deref(),
            ambient_mneme_guards_path(),
            load_mneme_compiled_guards_strict,
        )?;
        Ok(Self {
            ca_store,
            fleet_from_ca,
            valence_from_ca,
            drift_from_ca,
            fleet_index,
            valence_cache,
            drift_probes,
            mneme_decisions,
            mneme_guards,
            pure_scope: args.pure_scope.clone(),
        })
    }

    fn refresh_watched(&mut self) {
        if let Some(store) = self.ca_store.as_ref().filter(|_| self.fleet_from_ca) {
            self.fleet_index.refresh_if_changed(|_| {
                HotFleetIndex::load_from_ca(store)?
                    .ok_or_else(|| "CA fleet index absent".to_owned())
            });
        } else {
            self.fleet_index.refresh_if_changed(HotFleetIndex::load);
        }
        if let Some(store) = self.ca_store.as_ref().filter(|_| self.valence_from_ca) {
            self.valence_cache.refresh_if_changed(|_| {
                load_valence_from_ca(store)?.ok_or_else(|| "CA valence cache absent".to_owned())
            });
        } else {
            self.valence_cache.refresh_if_changed(load_valence_file);
        }
        if let Some(store) = self.ca_store.as_ref().filter(|_| self.drift_from_ca) {
            self.drift_probes.refresh_if_changed(|_| {
                load_drift_probes_from_ca(store)?.ok_or_else(|| "CA drift probes absent".to_owned())
            });
        } else {
            self.drift_probes
                .refresh_if_changed(DriftProbeCache::load_strict);
        }
        self.mneme_decisions.refresh_if_changed(load_mneme_file);
        self.mneme_guards
            .refresh_if_changed(load_mneme_compiled_guards_strict);
    }

    /// Handle one JSON RPC request line, returning `(response_json, should_shutdown)`.
    fn handle_request_line(&mut self, line: &str) -> (serde_json::Value, bool) {
        let parsed: serde_json::Value = match serde_json::from_str(line) {
            Ok(v) => v,
            Err(e) => return (error_envelope(&format!("invalid JSON request: {e}")), false),
        };
        let Some(obj) = parsed.as_object() else {
            return (error_envelope("request must be a JSON object"), false);
        };
        let Some(op) = obj.get("op").and_then(serde_json::Value::as_str) else {
            return (error_envelope("missing string field `op`"), false);
        };

        match op {
            "ping" => {
                self.refresh_watched();
                let fleet_entries = self
                    .fleet_index
                    .get()
                    .map_or(0, |hot| hot.index.entries.len());
                let valence_entries = self
                    .valence_cache
                    .get()
                    .map_or(0, ValenceProofCache::entry_count);
                let drift_probe_entries = self.drift_probes.get().map_or(0, DriftProbeCache::len);
                let mneme_guard_rules = self.mneme_guards.get().map_or(0, |p| p.rules.len());
                (
                    serde_json::json!({
                        "ok": true,
                        "schema": DAEMON_RPC_SCHEMA,
                        "fleet_entries": fleet_entries,
                        "valence_entries": valence_entries,
                        "drift_probe_entries": drift_probe_entries,
                        "mneme_guard_rules": mneme_guard_rules,
                    }),
                    false,
                )
            }
            "guard" => {
                self.refresh_watched();
                let resp = self.handle_guard(obj);
                (resp, false)
            }
            "shutdown" => (
                serde_json::json!({
                    "ok": true,
                    "schema": DAEMON_RPC_SCHEMA,
                    "status": "shutting_down",
                }),
                true,
            ),
            other => (
                error_envelope(&format!(
                    "unknown op `{other}` (expected `ping`, `guard`, or `shutdown`)"
                )),
                false,
            ),
        }
    }

    fn handle_guard(&self, obj: &serde_json::Map<String, serde_json::Value>) -> serde_json::Value {
        let Some(path_str) = obj.get("path").and_then(serde_json::Value::as_str) else {
            return error_envelope("`guard` request requires string field `path`");
        };
        if path_str.is_empty() {
            return error_envelope("`guard` request field `path` must not be empty");
        }
        let source = match obj.get("source") {
            None | Some(serde_json::Value::Null) => None,
            Some(serde_json::Value::String(s)) => Some(s.as_str()),
            Some(_) => return error_envelope("`guard` field `source` must be a string"),
        };
        let repo_buf = match obj.get("repo") {
            None | Some(serde_json::Value::Null) => None,
            Some(serde_json::Value::String(s)) if !s.is_empty() => Some(PathBuf::from(s)),
            Some(serde_json::Value::String(_)) => None,
            Some(_) => return error_envelope("`guard` field `repo` must be a string"),
        };
        let verify_lean = match obj.get("verify_lean") {
            None | Some(serde_json::Value::Null) => false,
            Some(serde_json::Value::Bool(b)) => *b,
            Some(_) => return error_envelope("`guard` field `verify_lean` must be a boolean"),
        };

        let mut merged_scopes: BTreeSet<String> = self.pure_scope.iter().cloned().collect();
        if let Some(val) = obj.get("pure_scope")
            && !val.is_null()
        {
            let Some(arr) = val.as_array() else {
                return error_envelope("`guard` field `pure_scope` must be an array of strings");
            };
            for item in arr {
                let Some(s) = item.as_str() else {
                    return error_envelope("`guard` field `pure_scope` elements must be strings");
                };
                if !s.is_empty() {
                    merged_scopes.insert(s.to_owned());
                }
            }
        }
        let pure_scope: Vec<String> = merged_scopes.into_iter().collect();

        let file_path = Path::new(path_str);
        let eval_input = GuardEvalInput {
            file: file_path,
            repo: repo_buf.as_deref(),
            source,
            pure_scope: &pure_scope,
            verify_lean,
            fleet_index: self.fleet_index.get().map(|h| &h.index),
            external_effects: self.fleet_index.get().map(|h| &h.effect_map),
            valence_cache: self.valence_cache.get(),
            drift_probes: self.drift_probes.get(),
            decisions: self.mneme_decisions.get(),
            mneme_guards: self.mneme_guards.get(),
        };

        match evaluate_guard_in_memory(&eval_input) {
            Ok(report) => report.to_json(),
            Err(err) => error_envelope(&err),
        }
    }
}

fn error_envelope(message: &str) -> serde_json::Value {
    serde_json::json!({
        "ok": false,
        "schema": DAEMON_RPC_SCHEMA,
        "error": message,
    })
}

/// Read one `\n`-terminated UTF-8 line up to `max_bytes`, returning `Ok(None)` on clean EOF.
fn read_bounded_line(
    reader: &mut impl BufRead,
    max_bytes: usize,
) -> Result<Option<String>, String> {
    let mut buf = Vec::new();
    let mut limited = reader.take((max_bytes as u64).saturating_add(1));
    let n = limited
        .read_until(b'\n', &mut buf)
        .map_err(|e| format!("failed to read RPC line: {e}"))?;
    if n == 0 {
        return Ok(None);
    }
    if buf.len() > max_bytes {
        return Err(format!("RPC line exceeds {max_bytes}-byte limit"));
    }
    while matches!(buf.last(), Some(b'\n' | b'\r')) {
        buf.pop();
    }
    String::from_utf8(buf)
        .map(Some)
        .map_err(|e| format!("RPC line is not valid UTF-8: {e}"))
}

/// Parse `vein daemon ...` arguments (starting with `"vein daemon"` as argv[0]) and run the daemon.
pub fn run_daemon_from_args(args: Vec<OsString>) -> Result<(), String> {
    let parsed = DaemonArgs::parse_from(args);
    run_daemon(&parsed)
}

#[cfg(unix)]
struct SocketCleanupGuard(PathBuf);

#[cfg(unix)]
impl Drop for SocketCleanupGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// Run the resident Unix-socket `vein daemon`.
#[cfg(unix)]
pub fn run_daemon(args: &DaemonArgs) -> Result<(), String> {
    use std::os::unix::fs::FileTypeExt;
    use std::os::unix::net::{UnixListener, UnixStream};

    let mut state = DaemonState::from_args(args)?;

    if let Some(parent) = args.socket.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(|e| {
            format!(
                "failed to create socket parent directory {}: {e}",
                parent.display()
            )
        })?;
    }

    if let Ok(meta) = fs::symlink_metadata(&args.socket) {
        if !meta.file_type().is_socket() {
            return Err(format!(
                "refusing to replace non-socket path {}",
                args.socket.display()
            ));
        }
        if UnixStream::connect(&args.socket).is_ok() {
            return Err(format!(
                "another vein daemon is already listening on {}",
                args.socket.display()
            ));
        }
        fs::remove_file(&args.socket).map_err(|e| {
            format!(
                "failed to remove stale socket {}: {e}",
                args.socket.display()
            )
        })?;
    }

    let listener = UnixListener::bind(&args.socket)
        .map_err(|e| format!("failed to bind Unix socket {}: {e}", args.socket.display()))?;
    let _cleanup = SocketCleanupGuard(args.socket.clone());

    for incoming in listener.incoming() {
        let stream = match incoming {
            Ok(s) => s,
            Err(e) => {
                if e.kind() == std::io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(format!("accept failed on {}: {e}", args.socket.display()));
            }
        };
        let _ = stream.set_read_timeout(Some(CONNECTION_IO_TIMEOUT));
        let _ = stream.set_write_timeout(Some(CONNECTION_IO_TIMEOUT));

        if handle_unix_connection(&mut state, stream) {
            break;
        }
    }

    Ok(())
}

#[cfg(unix)]
fn handle_unix_connection(state: &mut DaemonState, stream: std::os::unix::net::UnixStream) -> bool {
    let Ok(mut writer) = stream.try_clone() else {
        return false;
    };
    let mut reader = BufReader::new(stream);

    loop {
        let line = match read_bounded_line(&mut reader, MAX_RPC_LINE_BYTES) {
            Ok(Some(l)) => l,
            Ok(None) => return false,
            Err(msg) => {
                let _ = write_rpc_line(&mut writer, &error_envelope(&msg));
                return false;
            }
        };
        if line.trim().is_empty() {
            continue;
        }
        let (response, should_shutdown) = state.handle_request_line(&line);
        if write_rpc_line(&mut writer, &response).is_err() {
            return should_shutdown;
        }
        if should_shutdown {
            return true;
        }
    }
}

fn write_rpc_line(writer: &mut impl Write, payload: &serde_json::Value) -> Result<(), String> {
    let mut bytes = serde_json::to_vec(payload)
        .map_err(|e| format!("failed to serialize daemon RPC response: {e}"))?;
    bytes.push(b'\n');
    writer
        .write_all(&bytes)
        .and_then(|()| writer.flush())
        .map_err(|e| format!("failed to write daemon RPC response: {e}"))
}

#[cfg(not(unix))]
pub fn run_daemon(_args: &DaemonArgs) -> Result<(), String> {
    Err("vein daemon is only supported on Unix platforms".to_owned())
}

/// Send one `guard` request over `socket_path` and return the parsed JSON response.
#[cfg(unix)]
pub(crate) fn query_daemon_guard(
    socket_path: &Path,
    request: &serde_json::Value,
) -> Result<serde_json::Value, String> {
    use std::os::unix::net::UnixStream;

    let mut stream = UnixStream::connect(socket_path)
        .map_err(|e| format!("failed to connect to {}: {e}", socket_path.display()))?;
    let _ = stream.set_read_timeout(Some(CONNECTION_IO_TIMEOUT));
    let _ = stream.set_write_timeout(Some(CONNECTION_IO_TIMEOUT));

    write_rpc_line(&mut stream, request)?;

    let mut reader = BufReader::new(stream);
    let line = read_bounded_line(&mut reader, MAX_RPC_LINE_BYTES)?
        .ok_or_else(|| "vein daemon closed connection without responding".to_owned())?;
    let resp: serde_json::Value = serde_json::from_str(&line)
        .map_err(|e| format!("invalid JSON response from vein daemon: {e}"))?;
    if resp.get("ok").and_then(serde_json::Value::as_bool) == Some(false) {
        let msg = resp
            .get("error")
            .and_then(serde_json::Value::as_str)
            .unwrap_or("daemon returned error");
        return Err(msg.to_owned());
    }
    Ok(resp)
}

#[cfg(not(unix))]
pub(crate) fn query_daemon_guard(
    _socket_path: &Path,
    _request: &serde_json::Value,
) -> Result<serde_json::Value, String> {
    Err("vein daemon is only supported on Unix platforms".to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};
    use vein_core::fleet_index::LeafCrateInput;
    use vein_core::index::AnalysisConfig;

    static NEXT_ID: AtomicU64 = AtomicU64::new(1);

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Self {
            let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "vein-daemon-unit-{label}-{}-{id}",
                std::process::id()
            ));
            let _ = fs::remove_dir_all(&path);
            fs::create_dir_all(&path).expect("create temp dir");
            Self(path)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn write_sample_fleet_index(path: &Path, extra_fn: bool) {
        let mut src = String::from(
            "pub fn is_blake3_hex(s: &str) -> bool {\n    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))\n}\n",
        );
        if extra_fn {
            src.push_str(
                "\npub fn is_sha256_hex(s: &str) -> bool {\n    s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))\n}\n",
            );
        }
        let input = LeafCrateInput {
            crate_name: "content_identity_core".to_owned(),
            package_name: "content-identity-core".to_owned(),
            repo: "content-identity-core".to_owned(),
            files: vec![("src/lib.rs".to_owned(), src)],
        };
        let index = FleetLeafIndex::build(&[input], &AnalysisConfig::default());
        fs::write(path, serde_json::to_vec_pretty(&index).expect("serialize"))
            .expect("write fleet index");
    }

    #[test]
    fn watched_asset_reloads_only_when_file_stamp_changes() {
        let dir = TempDir::new("watch");
        let idx_path = dir.0.join("fleet.json");
        write_sample_fleet_index(&idx_path, false);

        let mut asset =
            WatchedAsset::load_initial(Some(&idx_path), None, HotFleetIndex::load).expect("load");
        assert_eq!(asset.reloads, 1);
        assert_eq!(asset.get().expect("hot").index.entries.len(), 1);

        // Unchanged file must NOT reload.
        asset.refresh_if_changed(HotFleetIndex::load);
        assert_eq!(asset.reloads, 1);

        // Mutating file size changes `(mtime, len)` stamp -> hot reload triggers.
        write_sample_fleet_index(&idx_path, true);
        asset.refresh_if_changed(HotFleetIndex::load);
        assert_eq!(asset.reloads, 2);
        assert_eq!(asset.get().expect("hot").index.entries.len(), 2);
    }

    #[test]
    fn daemon_state_handles_ping_guard_invalid_and_shutdown() {
        let dir = TempDir::new("rpc");
        let idx_path = dir.0.join("fleet.json");
        write_sample_fleet_index(&idx_path, false);

        let args = DaemonArgs {
            socket: dir.0.join("vein.sock"),
            fleet_index: Some(idx_path),
            valence_cache: None,
            drift_probes: None,
            mneme_decisions: None,
            mneme_guards: None,
            pure_scope: Vec::new(),
            ca_store: None,
        };
        let mut state = DaemonState::from_args(&args).expect("state");

        let (ping, stop) = state.handle_request_line(r#"{"op":"ping"}"#);
        assert!(!stop);
        assert_eq!(ping["ok"], true);
        assert_eq!(ping["schema"], DAEMON_RPC_SCHEMA);
        assert_eq!(ping["fleet_entries"], 1);

        let guard_req = serde_json::json!({
            "op": "guard",
            "path": dir.0.join("demo/src/lib.rs").to_string_lossy().into_owned(),
            "source": "pub fn dup_hex(s: &str) -> bool {\n    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))\n}\n"
        });
        let (guard_resp, stop) = state.handle_request_line(&guard_req.to_string());
        assert!(!stop);
        assert_eq!(guard_resp["mode"], "guard");
        assert_eq!(guard_resp["duplicate_count"], 1);

        let (bad, stop) = state.handle_request_line("not json");
        assert!(!stop);
        assert_eq!(bad["ok"], false);

        let (bye, stop) = state.handle_request_line(r#"{"op":"shutdown"}"#);
        assert!(stop);
        assert_eq!(bye["ok"], true);
        assert_eq!(bye["status"], "shutting_down");
    }
}
