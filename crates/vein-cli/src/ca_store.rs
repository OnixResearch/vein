//! Hardened local-disk Content-Addressed Object Store adapter (`--ca-store` / `VEIN_CA_STORE`).
//!
//! Layout (compatible with Noble's `noble-store-core::local_disk::DiskBlobStore`):
//! - `<root>/blobs/<64-hex-blake3>.blob` — immutable raw blobs (content-verified on every read)
//! - `<root>/vein/extractions/<key_64hex>.ref` — 64-byte ASCII lowercase hex blob digest
//! - `<root>/vein/refs/<kind>.json` — [`CaStoreRef`] manifest pointing to `<root>/blobs/<hash>.blob`
//!
//! Security invariants:
//! - Symlinks are rejected fail-closed on the store root, any existing ancestor/subdirectory,
//!   and every `.blob`, `.ref`, and `.json` file.
//! - All writes are atomic via sibling temp files created with `O_CREAT | O_EXCL` (`create_new`).
//! - Every blob read recomputes BLAKE3 (`verify_blob_bytes`) and rejects any mismatch fail-closed.

use std::ffi::OsString;
use std::fs::{self, OpenOptions};
use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use vein_core::ca_store::{CaArtifactKind, CaBlobDigest, CaStoreRef, verify_blob_bytes};

use crate::cache::{is_eloop, reject_symlinks, same_file};

/// Environment variable selecting the default CA store directory when `--ca-store` is omitted.
pub const VEIN_CA_STORE_ENV: &str = "VEIN_CA_STORE";

/// Maximum accepted single-file extraction blob size (64 MiB).
pub const MAX_CA_EXTRACTION_BLOB_BYTES: usize = 64 * 1024 * 1024;

/// Maximum accepted fleet-index JSON blob size (256 MiB).
pub const MAX_CA_FLEET_INDEX_BYTES: usize = 256 * 1024 * 1024;

/// Maximum accepted Valence proof-cache JSON blob size (64 MiB).
pub const MAX_CA_VALENCE_CACHE_BYTES: usize = 64 * 1024 * 1024;

/// Maximum accepted drift-probes JSON blob size (16 MiB).
pub const MAX_CA_DRIFT_PROBES_BYTES: usize = 16 * 1024 * 1024;

/// Maximum accepted artifact ref JSON manifest size (64 KiB).
const MAX_CA_ARTIFACT_REF_BYTES: usize = 64 * 1024;

/// Maximum accepted extraction `.ref` file size (exact 64-byte digest + small guard margin).
const MAX_CA_EXTRACTION_REF_BYTES: usize = 128;

/// Monotonic counter so concurrent atomic writes in one process never collide on a temp filename.
static NEXT_CA_TEMP_SUFFIX: AtomicU64 = AtomicU64::new(0);

/// Resolve the CA store directory from an explicit `--ca-store <DIR>` flag or `$VEIN_CA_STORE`.
pub fn resolve_ca_store_dir(explicit: Option<&Path>) -> Option<PathBuf> {
    explicit.map(Path::to_path_buf).or_else(|| {
        std::env::var_os(VEIN_CA_STORE_ENV)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    })
}

/// Return `true` if `err` represents a fail-closed symlink security refusal.
pub fn is_symlink_error(err: &str) -> bool {
    err.contains("refusing to use symlinked")
}

/// Return an [`OpenOptions`] preconfigured with `O_NOFOLLOW` on Unix so kernel `open(2)`
/// refuses symlinks atomically without a TOCTOU gap.
#[cfg(unix)]
pub(crate) fn open_options_no_follow() -> OpenOptions {
    use std::os::unix::fs::OpenOptionsExt;

    #[cfg(all(
        target_os = "linux",
        any(
            target_arch = "x86_64",
            target_arch = "x86",
            target_arch = "riscv64",
            target_arch = "s390x",
            target_arch = "loongarch64"
        )
    ))]
    const O_NOFOLLOW: i32 = 0o400000;

    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "arm")))]
    const O_NOFOLLOW: i32 = 0o100000;

    #[cfg(any(
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))]
    const O_NOFOLLOW: i32 = 0x0100;

    let mut opts = OpenOptions::new();
    opts.custom_flags(O_NOFOLLOW);
    opts
}

#[cfg(not(unix))]
pub(crate) fn open_options_no_follow() -> OpenOptions {
    OpenOptions::new()
}

/// Verified CA artifact payload paired with the `O_NOFOLLOW`-opened metadata of both its
/// ref manifest and its backing blob (eliminating load-vs-stamp TOCTOU in watchers).
pub(crate) struct VerifiedCaArtifact {
    pub bytes: Vec<u8>,
    pub ref_metadata: fs::Metadata,
    pub blob_path: PathBuf,
    pub blob_metadata: fs::Metadata,
}

/// Hardened disk adapter for a content-addressed object store compatible with Noble's
/// `DiskBlobStore` (`<root>/blobs/<64-hex-blake3>.blob`).
#[derive(Debug, Clone)]
pub struct CaDiskStore {
    root: PathBuf,
}

impl CaDiskStore {
    /// Open and validate a CA store directory at `root`.
    ///
    /// Absolutizes relative `root` paths against `std::env::current_dir()` before checking
    /// ancestors, and rejects symlinked `root`, symlinked ancestors, and any existing symlinked
    /// or non-directory `blobs/`, `vein/`, `vein/extractions/`, or `vein/refs/` subdirectories.
    pub fn open(root: PathBuf) -> Result<Self, String> {
        if root.as_os_str().is_empty() {
            return Err("CA store root path must not be empty".to_owned());
        }
        let abs_root = if root.is_absolute() {
            root
        } else {
            std::env::current_dir()
                .map_err(|e| {
                    format!(
                        "failed to resolve current directory for CA store {}: {e}",
                        root.display()
                    )
                })?
                .join(&root)
        };
        let store = Self { root: abs_root };
        store.validate_directory_layout()?;
        Ok(store)
    }

    /// Return the store root directory.
    #[cfg(test)]
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// `<root>/blobs`
    pub fn blobs_dir(&self) -> PathBuf {
        self.root.join("blobs")
    }

    /// `<root>/blobs/<64-hex>.blob`
    pub fn blob_path(&self, digest: &CaBlobDigest) -> PathBuf {
        self.blobs_dir().join(format!("{}.blob", digest.as_str()))
    }

    /// `<root>/vein`
    fn vein_dir(&self) -> PathBuf {
        self.root.join("vein")
    }

    /// `<root>/vein/extractions`
    pub fn extractions_dir(&self) -> PathBuf {
        self.vein_dir().join("extractions")
    }

    /// `<root>/vein/extractions/<key_64hex>.ref`
    pub fn extraction_ref_path(&self, key: &CaBlobDigest) -> PathBuf {
        self.extractions_dir().join(format!("{}.ref", key.as_str()))
    }

    /// `<root>/vein/refs`
    pub fn refs_dir(&self) -> PathBuf {
        self.vein_dir().join("refs")
    }

    /// `<root>/vein/refs/<kind>.json`
    pub fn artifact_ref_path(&self, kind: CaArtifactKind) -> PathBuf {
        self.refs_dir().join(format!("{}.json", kind.ref_name()))
    }

    fn validate_directory_layout(&self) -> Result<(), String> {
        let dirs = [
            self.root.clone(),
            self.blobs_dir(),
            self.vein_dir(),
            self.extractions_dir(),
            self.refs_dir(),
        ];
        for dir in &dirs {
            reject_symlinks(dir)?;
            match fs::symlink_metadata(dir) {
                Ok(meta) => {
                    if !meta.file_type().is_dir() {
                        return Err(format!(
                            "CA store path {} is not a directory",
                            dir.display()
                        ));
                    }
                }
                Err(e) if e.kind() == ErrorKind::NotFound => {}
                Err(e) => {
                    return Err(format!(
                        "failed to inspect CA store directory {}: {e}",
                        dir.display()
                    ));
                }
            }
        }
        Ok(())
    }

    /// Store `bytes` immutably at `<root>/blobs/<blake3>.blob`, returning its [`CaBlobDigest`].
    ///
    /// Never overwrites a symlink or non-regular file. If a regular blob already exists at the
    /// content address and passes BLAKE3 verification, avoids a redundant rewrite; if an
    /// existing regular blob is corrupt on disk, heals it atomically.
    pub fn put_blob(&self, bytes: &[u8]) -> Result<CaBlobDigest, String> {
        let digest = CaBlobDigest::from_bytes(bytes);
        let path = self.blob_path(&digest);
        reject_symlinks(&path)?;

        match fs::symlink_metadata(&path) {
            Ok(meta) => {
                if !meta.file_type().is_file() {
                    return Err(format!(
                        "refusing to overwrite non-regular CA blob path {}",
                        path.display()
                    ));
                }
                if meta.len() == bytes.len() as u64 {
                    match read_regular_file_bounded(&path, bytes.len()) {
                        Ok(Some(existing)) if verify_blob_bytes(&digest, &existing).is_ok() => {
                            return Ok(digest);
                        }
                        Ok(_) => {}
                        Err(err) if is_symlink_error(&err) => return Err(err),
                        Err(_) => {}
                    }
                }
                write_atomic_checked(&path, bytes)?;
            }
            Err(e) if e.kind() == ErrorKind::NotFound => {
                write_atomic_checked(&path, bytes)?;
            }
            Err(e) => {
                return Err(format!("failed to inspect CA blob {}: {e}", path.display()));
            }
        }

        Ok(digest)
    }

    /// Read and cryptographically verify `<root>/blobs/<digest>.blob` up to `max_bytes`,
    /// returning both the verified bytes and the `O_NOFOLLOW`-opened fd's `fs::Metadata`.
    pub(crate) fn get_blob_with_metadata(
        &self,
        digest: &CaBlobDigest,
        max_bytes: usize,
    ) -> Result<Option<(Vec<u8>, fs::Metadata)>, String> {
        let path = self.blob_path(digest);
        let Some((bytes, meta)) = read_regular_file_bounded_with_metadata(&path, max_bytes)? else {
            return Ok(None);
        };
        verify_blob_bytes(digest, &bytes)?;
        Ok(Some((bytes, meta)))
    }

    /// Read and cryptographically verify `<root>/blobs/<digest>.blob` up to `max_bytes`.
    ///
    /// Returns `Ok(None)` when absent, `Err` on symlink, non-regular file, size-limit excess,
    /// I/O error, or BLAKE3 digest mismatch (fail-closed hostile-store invariant).
    pub fn get_blob(
        &self,
        digest: &CaBlobDigest,
        max_bytes: usize,
    ) -> Result<Option<Vec<u8>>, String> {
        Ok(self
            .get_blob_with_metadata(digest, max_bytes)?
            .map(|(bytes, _)| bytes))
    }

    /// Store an encoded single-file extraction blob and atomically point
    /// `<root>/vein/extractions/<key>.ref` to its content-addressed blob digest.
    pub fn put_extraction(
        &self,
        key: &CaBlobDigest,
        encoded_bytes: &[u8],
    ) -> Result<CaBlobDigest, String> {
        let blob_digest = self.put_blob(encoded_bytes)?;
        let ref_path = self.extraction_ref_path(key);
        write_atomic_checked(&ref_path, blob_digest.as_str().as_bytes())?;
        Ok(blob_digest)
    }

    /// Resolve `<root>/vein/extractions/<key>.ref` and read + BLAKE3-verify the referenced blob.
    ///
    /// Returns `Ok(None)` when the `.ref` does not exist; returns `Err` on symlink, malformed
    /// ref, dangling blob, oversized blob, or BLAKE3 digest mismatch.
    pub fn get_extraction(&self, key: &CaBlobDigest) -> Result<Option<Vec<u8>>, String> {
        self.get_extraction_bounded(key, MAX_CA_EXTRACTION_BLOB_BYTES)
    }

    /// Bounded variant of [`Self::get_extraction`].
    pub fn get_extraction_bounded(
        &self,
        key: &CaBlobDigest,
        max_bytes: usize,
    ) -> Result<Option<Vec<u8>>, String> {
        let ref_path = self.extraction_ref_path(key);
        let Some(ref_bytes) = read_regular_file_bounded(&ref_path, MAX_CA_EXTRACTION_REF_BYTES)?
        else {
            return Ok(None);
        };
        let ref_str = std::str::from_utf8(&ref_bytes).map_err(|e| {
            format!(
                "invalid UTF-8 in CA extraction ref {}: {e}",
                ref_path.display()
            )
        })?;
        let blob_digest = CaBlobDigest::parse_hex(ref_str).map_err(|e| {
            format!(
                "invalid digest in CA extraction ref {}: {e}",
                ref_path.display()
            )
        })?;
        let Some(blob_bytes) = self.get_blob(&blob_digest, max_bytes)? else {
            return Err(format!(
                "dangling CA extraction ref {}: missing blob {}",
                ref_path.display(),
                blob_digest
            ));
        };
        Ok(Some(blob_bytes))
    }

    /// Store artifact payload `bytes` in `blobs/<hash>.blob` and atomically update
    /// `<root>/vein/refs/<kind>.json`.
    pub fn put_artifact_ref(
        &self,
        kind: CaArtifactKind,
        artifact_schema: &str,
        bytes: &[u8],
    ) -> Result<CaStoreRef, String> {
        let blob_blake3 = self.put_blob(bytes)?;
        let store_ref = CaStoreRef::new(kind, artifact_schema, blob_blake3, bytes.len() as u64)?;
        let json = store_ref.to_json_pretty()?;
        let ref_path = self.artifact_ref_path(kind);
        write_atomic_checked(&ref_path, json.as_bytes())?;
        Ok(store_ref)
    }

    /// Read and validate `<root>/vein/refs/<kind>.json`, returning both the parsed
    /// [`CaStoreRef`] and the `O_NOFOLLOW`-opened fd's `fs::Metadata`.
    pub(crate) fn get_artifact_ref_with_metadata(
        &self,
        kind: CaArtifactKind,
    ) -> Result<Option<(CaStoreRef, fs::Metadata)>, String> {
        let ref_path = self.artifact_ref_path(kind);
        let Some((raw, meta)) =
            read_regular_file_bounded_with_metadata(&ref_path, MAX_CA_ARTIFACT_REF_BYTES)?
        else {
            return Ok(None);
        };
        let store_ref = CaStoreRef::from_json_bytes(&raw)
            .map_err(|e| format!("invalid CA artifact ref {}: {e}", ref_path.display()))?;
        if store_ref.kind() != kind {
            return Err(format!(
                "CA artifact ref {} kind mismatch: expected `{}`, got `{}`",
                ref_path.display(),
                kind.ref_name(),
                store_ref.kind().ref_name()
            ));
        }
        Ok(Some((store_ref, meta)))
    }

    /// Read `<root>/vein/refs/<kind>.json` (capturing its opened-fd metadata), fetch and
    /// BLAKE3-verify its blob from `blobs/<hash>.blob` (capturing its opened-fd metadata),
    /// verify declared `byte_len`, and return the verified artifact bundle.
    pub(crate) fn get_artifact_with_metadata(
        &self,
        kind: CaArtifactKind,
        max_bytes: usize,
    ) -> Result<Option<VerifiedCaArtifact>, String> {
        let Some((store_ref, ref_metadata)) = self.get_artifact_ref_with_metadata(kind)? else {
            return Ok(None);
        };
        if store_ref.byte_len() > max_bytes as u64 {
            return Err(format!(
                "CA artifact `{}` declared byte_len {} exceeds {max_bytes}-byte limit",
                kind.ref_name(),
                store_ref.byte_len()
            ));
        }
        let Some((bytes, blob_metadata)) =
            self.get_blob_with_metadata(store_ref.blob_blake3(), max_bytes)?
        else {
            return Err(format!(
                "CA artifact ref `{}` points to missing blob {}",
                kind.ref_name(),
                store_ref.blob_blake3()
            ));
        };
        if bytes.len() as u64 != store_ref.byte_len() {
            return Err(format!(
                "CA artifact `{}` length mismatch: ref declares {}, blob has {} bytes",
                kind.ref_name(),
                store_ref.byte_len(),
                bytes.len()
            ));
        }
        Ok(Some(VerifiedCaArtifact {
            bytes,
            ref_metadata,
            blob_path: self.blob_path(store_ref.blob_blake3()),
            blob_metadata,
        }))
    }

    /// Read `<root>/vein/refs/<kind>.json`, fetch its blob from `blobs/<hash>.blob`,
    /// verify both BLAKE3 digest and declared `byte_len`, and return the verified bytes.
    pub fn get_artifact_bytes(
        &self,
        kind: CaArtifactKind,
        max_bytes: usize,
    ) -> Result<Option<Vec<u8>>, String> {
        Ok(self
            .get_artifact_with_metadata(kind, max_bytes)?
            .map(|artifact| artifact.bytes))
    }

    /// Remove all `vein/extractions/*.ref` files safely (refusing symlinks anywhere along
    /// the path or inside `vein/extractions/`). Leaves immutable `blobs/` and `vein/refs/` intact.
    pub fn clear_extractions(&self) -> Result<(), String> {
        let dir = self.extractions_dir();
        reject_symlinks(&dir)?;
        let meta = match fs::symlink_metadata(&dir) {
            Ok(meta) => meta,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
            Err(e) => {
                return Err(format!(
                    "failed to inspect CA extractions dir {}: {e}",
                    dir.display()
                ));
            }
        };
        if !meta.file_type().is_dir() {
            return Err(format!(
                "refusing to clear non-directory CA extractions path {}",
                dir.display()
            ));
        }
        let entries = fs::read_dir(&dir)
            .map_err(|e| format!("failed to read CA extractions dir {}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| {
                format!(
                    "failed to read CA extraction entry in {}: {e}",
                    dir.display()
                )
            })?;
            let path = entry.path();
            let file_type = entry
                .file_type()
                .map_err(|e| format!("failed to inspect {}: {e}", path.display()))?;
            if file_type.is_symlink() {
                return Err(format!(
                    "refusing to use symlinked cache path {}",
                    path.display()
                ));
            }
            if file_type.is_file() && path.extension().and_then(|s| s.to_str()) == Some("ref") {
                fs::remove_file(&path).map_err(|e| {
                    format!("failed to remove CA extraction ref {}: {e}", path.display())
                })?;
            }
        }
        Ok(())
    }

    /// Count regular `.ref` entries currently present under `vein/extractions/`.
    pub fn count_extraction_refs(&self) -> usize {
        let dir = self.extractions_dir();
        if reject_symlinks(&dir).is_err() {
            return 0;
        }
        let Ok(entries) = fs::read_dir(&dir) else {
            return 0;
        };
        entries
            .filter_map(Result::ok)
            .filter(|entry| {
                entry.file_type().is_ok_and(|ft| ft.is_file())
                    && entry.path().extension().and_then(|s| s.to_str()) == Some("ref")
            })
            .count()
    }
}

/// Read a non-symlink regular file up to `max_bytes` using `O_NOFOLLOW`, returning both the
/// bytes and the opened file descriptor's `fs::Metadata` (eliminating read-vs-stamp TOCTOU).
pub(crate) fn read_regular_file_bounded_with_metadata(
    path: &Path,
    max_bytes: usize,
) -> Result<Option<(Vec<u8>, fs::Metadata)>, String> {
    reject_symlinks(path)?;
    let checked = match fs::symlink_metadata(path) {
        Ok(meta) => meta,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
        Err(e) if is_eloop(&e) => {
            return Err(format!(
                "refusing to use symlinked cache path {}: {e}",
                path.display()
            ));
        }
        Err(e) => {
            return Err(format!(
                "failed to stat CA store path {}: {e}",
                path.display()
            ));
        }
    };
    if checked.file_type().is_symlink() {
        return Err(format!(
            "refusing to use symlinked cache path {}",
            path.display()
        ));
    }
    if !checked.file_type().is_file() {
        return Err(format!(
            "refusing non-regular CA store path {}",
            path.display()
        ));
    }
    if checked.len() > max_bytes as u64 {
        return Err(format!(
            "CA store file {} ({} bytes) exceeds {max_bytes}-byte limit",
            path.display(),
            checked.len()
        ));
    }
    let file = match open_options_no_follow().read(true).open(path) {
        Ok(file) => file,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
        Err(e) if is_eloop(&e) => {
            return Err(format!(
                "refusing to use symlinked cache path {}: {e}",
                path.display()
            ));
        }
        Err(e) => {
            return Err(format!(
                "failed to open CA store path {}: {e}",
                path.display()
            ));
        }
    };
    let opened = file.metadata().map_err(|e| {
        format!(
            "failed to stat opened CA store path {}: {e}",
            path.display()
        )
    })?;
    if !opened.file_type().is_file() {
        return Err(format!(
            "refusing non-regular CA store path {}",
            path.display()
        ));
    }
    if !same_file(&checked, &opened) {
        return Err(format!(
            "refusing to use symlinked cache path {} (swapped during open)",
            path.display()
        ));
    }
    if opened.len() > max_bytes as u64 {
        return Err(format!(
            "CA store file {} ({} bytes) exceeds {max_bytes}-byte limit",
            path.display(),
            opened.len()
        ));
    }
    let mut bytes = Vec::with_capacity(usize::try_from(opened.len()).unwrap_or(0));
    let limit = (max_bytes as u64).saturating_add(1);
    file.take(limit)
        .read_to_end(&mut bytes)
        .map_err(|e| format!("failed to read CA store path {}: {e}", path.display()))?;
    if bytes.len() > max_bytes {
        return Err(format!(
            "CA store file {} exceeds {max_bytes}-byte limit",
            path.display()
        ));
    }
    Ok(Some((bytes, opened)))
}

/// Read a non-symlink regular file up to `max_bytes`, opening with `O_NOFOLLOW` and
/// checking `same_file` after `open` to prevent TOCTOU symlink swaps.
fn read_regular_file_bounded(path: &Path, max_bytes: usize) -> Result<Option<Vec<u8>>, String> {
    Ok(read_regular_file_bounded_with_metadata(path, max_bytes)?.map(|(bytes, _)| bytes))
}

#[cfg(unix)]
fn sync_parent_dir(dir: &Path) -> Result<(), String> {
    let dir_file = open_options_no_follow().read(true).open(dir).map_err(|e| {
        format!(
            "failed to open CA store parent directory {} for fsync: {e}",
            dir.display()
        )
    })?;
    dir_file.sync_all().map_err(|e| {
        format!(
            "failed to fsync CA store parent directory {}: {e}",
            dir.display()
        )
    })
}

#[cfg(not(unix))]
fn sync_parent_dir(_dir: &Path) -> Result<(), String> {
    Ok(())
}

/// Atomically write `bytes` to `path` via a sibling `.<name>.tmp.<pid>.<seq>` temp file
/// created with `create_new(true)` + `O_NOFOLLOW`, `sync_all()` on the file, atomic `rename`,
/// and `fsync` on the parent directory after rename.
fn write_atomic_checked(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let (raw_dir, file_name) = match (path.parent(), path.file_name()) {
        (Some(dir), Some(name)) => (dir, name),
        _ => return Err(format!("invalid CA store path {}", path.display())),
    };
    let dir = if raw_dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        raw_dir
    };
    reject_symlinks(path)?;
    fs::create_dir_all(dir)
        .map_err(|e| format!("failed to create CA store directory {}: {e}", dir.display()))?;
    reject_symlinks(path)?;

    match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => {
            return Err(format!(
                "refusing to use symlinked cache path {}",
                path.display()
            ));
        }
        Ok(meta) if !meta.file_type().is_file() => {
            return Err(format!(
                "refusing to replace non-regular CA store path {}",
                path.display()
            ));
        }
        Ok(_) => {}
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        Err(e) => {
            return Err(format!(
                "failed to inspect CA store path {}: {e}",
                path.display()
            ));
        }
    }

    let seq = NEXT_CA_TEMP_SUFFIX.fetch_add(1, Ordering::Relaxed);
    let mut tmp_name = OsString::from(".");
    tmp_name.push(file_name);
    tmp_name.push(format!(".tmp.{}.{seq}", std::process::id()));
    let tmp = dir.join(tmp_name);

    let io_err = |e: std::io::Error| format!("failed to write {}: {e}", tmp.display());
    let renamed = open_options_no_follow()
        .write(true)
        .create_new(true)
        .open(&tmp)
        .map_err(|e| format!("failed to create {}: {e}", tmp.display()))
        .and_then(|mut file| {
            file.write_all(bytes).map_err(io_err)?;
            file.sync_all().map_err(io_err)
        })
        .and_then(|()| {
            fs::rename(&tmp, path).map_err(|e| {
                format!(
                    "failed to rename {} to {}: {e}",
                    tmp.display(),
                    path.display()
                )
            })
        });
    if let Err(err) = renamed {
        let _ = fs::remove_file(&tmp);
        return Err(err);
    }
    sync_parent_dir(dir)
}

#[cfg(test)]
mod tests {
    use super::*;
    use vein_core::ca_store::extraction_cache_key;

    static NEXT_TEST_ID: AtomicU64 = AtomicU64::new(1);

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Self {
            let id = NEXT_TEST_ID.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "vein-ca-store-unit-{label}-{}-{id}",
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

    #[test]
    fn blob_put_get_and_hostile_corruption_fail_closed() {
        let dir = TempDir::new("blob");
        let store = CaDiskStore::open(dir.0.clone()).expect("open");
        assert_eq!(store.root(), dir.0.as_path());

        let payload = b"noble-compatible immutable blob";
        let digest = store.put_blob(payload).expect("put blob");
        let expected_path = dir
            .0
            .join("blobs")
            .join(format!("{}.blob", digest.as_str()));
        assert!(expected_path.is_file());

        let got = store
            .get_blob(&digest, 1024)
            .expect("get blob")
            .expect("present");
        assert_eq!(got, payload);

        // Corrupt the blob on disk -> get_blob must fail closed.
        let mut bad = payload.to_vec();
        bad[0] ^= 0xff;
        fs::write(&expected_path, &bad).expect("corrupt blob");
        let err = store
            .get_blob(&digest, 1024)
            .expect_err("corrupt blob must fail closed");
        assert!(err.contains("mismatch"), "unexpected error: {err}");

        // Re-putting the valid payload heals the corrupt regular blob atomically.
        let healed = store.put_blob(payload).expect("heal blob");
        assert_eq!(healed, digest);
        assert_eq!(
            store
                .get_blob(&digest, 1024)
                .expect("re-read")
                .expect("present"),
            payload
        );
    }

    #[test]
    fn extraction_and_artifact_ref_round_trip_and_clear() {
        let dir = TempDir::new("refs");
        let store = CaDiskStore::open(dir.0.clone()).expect("open");

        let key = extraction_cache_key("build-1", "v3:fn10:file20", &"a".repeat(64));
        let blob_digest = store
            .put_extraction(&key, b"encoded-extraction")
            .expect("put extraction");
        assert_eq!(
            store.get_extraction(&key).expect("get").expect("present"),
            b"encoded-extraction"
        );
        assert_eq!(store.count_extraction_refs(), 1);

        let art_payload = br#"{"schema":"vein-store-promotions/v1","candidates":[]}"#;
        let art_ref = store
            .put_artifact_ref(
                CaArtifactKind::StorePromotions,
                CaArtifactKind::StorePromotions.default_artifact_schema(),
                art_payload,
            )
            .expect("put artifact");
        assert_eq!(art_ref.byte_len(), art_payload.len() as u64);
        assert_eq!(
            store
                .get_artifact_bytes(CaArtifactKind::StorePromotions, 4096)
                .expect("get artifact")
                .expect("present"),
            art_payload
        );

        // Clearing extractions removes `.ref` files but preserves immutable blobs and artifact refs.
        store.clear_extractions().expect("clear extractions");
        assert_eq!(store.count_extraction_refs(), 0);
        assert!(store.get_extraction(&key).expect("absent").is_none());
        assert!(
            store
                .get_blob(&blob_digest, 1024)
                .expect("blob kept")
                .is_some()
        );
        assert!(
            store
                .get_artifact_bytes(CaArtifactKind::StorePromotions, 4096)
                .expect("artifact kept")
                .is_some()
        );
    }

    #[cfg(unix)]
    #[test]
    fn symlinked_blobs_dir_and_blob_file_are_rejected_fail_closed() {
        use std::os::unix::fs::symlink;

        let dir = TempDir::new("symlink");
        let outside = TempDir::new("outside");

        // 1. Symlinked blobs/ directory fails closed on open.
        let store_a = dir.0.join("store_a");
        fs::create_dir_all(&store_a).expect("mkdir store_a");
        symlink(&outside.0, store_a.join("blobs")).expect("symlink blobs");
        let err = CaDiskStore::open(store_a).expect_err("symlinked blobs/ must fail");
        assert!(is_symlink_error(&err), "unexpected error: {err}");

        // 2. Symlinked .blob file fails closed on get_blob and put_blob.
        let store_b = CaDiskStore::open(dir.0.join("store_b")).expect("open store_b");
        let payload = b"target payload";
        let digest = store_b.put_blob(payload).expect("put");
        let blob_path = store_b.blob_path(&digest);
        let decoy = outside.0.join("decoy.blob");
        fs::write(&decoy, payload).expect("write decoy");
        fs::remove_file(&blob_path).expect("remove real blob");
        symlink(&decoy, &blob_path).expect("symlink blob");

        let read_err = store_b
            .get_blob(&digest, 1024)
            .expect_err("symlinked .blob read must fail");
        assert!(is_symlink_error(&read_err), "unexpected error: {read_err}");

        let write_err = store_b
            .put_blob(payload)
            .expect_err("symlinked .blob write must fail");
        assert!(
            is_symlink_error(&write_err),
            "unexpected error: {write_err}"
        );
    }

    #[cfg(unix)]
    #[test]
    fn o_nofollow_open_refuses_symlinks_directly_and_single_fd_metadata_matches() {
        use std::os::unix::fs::{MetadataExt, symlink};

        let dir = TempDir::new("nofollow");
        let target = dir.0.join("real.txt");
        fs::write(&target, b"real-bytes").expect("write real");
        let link = dir.0.join("link.txt");
        symlink(&target, &link).expect("symlink");

        // Direct open_options_no_follow MUST fail with ELOOP on a symlink.
        let open_err = open_options_no_follow()
            .read(true)
            .open(&link)
            .expect_err("O_NOFOLLOW must reject symlink");
        assert!(
            is_eloop(&open_err),
            "expected ELOOP from O_NOFOLLOW, got: {open_err:?}"
        );

        // Single-fd read returns exact metadata matching the opened file's inode and length.
        let (bytes, meta) = read_regular_file_bounded_with_metadata(&target, 1024)
            .expect("read regular")
            .expect("present");
        let stat_meta = fs::symlink_metadata(&target).expect("stat");
        assert_eq!(bytes, b"real-bytes");
        assert_eq!(meta.ino(), stat_meta.ino());
        assert_eq!(meta.dev(), stat_meta.dev());
        assert_eq!(meta.len(), stat_meta.len());

        // Atomic write with O_NOFOLLOW + parent dir fsync succeeds and leaves no stray temp files.
        let atomic_target = dir.0.join("atomic.bin");
        write_atomic_checked(&atomic_target, b"durable-payload").expect("write atomic");
        assert_eq!(fs::read(&atomic_target).expect("read"), b"durable-payload");
        let stray_temps: Vec<_> = fs::read_dir(&dir.0)
            .expect("readdir")
            .filter_map(Result::ok)
            .filter(|e| e.file_name().to_string_lossy().contains(".tmp."))
            .collect();
        assert!(
            stray_temps.is_empty(),
            "no stray temp files should remain: {stray_temps:?}"
        );
    }
}
