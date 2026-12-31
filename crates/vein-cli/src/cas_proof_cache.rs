//! Thin filesystem shell for `vein`'s BLAKE3 Content-Addressed Proof Cache (`VEIN_CAS_DIR`).
//!
//! Gated behind the `VEIN_CAS_DIR` environment variable and disabled by default for 100%
//! backward compatibility. Every lookup recomputes `proof_digest` fail-closed via
//! [`vein_core::cas_proof_cache::parse_and_verify_record`], and every write is atomic via a
//! sibling temporary file (`create_new(true)` + `rename`).

#[cfg(test)]
use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use vein_core::ca_store::CaBlobDigest;
#[cfg(test)]
use vein_core::cas_proof_cache::CasProofKeyInput;
use vein_core::cas_proof_cache::{
    CasLookupOutcome, CasProofRecord, cas_entry_rel_path, parse_and_verify_record,
};

/// Environment variable that enables the BLAKE3 content-addressed proof cache when set and non-empty.
pub const VEIN_CAS_DIR_ENV: &str = "VEIN_CAS_DIR";

/// Maximum accepted serialized CAS proof record size (16 MiB).
const MAX_CAS_RECORD_BYTES: usize = 16 * 1024 * 1024;

/// Streaming buffer size for hashing files and executables.
const HASH_BUFFER_BYTES: usize = 64 * 1024;

/// Process-local monotonic counter for collision-free atomic temp filenames.
static NEXT_TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Resolve the CAS proof cache directory from `VEIN_CAS_DIR`.
///
/// Returns `None` when `VEIN_CAS_DIR` is unset or empty (off by default).
pub fn resolve_cas_dir() -> Option<PathBuf> {
    std::env::var_os(VEIN_CAS_DIR_ENV)
        .filter(|value| !value.is_empty())
        .map(PathBuf::from)
}

/// Compute the BLAKE3 digest of a file using bounded streaming reads.
pub fn hash_file_blake3(path: &Path) -> Result<CaBlobDigest, String> {
    let mut file =
        File::open(path).map_err(|err| format!("failed to open {}: {err}", path.display()))?;
    let mut hasher = blake3::Hasher::new();
    let mut buf = [0u8; HASH_BUFFER_BYTES];
    loop {
        let read = file
            .read(&mut buf)
            .map_err(|err| format!("failed to read {}: {err}", path.display()))?;
        if read == 0 {
            break;
        }
        hasher.update(&buf[..read]);
    }
    CaBlobDigest::parse_hex(hasher.finalize().to_hex().as_str())
}

/// Compute the BLAKE3 digest of the currently executing `vein` binary.
pub fn hash_current_executable() -> Result<CaBlobDigest, String> {
    let exe = std::env::current_exe()
        .map_err(|err| format!("failed to resolve current executable path: {err}"))?;
    hash_file_blake3(&exe)
}

/// Hash a set of source files under `root` into a canonical sorted map of
/// `(relative_source_path, b3(bytes))`.
#[cfg(test)]
fn hash_source_files(
    root: &Path,
    relative_paths: &[PathBuf],
) -> Result<BTreeMap<String, CaBlobDigest>, String> {
    let mut hashes = BTreeMap::new();
    for rel in relative_paths {
        let full = root.join(rel);
        let digest = hash_file_blake3(&full)?;
        let key = rel.to_string_lossy().replace('\\', "/");
        hashes.insert(key.trim_start_matches("./").to_owned(), digest);
    }
    Ok(hashes)
}

/// Check `path` via `symlink_metadata` without following symlinks.
///
/// Returns `Ok(false)` if `path` does not exist, `Ok(true)` if it exists with the expected file
/// type (`expect_dir == true` -> directory, `false` -> regular file), and `Err(...)` if it is a
/// symlink, unexpected file type, or cannot be statted.
fn verify_non_symlink_path(path: &Path, expect_dir: bool) -> Result<bool, String> {
    let meta = match fs::symlink_metadata(path) {
        Ok(meta) => meta,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(false),
        Err(err) => {
            return Err(format!("failed to stat CAS path {}: {err}", path.display()));
        }
    };
    if meta.file_type().is_symlink() {
        return Err(format!("refusing symlinked CAS path {}", path.display()));
    }
    if expect_dir && !meta.is_dir() {
        return Err(format!(
            "refusing non-directory CAS path {}",
            path.display()
        ));
    }
    if !expect_dir && !meta.is_file() {
        return Err(format!("refusing non-regular CAS entry {}", path.display()));
    }
    Ok(true)
}

/// Disk-backed BLAKE3 Content-Addressed Proof Cache.
#[derive(Debug, Clone)]
pub struct DiskCasProofCache {
    root: PathBuf,
}

impl DiskCasProofCache {
    /// Open a CAS proof cache backed by `root`.
    pub fn new(root: PathBuf) -> Self {
        Self { root }
    }

    /// Open the CAS proof cache from `VEIN_CAS_DIR`, or return `None` when disabled.
    pub fn from_env() -> Option<Self> {
        resolve_cas_dir().map(Self::new)
    }

    /// Return the on-disk path for `key`.
    pub fn entry_path(&self, key: &CaBlobDigest) -> PathBuf {
        self.root.join(cas_entry_rel_path(key))
    }

    /// Look up `key` and verify its `payload_bao_root` and `proof_digest` fail-closed.
    ///
    /// - Missing file -> [`CasLookupOutcome::Miss`]
    /// - Symlink (root, shard dir, or entry), oversized file, I/O error, malformed JSON,
    ///   schema/format/key mismatch, or 1-byte tamper -> [`CasLookupOutcome::Tampered`]
    ///   (never a false HIT).
    pub fn lookup(&self, key: &CaBlobDigest) -> CasLookupOutcome {
        match verify_non_symlink_path(&self.root, true) {
            Ok(false) => return CasLookupOutcome::Miss,
            Ok(true) => {}
            Err(reason) => return CasLookupOutcome::Tampered { reason },
        }
        let path = self.entry_path(key);
        if let Some(parent) = path.parent() {
            match verify_non_symlink_path(parent, true) {
                Ok(false) => return CasLookupOutcome::Miss,
                Ok(true) => {}
                Err(reason) => return CasLookupOutcome::Tampered { reason },
            }
        }
        match verify_non_symlink_path(&path, false) {
            Ok(false) => return CasLookupOutcome::Miss,
            Ok(true) => {}
            Err(reason) => return CasLookupOutcome::Tampered { reason },
        }
        let file = match File::open(&path) {
            Ok(file) => file,
            Err(err) if err.kind() == ErrorKind::NotFound => return CasLookupOutcome::Miss,
            Err(err) => {
                return CasLookupOutcome::Tampered {
                    reason: format!("failed to open CAS entry {}: {err}", path.display()),
                };
            }
        };
        let mut bytes = Vec::new();
        let limit = (MAX_CAS_RECORD_BYTES + 1) as u64;
        if let Err(err) = file.take(limit).read_to_end(&mut bytes) {
            return CasLookupOutcome::Tampered {
                reason: format!("failed to read CAS entry {}: {err}", path.display()),
            };
        }
        if bytes.len() > MAX_CAS_RECORD_BYTES {
            return CasLookupOutcome::Tampered {
                reason: format!(
                    "CAS entry {} exceeds maximum size ({MAX_CAS_RECORD_BYTES} bytes)",
                    path.display()
                ),
            };
        }
        parse_and_verify_record(key, &bytes)
    }

    /// Look up by [`CasProofKeyInput`], computing the canonical key first.
    #[cfg(test)]
    fn lookup_input(&self, input: &CasProofKeyInput) -> CasLookupOutcome {
        let key = input.compute_key();
        self.lookup(&key)
    }

    /// Atomically persist a verified [`CasProofRecord`] into the cache directory.
    pub fn store(&self, record: &CasProofRecord) -> Result<PathBuf, String> {
        record.verify_integrity(&record.cache_key)?;
        verify_non_symlink_path(&self.root, true)?;
        let final_path = self.entry_path(&record.cache_key);
        let parent = final_path.parent().ok_or_else(|| {
            format!(
                "CAS entry path {} has no parent directory",
                final_path.display()
            )
        })?;
        verify_non_symlink_path(parent, true)?;
        fs::create_dir_all(parent).map_err(|err| {
            format!(
                "failed to create CAS shard directory {}: {err}",
                parent.display()
            )
        })?;
        verify_non_symlink_path(&self.root, true)?;
        verify_non_symlink_path(parent, true)?;
        verify_non_symlink_path(&final_path, false)?;

        let serialized = serde_json::to_vec_pretty(record)
            .map_err(|err| format!("failed to serialize CAS proof record: {err}"))?;
        if serialized.len() > MAX_CAS_RECORD_BYTES {
            return Err(format!(
                "CAS proof record exceeds maximum size ({MAX_CAS_RECORD_BYTES} bytes)"
            ));
        }

        let seq = NEXT_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_name = format!(
            ".{}.{}.{seq}.tmp",
            record.cache_key.as_str(),
            std::process::id()
        );
        let tmp_path = parent.join(tmp_name);
        let mut tmp_file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)
            .map_err(|err| {
                format!(
                    "failed to create CAS temp file {}: {err}",
                    tmp_path.display()
                )
            })?;

        if let Err(err) = tmp_file
            .write_all(&serialized)
            .and_then(|()| tmp_file.sync_all())
        {
            let _ = fs::remove_file(&tmp_path);
            return Err(format!(
                "failed to write CAS temp file {}: {err}",
                tmp_path.display()
            ));
        }
        drop(tmp_file);

        if let Err(err) = fs::rename(&tmp_path, &final_path) {
            let _ = fs::remove_file(&tmp_path);
            return Err(format!(
                "failed to commit CAS entry {}: {err}",
                final_path.display()
            ));
        }

        Ok(final_path)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unique_temp_dir(label: &str) -> PathBuf {
        let seq = NEXT_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vein-cas-proof-test-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
        dir
    }

    #[test]
    fn disk_cache_hit_source_miss_binary_miss_and_one_byte_tamper() {
        let cas_dir = unique_temp_dir("roundtrip");
        let src_dir = unique_temp_dir("sources");
        let lib_rs = src_dir.join("src").join("lib.rs");
        fs::create_dir_all(lib_rs.parent().expect("parent")).expect("create src dir");
        fs::write(&lib_rs, b"pub fn answer() -> u32 { 42 }\n").expect("write lib.rs");

        let cache = DiskCasProofCache::new(cas_dir.clone());
        let bin_v1 = CaBlobDigest::from_bytes(b"vein-binary-v1");
        let bin_v2 = CaBlobDigest::from_bytes(b"vein-binary-v2");

        let rels = vec![PathBuf::from("src/lib.rs")];
        let hashes_v1 = hash_source_files(&src_dir, &rels).expect("hash sources v1");
        let input_v1 = CasProofKeyInput::from_source_hashes(hashes_v1, bin_v1.clone());
        let key_v1 = input_v1.compute_key();

        assert_eq!(cache.lookup(&key_v1), CasLookupOutcome::Miss);

        let record = CasProofRecord::new(
            key_v1.clone(),
            bin_v1.clone(),
            input_v1.sources.len(),
            vein_core::cas_proof_cache::CasProofVerdict::Passed,
            r#"{"status":"ok","findings":0}"#.to_owned(),
        );
        let entry_path = cache.store(&record).expect("store CAS record");

        // 1. Identical inputs -> HIT
        assert_eq!(
            cache.lookup_input(&input_v1),
            CasLookupOutcome::Hit(record.clone())
        );

        // 2. 1-byte source edit -> MISS
        fs::write(&lib_rs, b"pub fn answer() -> u32 { 43 }\n").expect("mutate 1 byte");
        let hashes_edited = hash_source_files(&src_dir, &rels).expect("hash edited sources");
        let input_edited = CasProofKeyInput::from_source_hashes(hashes_edited, bin_v1);
        assert_eq!(cache.lookup_input(&input_edited), CasLookupOutcome::Miss);

        // 3. Binary-hash change -> MISS
        fs::write(&lib_rs, b"pub fn answer() -> u32 { 42 }\n").expect("restore source");
        let hashes_restored = hash_source_files(&src_dir, &rels).expect("hash restored sources");
        let input_bin_v2 = CasProofKeyInput::from_source_hashes(hashes_restored, bin_v2);
        assert_eq!(cache.lookup_input(&input_bin_v2), CasLookupOutcome::Miss);

        // 4. 1-byte tampered cache JSON -> fail-closed Tampered (never false HIT)
        let mut raw = fs::read(&entry_path).expect("read stored CAS entry");
        let pos = raw
            .windows(6)
            .position(|w| w == b"passed")
            .expect("verdict:passed present");
        raw[pos] = b'P';
        fs::write(&entry_path, &raw).expect("write tampered CAS entry");

        match cache.lookup(&key_v1) {
            CasLookupOutcome::Tampered { .. } => {}
            other => panic!("expected fail-closed Tampered on 1-byte tamper, got {other:?}"),
        }

        let _ = fs::remove_dir_all(&cas_dir);
        let _ = fs::remove_dir_all(&src_dir);
    }

    #[cfg(unix)]
    #[test]
    fn disk_cache_rejects_symlinks_at_root_shard_and_entry_fail_closed() {
        use std::os::unix::fs::symlink;

        let base = unique_temp_dir("symlink");
        let outside = base.join("outside");
        fs::create_dir_all(&outside).expect("create outside dir");
        let outside_file = outside.join("victim.json");
        fs::write(&outside_file, b"{}").expect("write outside file");

        let bin = CaBlobDigest::from_bytes(b"vein-binary-symlink");
        let key = CasProofKeyInput::from_raw_sources(
            [("src/lib.rs", b"pub fn s() -> u8 { 1 }\n".as_slice())],
            bin.clone(),
        )
        .compute_key();
        let record = CasProofRecord::new(
            key.clone(),
            bin,
            1,
            vein_core::cas_proof_cache::CasProofVerdict::Passed,
            r#"{"findings":[]}"#.to_owned(),
        );

        // 1. Symlinked CAS root -> rejected on store and lookup.
        let root_link = base.join("cas-root-link");
        symlink(&outside, &root_link).expect("symlink root");
        let root_cache = DiskCasProofCache::new(root_link);
        assert!(
            root_cache
                .store(&record)
                .expect_err("symlink root store must fail")
                .contains("symlinked")
        );
        assert!(matches!(
            root_cache.lookup(&key),
            CasLookupOutcome::Tampered { reason } if reason.contains("symlinked")
        ));

        // 2. Symlinked shard directory `<root>/<2-hex>` -> rejected on store and lookup.
        let cas_shard = base.join("cas-shard");
        fs::create_dir_all(&cas_shard).expect("create cas-shard");
        let shard_prefix = &key.as_str()[..2];
        symlink(&outside, cas_shard.join(shard_prefix)).expect("symlink shard");
        let shard_cache = DiskCasProofCache::new(cas_shard);
        assert!(
            shard_cache
                .store(&record)
                .expect_err("symlink shard store must fail")
                .contains("symlinked")
        );
        assert!(matches!(
            shard_cache.lookup(&key),
            CasLookupOutcome::Tampered { reason } if reason.contains("symlinked")
        ));

        // 3. Symlinked entry `<root>/<2-hex>/<64-hex>.json` -> rejected on store and lookup.
        let cas_entry = base.join("cas-entry");
        let entry_path = cas_entry.join(cas_entry_rel_path(&key));
        fs::create_dir_all(entry_path.parent().expect("shard parent")).expect("create shard dir");
        symlink(&outside_file, &entry_path).expect("symlink entry");
        let entry_cache = DiskCasProofCache::new(cas_entry);
        assert!(
            entry_cache
                .store(&record)
                .expect_err("symlink entry store must fail")
                .contains("symlinked")
        );
        assert!(matches!(
            entry_cache.lookup(&key),
            CasLookupOutcome::Tampered { reason } if reason.contains("symlinked")
        ));

        let _ = fs::remove_dir_all(&base);
    }
}
