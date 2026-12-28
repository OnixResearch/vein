//! Content-addressed incremental extraction cache.
//!
//! Parsing and alpha-normalizing every file dominates repeat scans of large repo fleets.
//! [`FileExtraction`] is a pure function of the file contents and the extraction
//! thresholds, so it is cached under `(config fingerprint, file BLAKE3)` in one compact
//! binary file (default `$XDG_CACHE_HOME/vein/extract-cache-v2.bin`). The file also
//! records the BLAKE3 of the running `vein` executable: a rebuilt binary may normalize
//! differently, so its cache starts empty instead of serving stale extractions.
//!
//! On-disk layout (integers little-endian, `varint` = unsigned LEB128):
//!
//! ```text
//! b"VEINCAC2"                      magic
//! u32                              CACHE_SCHEMA_VERSION
//! u32 len + bytes                  build id (UTF-8)
//! u32                              entry count (<= MAX_CACHE_ENTRIES)
//! varint count, (varint len + bytes)*  string table, shared by every entry
//! u32 * entry count                encoded byte length of each entry
//! entry*                           entries (string-table ids, raw 32-byte hashes)
//! [u8; 32]                         BLAKE3 of every preceding byte
//! ```
//!
//! Every string (tokens, symbols, signatures, fingerprints) is a string-table id, so the
//! repeated Rust tokens that dominate an extraction cost one or two bytes each; 64-digit
//! lowercase hex hashes are stored as their raw 32 bytes. The per-entry length table lets
//! entries decode in parallel.
//!
//! The cache never fails a scan: a missing, symlinked (the file or any ancestor
//! directory), oversized, truncated, corrupt, or mismatched file loads as an empty cache,
//! and the file is rewritten (atomically, via a sibling temp file) whenever its entries
//! change. Decoding validates every length against the remaining bytes and charges every
//! allocation to a budget proportional to the file size, so a hostile file can neither
//! panic nor exhaust memory.

use std::collections::{BTreeMap, HashMap};
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use rayon::prelude::*;
use vein_core::ca_store::{CaBlobDigest, extraction_cache_key};
use vein_core::normalize::{ExtractedUnit, FileExtraction, TypeDecl};
use vein_core::{Analyzer, SourceLanguage, TypeDeclKind, TypeShape, UnitKind, Visibility};

use crate::ca_store::{CaDiskStore, MAX_CA_EXTRACTION_BLOB_BYTES, is_symlink_error};
use crate::cli::{CacheMode, CacheOptions};
use crate::walk::SourceFile;

/// Bumped whenever the on-disk layout or the meaning of a cached entry changes.
pub const CACHE_SCHEMA_VERSION: u32 = 3;

/// Cache file name under `<cache dir>/vein/`.
const CACHE_FILE_NAME: &str = "extract-cache-v2.bin";

/// Upper bound on cached files so the cache never grows without limit.
pub const MAX_CACHE_ENTRIES: usize = 50_000;

const CACHE_MAGIC: [u8; 8] = *b"VEINCAC2";
const SINGLE_EXTRACTION_MAGIC: [u8; 8] = *b"VEINEXT1";
/// Larger cache files are neither read nor written.
const MAX_CACHE_FILE_BYTES: u64 = 256 * 1024 * 1024;
const CHECKSUM_BYTES: usize = 32;
/// Decoded memory may be at most this multiple of the file size and never more than
/// [`MAX_DECODED_BYTES`]. A one-byte token id decodes to a 24-byte `String` plus its
/// text, so real caches expand by a few dozen times; a hostile file cannot go further.
const DECODE_EXPANSION_LIMIT: u64 = 128;
const MAX_DECODED_BYTES: u64 = 4 * 1024 * 1024 * 1024;
/// Granularity at which parallel entry decoders draw from the shared budget.
const DECODE_BUDGET_CHUNK: u64 = 64 * 1024;
/// Monotonic counter so concurrent `save_atomic` calls in one process never share a temp path.
static NEXT_TEMP_SUFFIX: AtomicU64 = AtomicU64::new(0);

/// Hash field tags: raw 32 bytes of a lowercase hex digest, a string-table id, or (for
/// `literal_blake3` only) equal to the unit's `blake3_hex`.
const HASH_RAW: u8 = 0;
const HASH_STRING: u8 = 1;
const HASH_SAME_AS_UNIT: u8 = 2;

/// `strict_tokens` tags: a full token list, or a patch of the positions where it differs
/// from the equally long `normalized_tokens` (only literals do).
const STRICT_FULL: u8 = 0;
const STRICT_PATCH: u8 = 1;

/// Extraction settings an entry depends on, besides the file contents.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CacheKey {
    pub schema_version: u32,
    pub min_fn_tokens: usize,
    pub min_file_tokens: usize,
    pub min_block_tokens: Option<usize>,
    /// Frontend that produced the entry: identical bytes extract differently per language.
    pub language: SourceLanguage,
}

impl CacheKey {
    #[cfg(test)]
    pub fn new(min_fn_tokens: usize, min_file_tokens: usize) -> Self {
        Self::with_blocks(min_fn_tokens, min_file_tokens, None)
    }

    /// Rust extraction key.
    pub fn with_blocks(
        min_fn_tokens: usize,
        min_file_tokens: usize,
        min_block_tokens: Option<usize>,
    ) -> Self {
        Self {
            schema_version: CACHE_SCHEMA_VERSION,
            min_fn_tokens,
            min_file_tokens,
            min_block_tokens,
            language: SourceLanguage::Rust,
        }
    }

    /// The same settings for files extracted by `language`'s frontend.
    pub fn for_language(self, language: SourceLanguage) -> Self {
        Self { language, ..self }
    }

    /// Stable string form used as the outer cache key. Rust keys keep their historical
    /// form so existing caches stay warm; other languages append `:lang-<name>`.
    pub fn fingerprint(&self) -> String {
        let mut fingerprint = format!(
            "v{}:fn{}:file{}",
            self.schema_version, self.min_fn_tokens, self.min_file_tokens
        );
        if let Some(blk) = self.min_block_tokens {
            fingerprint.push_str(&format!(":blk{blk}"));
        }
        if self.language != SourceLanguage::Rust {
            fingerprint.push_str(&format!(":lang-{}", self.language.name()));
        }
        fingerprint
    }
}

/// BLAKE3 hex digest of a source file's contents.
pub fn file_blake3(source: &str) -> String {
    blake3::hash(source.as_bytes()).to_hex().to_string()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CacheStats {
    pub entries: usize,
    pub hits: usize,
    pub misses: usize,
}

/// In-memory view of the cache file: `fingerprint -> file BLAKE3 -> extraction`.
#[derive(Debug)]
pub struct ExtractionCache {
    build_id: String,
    entries: Entries,
    len: usize,
    /// Entries changed since load (or an invalid file was found), so an unchanged cache
    /// is not rewritten.
    dirty: bool,
    hits: AtomicUsize,
    misses: AtomicUsize,
}

type Entries = BTreeMap<String, BTreeMap<String, FileExtraction>>;

/// One decoded entry: `(fingerprint, file blake3, extraction)`.
type CacheEntry = (String, String, FileExtraction);

impl ExtractionCache {
    pub fn empty(build_id: &str) -> Self {
        Self {
            build_id: build_id.to_owned(),
            entries: BTreeMap::new(),
            len: 0,
            dirty: false,
            hits: AtomicUsize::new(0),
            misses: AtomicUsize::new(0),
        }
    }

    /// Load the cache written by the same `build_id`. A missing, symlinked, unreadable,
    /// oversized, corrupt, or mismatched (schema, build, or checksum) file yields an
    /// empty cache; an invalid regular file is marked for rewrite.
    pub fn load(path: &Path, build_id: &str) -> Self {
        let mut cache = Self::empty(build_id);
        let bytes = match read_cache_file(path) {
            CacheRead::Absent | CacheRead::Refused => return cache,
            CacheRead::Invalid => {
                cache.dirty = true;
                return cache;
            }
            CacheRead::Bytes(bytes) => bytes,
        };
        let Some(entries) = decode_cache(&bytes, build_id) else {
            cache.dirty = true;
            return cache;
        };
        let stored = entries.len();
        for (fingerprint, hash, extraction) in entries {
            cache.insert(fingerprint, hash, extraction);
        }
        // Rewrite on save only if duplicate entries were dropped or entries evicted.
        cache.dirty = cache.len != stored;
        cache
    }

    /// Whether an entry exists, without touching hit/miss statistics.
    pub fn contains(&self, config_fingerprint: &str, file_blake3: &str) -> bool {
        self.entries
            .get(config_fingerprint)
            .is_some_and(|files| files.contains_key(file_blake3))
    }

    /// Look up an extraction, counting a hit or a miss.
    pub fn get(&self, config_fingerprint: &str, file_blake3: &str) -> Option<&FileExtraction> {
        let found = self
            .entries
            .get(config_fingerprint)
            .and_then(|files| files.get(file_blake3));
        let counter = if found.is_some() {
            &self.hits
        } else {
            &self.misses
        };
        counter.fetch_add(1, Ordering::Relaxed);
        found
    }

    /// Insert or replace an entry. At [`MAX_CACHE_ENTRIES`], one existing entry is evicted
    /// first, preferring entries recorded under a different configuration fingerprint.
    pub fn insert(
        &mut self,
        config_fingerprint: String,
        file_blake3: String,
        extraction: FileExtraction,
    ) {
        if !self.contains(&config_fingerprint, &file_blake3) {
            if self.len >= MAX_CACHE_ENTRIES {
                self.evict_one(&config_fingerprint);
            }
            self.len += 1;
        }
        self.entries
            .entry(config_fingerprint)
            .or_default()
            .insert(file_blake3, extraction);
        self.dirty = true;
    }

    fn evict_one(&mut self, keep_fingerprint: &str) {
        let victim = self
            .entries
            .keys()
            .find(|fp| fp.as_str() != keep_fingerprint)
            .or_else(|| self.entries.keys().next())
            .cloned();
        let Some(victim) = victim else {
            return;
        };
        if let Some(files) = self.entries.get_mut(&victim) {
            if files.pop_first().is_some() {
                self.len -= 1;
                self.dirty = true;
            }
            if files.is_empty() {
                self.entries.remove(&victim);
            }
        }
    }

    /// Whether entries changed since the cache was loaded or created.
    pub fn is_dirty(&self) -> bool {
        self.dirty
    }

    pub fn stats(&self) -> CacheStats {
        CacheStats {
            entries: self.len,
            hits: self.hits.load(Ordering::Relaxed),
            misses: self.misses.load(Ordering::Relaxed),
        }
    }

    /// Write the cache to `path` via a sibling `*.tmp.<pid>` file and an atomic rename.
    /// Refuses a cache file or any ancestor directory that is a symlink, before creating
    /// directories and again before writing.
    pub fn save_atomic(&self, path: &Path) -> Result<(), String> {
        let (dir, file_name) = match (path.parent(), path.file_name()) {
            (Some(dir), Some(name)) => (dir, name),
            _ => return Err(format!("invalid cache path {}", path.display())),
        };
        reject_symlinks(path)?;
        fs::create_dir_all(dir)
            .map_err(|e| format!("failed to create cache directory {}: {e}", dir.display()))?;
        reject_symlinks(path)?;
        let bytes = encode_cache(&self.build_id, &self.entries)?;

        let mut tmp_name: OsString = file_name.to_owned();
        let seq = NEXT_TEMP_SUFFIX.fetch_add(1, Ordering::Relaxed);
        tmp_name.push(format!(".tmp.{}.{seq}", std::process::id()));
        let tmp = dir.join(tmp_name);
        match fs::remove_file(&tmp) {
            Ok(()) => {}
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) => return Err(format!("failed to remove stale {}: {e}", tmp.display())),
        }
        let io_err = |e: std::io::Error| format!("failed to write {}: {e}", tmp.display());
        let written = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp)
            .map_err(|e| format!("failed to create {}: {e}", tmp.display()))
            .and_then(|mut file| {
                file.write_all(&bytes).map_err(io_err)?;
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
        if written.is_err() {
            let _ = fs::remove_file(&tmp);
        }
        written
    }

    /// Delete the cache file at `path` (absent is fine). Refuses a symlinked cache file
    /// or ancestor directory so `--clear-cache` can never delete through a symlink.
    pub fn clear(path: &Path) -> Result<(), String> {
        reject_symlinks(path)?;
        match fs::remove_file(path) {
            Ok(()) => Ok(()),
            Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
            Err(e) => Err(format!("failed to clear cache {}: {e}", path.display())),
        }
    }
}

/// Outcome of reading the cache file.
enum CacheRead {
    Absent,
    /// A symlink (file or ancestor), non-regular file, or unopenable path: left alone.
    Refused,
    /// An oversized or unreadable regular file: replaced on the next save.
    Invalid,
    Bytes(Vec<u8>),
}

fn read_cache_file(path: &Path) -> CacheRead {
    if reject_symlinks(path).is_err() {
        return CacheRead::Refused;
    }
    let checked = match fs::symlink_metadata(path) {
        Ok(meta) => meta,
        Err(e) if e.kind() == ErrorKind::NotFound => return CacheRead::Absent,
        Err(_) => return CacheRead::Refused,
    };
    if !checked.file_type().is_file() {
        return CacheRead::Refused;
    }
    if checked.len() > MAX_CACHE_FILE_BYTES {
        return CacheRead::Invalid;
    }
    let Ok(file) = File::open(path) else {
        return CacheRead::Refused;
    };
    // The opened file must be the regular file just checked, not a swapped-in link.
    if !file
        .metadata()
        .is_ok_and(|opened| same_file(&checked, &opened))
    {
        return CacheRead::Refused;
    }
    let mut bytes = Vec::with_capacity(usize::try_from(checked.len()).unwrap_or(0));
    match file.take(MAX_CACHE_FILE_BYTES + 1).read_to_end(&mut bytes) {
        Ok(read) if read as u64 <= MAX_CACHE_FILE_BYTES => CacheRead::Bytes(bytes),
        _ => CacheRead::Invalid,
    }
}

#[cfg(unix)]
pub(crate) fn same_file(checked: &fs::Metadata, opened: &fs::Metadata) -> bool {
    use std::os::unix::fs::MetadataExt;
    checked.dev() == opened.dev() && checked.ino() == opened.ino()
}

#[cfg(not(unix))]
pub(crate) fn same_file(_checked: &fs::Metadata, opened: &fs::Metadata) -> bool {
    opened.file_type().is_file()
}

/// Whether a symlink at `candidate` must be refused: a leaf symlink (`is_leaf`) is ALWAYS
/// refused even when owned by root; ancestor symlinks are exempt only when root-owned
/// (such as macOS `/var` -> `/private/var`).
fn should_refuse_symlink(is_leaf: bool, root_owned: bool) -> bool {
    is_leaf || !root_owned
}

/// Return `true` if `err` is Unix `ELOOP` (symlink loop or `O_NOFOLLOW` symlink hit).
pub(crate) fn is_eloop(err: &std::io::Error) -> bool {
    #[cfg(target_os = "linux")]
    const ELOOP: i32 = 40;

    #[cfg(any(
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))]
    const ELOOP: i32 = 62;

    #[cfg(any(
        target_os = "linux",
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))]
    {
        err.raw_os_error() == Some(ELOOP)
    }

    #[cfg(not(any(
        target_os = "linux",
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    )))]
    {
        let _ = err;
        false
    }
}

fn reject_symlinks_relative_to(path: &Path, base_dir: Option<&Path>) -> Result<(), String> {
    if path.as_os_str().is_empty() {
        return Err("refusing empty cache path".to_owned());
    }
    let abs_path = if path.is_absolute() {
        path.to_path_buf()
    } else if let Some(base) = base_dir {
        base.join(path)
    } else {
        std::env::current_dir()
            .map_err(|e| {
                format!(
                    "failed to resolve current directory for cache path {}: {e}",
                    path.display()
                )
            })?
            .join(path)
    };

    let mut prefixes = Vec::new();
    let mut current = PathBuf::new();
    for component in abs_path.components() {
        current.push(component.as_os_str());
        prefixes.push(current.clone());
    }

    let last_idx = prefixes.len().saturating_sub(1);
    for (idx, candidate) in prefixes.iter().enumerate() {
        let is_leaf = idx == last_idx;
        match fs::symlink_metadata(candidate) {
            Ok(meta) => {
                if meta.file_type().is_symlink()
                    && should_refuse_symlink(is_leaf, is_root_owned(&meta))
                {
                    return Err(format!(
                        "refusing to use symlinked cache path {}",
                        candidate.display()
                    ));
                }
            }
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) if is_eloop(&e) => {
                return Err(format!(
                    "refusing to use symlinked cache path {}: {e}",
                    candidate.display()
                ));
            }
            Err(e) => {
                return Err(format!(
                    "failed to inspect cache path {}: {e}",
                    candidate.display()
                ));
            }
        }
    }
    Ok(())
}

/// Refuse `path` when it or any existing ancestor is a symlink, or when `symlink_metadata`
/// fails with any error other than `ErrorKind::NotFound` (such as `ELOOP` or `PermissionDenied`).
///
/// Relative paths are absolutized against `std::env::current_dir()` before walking ancestors
/// so symlinked ancestors above a relative root cannot bypass the check. Root-owned ancestor
/// links (such as macOS `/var` -> `/private/var`) are system layout only root could have
/// planted; the leaf `path` itself is always refused when it is a symlink.
pub(crate) fn reject_symlinks(path: &Path) -> Result<(), String> {
    reject_symlinks_relative_to(path, None)
}

#[cfg(unix)]
fn is_root_owned(meta: &fs::Metadata) -> bool {
    use std::os::unix::fs::MetadataExt;
    meta.uid() == 0
}

#[cfg(not(unix))]
fn is_root_owned(_meta: &fs::Metadata) -> bool {
    false
}

// ---------------------------------------------------------------------------
// Binary encoding
// ---------------------------------------------------------------------------

/// First-occurrence-ordered string table, so encoding is deterministic.
#[derive(Default)]
struct StringTable<'a> {
    strings: Vec<&'a str>,
    ids: HashMap<&'a str, u64>,
}

impl<'a> StringTable<'a> {
    fn id(&mut self, s: &'a str) -> u64 {
        let next = self.strings.len() as u64;
        *self.ids.entry(s).or_insert_with(|| {
            self.strings.push(s);
            next
        })
    }
}

fn put_varint(out: &mut Vec<u8>, mut value: u64) {
    while value >= 0x80 {
        out.push((value as u8) | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

fn put_u32(out: &mut Vec<u8>, value: usize, what: &str) -> Result<(), String> {
    let value = u32::try_from(value).map_err(|_| format!("cache {what} {value} exceeds u32"))?;
    out.extend_from_slice(&value.to_le_bytes());
    Ok(())
}

fn put_len(out: &mut Vec<u8>, len: usize) {
    put_varint(out, len as u64);
}

struct EntryEncoder<'a, 't> {
    out: Vec<u8>,
    table: &'t mut StringTable<'a>,
}

impl<'a> EntryEncoder<'a, '_> {
    fn string(&mut self, s: &'a str) {
        let id = self.table.id(s);
        put_varint(&mut self.out, id);
    }

    fn strings(&mut self, items: &'a [String]) {
        put_len(&mut self.out, items.len());
        for item in items {
            self.string(item);
        }
    }

    fn hash(&mut self, hex: &'a str) {
        match raw_hash(hex) {
            Some(raw) => {
                self.out.push(HASH_RAW);
                self.out.extend_from_slice(&raw);
            }
            None => {
                self.out.push(HASH_STRING);
                self.string(hex);
            }
        }
    }

    fn usize(&mut self, value: usize) {
        put_varint(&mut self.out, value as u64);
    }

    fn bool(&mut self, value: bool) {
        self.out.push(u8::from(value));
    }

    fn entry(&mut self, fingerprint: &'a str, hash: &'a str, extraction: &'a FileExtraction) {
        self.string(fingerprint);
        self.hash(hash);
        self.extraction(extraction);
    }

    fn extraction(&mut self, extraction: &'a FileExtraction) {
        put_len(&mut self.out, extraction.units.len());
        for unit in &extraction.units {
            self.unit(unit);
        }
        put_len(&mut self.out, extraction.type_decls.len());
        for decl in &extraction.type_decls {
            self.out.push(type_kind_tag(decl.kind));
            self.string(&decl.name);
            self.usize(decl.line);
        }
        put_len(&mut self.out, extraction.type_shapes.len());
        for shape in &extraction.type_shapes {
            self.out.push(type_kind_tag(shape.kind));
            self.string(&shape.name);
            self.usize(shape.line);
            self.bool(shape.is_test);
            self.usize(shape.member_count);
            self.strings(&shape.serde_attrs);
            self.string(&shape.canonical_signature);
            self.hash(&shape.shape_blake3);
        }
    }

    fn unit(&mut self, unit: &'a ExtractedUnit) {
        self.out.push(unit_kind_tag(unit.kind));
        self.string(&unit.symbol_name);
        self.usize(unit.start_line);
        self.usize(unit.end_line);
        self.usize(unit.line_count);
        self.strings(&unit.normalized_tokens);
        self.hash(&unit.blake3_hex);
        self.strict_tokens(&unit.normalized_tokens, &unit.strict_tokens);
        self.hash(&unit.strict_blake3);
        if unit.literal_blake3 == unit.blake3_hex {
            self.out.push(HASH_SAME_AS_UNIT);
        } else {
            self.hash(&unit.literal_blake3);
        }
        self.bool(unit.is_test);
        self.out.push(visibility_tag(unit.visibility));
    }

    fn strict_tokens(&mut self, normalized: &'a [String], strict: &'a [String]) {
        if normalized.len() != strict.len() {
            self.out.push(STRICT_FULL);
            self.strings(strict);
            return;
        }
        self.out.push(STRICT_PATCH);
        let diffs: Vec<(usize, &'a str)> = normalized
            .iter()
            .zip(strict)
            .enumerate()
            .filter(|(_, (n, s))| n != s)
            .map(|(i, (_, s))| (i, s.as_str()))
            .collect();
        put_len(&mut self.out, diffs.len());
        let mut previous = 0;
        for (index, token) in diffs {
            self.usize(index - previous);
            self.string(token);
            previous = index;
        }
    }
}

/// The 32 bytes of a 64-digit lowercase hex digest; `None` for any other string, which
/// is stored verbatim so every value round-trips exactly.
fn raw_hash(hex: &str) -> Option<[u8; 32]> {
    let digits = hex.as_bytes();
    if digits.len() != 64 {
        return None;
    }
    let nibble = |d: u8| match d {
        b'0'..=b'9' => Some(d - b'0'),
        b'a'..=b'f' => Some(d - b'a' + 10),
        _ => None,
    };
    let mut raw = [0u8; 32];
    for (byte, &[hi, lo]) in raw.iter_mut().zip(digits.as_chunks::<2>().0) {
        *byte = (nibble(hi)? << 4) | nibble(lo)?;
    }
    Some(raw)
}

fn unit_kind_tag(kind: UnitKind) -> u8 {
    match kind {
        UnitKind::Function => 0,
        UnitKind::Method => 1,
        UnitKind::File => 2,
        UnitKind::Block => 3,
    }
}

fn unit_kind_from_tag(tag: u8) -> Option<UnitKind> {
    match tag {
        0 => Some(UnitKind::Function),
        1 => Some(UnitKind::Method),
        2 => Some(UnitKind::File),
        3 => Some(UnitKind::Block),
        _ => None,
    }
}

fn visibility_tag(vis: Visibility) -> u8 {
    match vis {
        Visibility::Private => 0,
        Visibility::Restricted => 1,
        Visibility::Public => 2,
    }
}

fn visibility_from_tag(tag: u8) -> Option<Visibility> {
    match tag {
        0 => Some(Visibility::Private),
        1 => Some(Visibility::Restricted),
        2 => Some(Visibility::Public),
        _ => None,
    }
}

fn type_kind_tag(kind: TypeDeclKind) -> u8 {
    match kind {
        TypeDeclKind::Struct => 0,
        TypeDeclKind::Enum => 1,
        TypeDeclKind::Trait => 2,
    }
}

fn type_kind_from_tag(tag: u8) -> Option<TypeDeclKind> {
    match tag {
        0 => Some(TypeDeclKind::Struct),
        1 => Some(TypeDeclKind::Enum),
        2 => Some(TypeDeclKind::Trait),
        _ => None,
    }
}

/// Serialize the cache into the module-level binary layout.
fn encode_cache(build_id: &str, entries: &Entries) -> Result<Vec<u8>, String> {
    let flat: Vec<(&str, &str, &FileExtraction)> = entries
        .iter()
        .flat_map(|(fp, files)| {
            files
                .iter()
                .map(move |(hash, ex)| (fp.as_str(), hash.as_str(), ex))
        })
        .collect();
    // Each entry is encoded in parallel against its own first-occurrence string table.
    let encoded: Vec<(Vec<&str>, Vec<u8>)> = flat
        .par_iter()
        .map(|&(fingerprint, hash, extraction)| {
            let mut table = StringTable::default();
            let mut encoder = EntryEncoder {
                out: Vec::new(),
                table: &mut table,
            };
            encoder.entry(fingerprint, hash, extraction);
            let body = encoder.out;
            (table.strings, body)
        })
        .collect();
    // Merging the local tables in entry order keeps the global table deterministic;
    // each entry is prefixed with the global ids of its local strings.
    let mut global = StringTable::default();
    let prefixes: Vec<Vec<u8>> = encoded
        .iter()
        .map(|(locals, _)| {
            let mut prefix = Vec::with_capacity(locals.len() * 3 + 5);
            put_len(&mut prefix, locals.len());
            for s in locals {
                put_varint(&mut prefix, global.id(s));
            }
            prefix
        })
        .collect();
    let table_bytes: usize = global.strings.iter().map(|s| s.len() + 2).sum();
    let body_bytes: usize = encoded.iter().map(|(_, b)| b.len() + 4).sum();
    let prefix_bytes: usize = prefixes.iter().map(Vec::len).sum();
    let mut out = Vec::with_capacity(64 + build_id.len() + table_bytes + prefix_bytes + body_bytes);
    out.extend_from_slice(&CACHE_MAGIC);
    out.extend_from_slice(&CACHE_SCHEMA_VERSION.to_le_bytes());
    put_u32(&mut out, build_id.len(), "build id length")?;
    out.extend_from_slice(build_id.as_bytes());
    put_u32(&mut out, encoded.len(), "entry count")?;
    put_len(&mut out, global.strings.len());
    for s in &global.strings {
        put_len(&mut out, s.len());
        out.extend_from_slice(s.as_bytes());
    }
    for (prefix, (_, body)) in prefixes.iter().zip(&encoded) {
        put_u32(&mut out, prefix.len() + body.len(), "entry length")?;
    }
    for (prefix, (_, body)) in prefixes.iter().zip(&encoded) {
        out.extend_from_slice(prefix);
        out.extend_from_slice(body);
    }
    let checksum = blake3::hash(&out);
    out.extend_from_slice(checksum.as_bytes());
    if out.len() as u64 > MAX_CACHE_FILE_BYTES {
        return Err(format!(
            "cache would be {} bytes, over the {MAX_CACHE_FILE_BYTES}-byte limit",
            out.len()
        ));
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Binary decoding
// ---------------------------------------------------------------------------

/// Bounds-checked cursor; every read returns `None` instead of reading past the end.
struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    fn is_at_end(&self) -> bool {
        self.remaining() == 0
    }

    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.pos.checked_add(n)?;
        let slice = self.bytes.get(self.pos..end)?;
        self.pos = end;
        Some(slice)
    }

    fn u8(&mut self) -> Option<u8> {
        self.take(1)?.first().copied()
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }

    fn u32_usize(&mut self) -> Option<usize> {
        usize::try_from(self.u32()?).ok()
    }

    fn varint(&mut self) -> Option<u64> {
        let mut value = 0u64;
        for shift in (0..64).step_by(7) {
            let byte = self.u8()?;
            let part = u64::from(byte & 0x7f);
            if shift == 63 && part > 1 {
                return None;
            }
            value |= part << shift;
            if byte & 0x80 == 0 {
                return Some(value);
            }
        }
        None
    }

    fn usize(&mut self) -> Option<usize> {
        usize::try_from(self.varint()?).ok()
    }

    /// An element count; every element encodes to at least one byte, so a count beyond
    /// the remaining bytes is corrupt.
    fn count(&mut self) -> Option<usize> {
        let n = self.usize()?;
        (n <= self.remaining()).then_some(n)
    }

    fn bool(&mut self) -> Option<bool> {
        match self.u8()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }
}

/// Decode budget shared by parallel entry decoders, in bytes of decoded memory.
struct Budget(AtomicU64);

impl Budget {
    fn for_file(file_len: usize) -> Self {
        let limit = (file_len as u64)
            .saturating_mul(DECODE_EXPANSION_LIMIT)
            .min(MAX_DECODED_BYTES);
        Self(AtomicU64::new(limit))
    }

    fn refund(&self, amount: u64) {
        self.0.fetch_add(amount, Ordering::Relaxed);
    }

    fn draw(&self, amount: u64) -> Option<()> {
        self.0
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |left| {
                left.checked_sub(amount)
            })
            .ok()
            .map(|_| ())
    }
}

struct EntryDecoder<'a, 'b> {
    r: Reader<'a>,
    global: &'b [&'a str],
    /// This entry's strings, resolved from its prefix of global ids.
    table: Vec<&'a str>,
    budget: &'b Budget,
    /// Bytes drawn from `budget` but not yet charged locally.
    reserve: u64,
}

impl<'a> EntryDecoder<'a, '_> {
    /// Account for `bytes` of decoded memory before allocating it.
    fn charge(&mut self, bytes: usize) -> Option<()> {
        let bytes = bytes as u64;
        if bytes > self.reserve {
            let shortfall = bytes - self.reserve;
            let chunk = shortfall.max(DECODE_BUDGET_CHUNK);
            let drawn = match self.budget.draw(chunk) {
                Some(()) => chunk,
                None => self.budget.draw(shortfall).map(|()| shortfall)?,
            };
            self.reserve += drawn;
        }
        self.reserve -= bytes;
        Some(())
    }

    fn vec<T>(&mut self, mut item: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let n = self.r.count()?;
        self.charge(n.checked_mul(size_of::<T>())?)?;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(item(self)?);
        }
        Some(out)
    }

    fn string(&mut self) -> Option<String> {
        let s = *self.table.get(self.r.usize()?)?;
        self.charge(s.len())?;
        Some(s.to_owned())
    }

    fn strings(&mut self) -> Option<Vec<String>> {
        self.vec(Self::string)
    }

    fn hash(&mut self) -> Option<String> {
        match self.r.u8()? {
            HASH_RAW => {
                let raw: [u8; 32] = self.r.take(32)?.try_into().ok()?;
                self.charge(64)?;
                Some(blake3::Hash::from_bytes(raw).to_hex().to_string())
            }
            HASH_STRING => self.string(),
            _ => None,
        }
    }

    fn strict_tokens(&mut self, normalized: &[String]) -> Option<Vec<String>> {
        match self.r.u8()? {
            STRICT_FULL => self.strings(),
            STRICT_PATCH => {
                let heap: usize = normalized.iter().map(String::len).sum();
                self.charge(normalized.len().checked_mul(size_of::<String>())? + heap)?;
                let mut tokens = normalized.to_vec();
                let mut index = 0usize;
                for _ in 0..self.r.count()? {
                    index = index.checked_add(self.r.usize()?)?;
                    let token = self.string()?;
                    *tokens.get_mut(index)? = token;
                }
                Some(tokens)
            }
            _ => None,
        }
    }

    fn type_kind(&mut self) -> Option<TypeDeclKind> {
        type_kind_from_tag(self.r.u8()?)
    }

    fn unit(&mut self) -> Option<ExtractedUnit> {
        let kind = unit_kind_from_tag(self.r.u8()?)?;
        let symbol_name = self.string()?;
        let start_line = self.r.usize()?;
        let end_line = self.r.usize()?;
        let line_count = self.r.usize()?;
        let normalized_tokens = self.strings()?;
        let blake3_hex = self.hash()?;
        let strict_tokens = self.strict_tokens(&normalized_tokens)?;
        let strict_blake3 = self.hash()?;
        let literal_blake3 = if self.r.peek() == Some(HASH_SAME_AS_UNIT) {
            self.r.u8()?;
            self.charge(blake3_hex.len())?;
            blake3_hex.clone()
        } else {
            self.hash()?
        };
        let is_test = self.r.bool()?;
        let visibility = visibility_from_tag(self.r.u8()?)?;
        Some(ExtractedUnit {
            kind,
            symbol_name,
            start_line,
            end_line,
            line_count,
            normalized_tokens,
            blake3_hex,
            strict_tokens,
            strict_blake3,
            literal_blake3,
            is_test,
            visibility,
        })
    }

    fn type_decl(&mut self) -> Option<TypeDecl> {
        Some(TypeDecl {
            kind: self.type_kind()?,
            name: self.string()?,
            line: self.r.usize()?,
        })
    }

    fn type_shape(&mut self) -> Option<TypeShape> {
        Some(TypeShape {
            kind: self.type_kind()?,
            name: self.string()?,
            line: self.r.usize()?,
            is_test: self.r.bool()?,
            member_count: self.r.usize()?,
            serde_attrs: self.strings()?,
            canonical_signature: self.string()?,
            shape_blake3: self.hash()?,
        })
    }

    fn extraction(&mut self) -> Option<FileExtraction> {
        Some(FileExtraction {
            units: self.vec(Self::unit)?,
            type_decls: self.vec(Self::type_decl)?,
            type_shapes: self.vec(Self::type_shape)?,
        })
    }

    fn entry(mut self) -> Option<CacheEntry> {
        let locals = self.r.count()?;
        self.charge(locals.checked_mul(size_of::<&str>())?)?;
        let mut table = Vec::with_capacity(locals);
        for _ in 0..locals {
            table.push(*self.global.get(self.r.usize()?)?);
        }
        self.table = table;
        let fingerprint = self.string()?;
        let hash = self.hash()?;
        let extraction = self.extraction()?;
        // Every entry must consume exactly its recorded length.
        if !self.r.is_at_end() {
            return None;
        }
        self.budget.refund(self.reserve);
        Some((fingerprint, hash, extraction))
    }
}

/// Decode a cache file written by this schema and `build_id`. The magic, schema, build id
/// and trailing checksum are all verified before any entry is decoded; any mismatch,
/// truncation, or malformed field yields `None`.
fn decode_cache(bytes: &[u8], build_id: &str) -> Option<Vec<CacheEntry>> {
    decode_cache_within(bytes, build_id, &Budget::for_file(bytes.len()))
}

fn decode_cache_within(bytes: &[u8], build_id: &str, budget: &Budget) -> Option<Vec<CacheEntry>> {
    let body_len = bytes.len().checked_sub(CHECKSUM_BYTES)?;
    let (body, checksum) = bytes.split_at(body_len);
    let mut r = Reader::new(body);
    if r.take(CACHE_MAGIC.len())? != CACHE_MAGIC || r.u32()? != CACHE_SCHEMA_VERSION {
        return None;
    }
    let build_len = r.u32_usize()?;
    if r.take(build_len)? != build_id.as_bytes() {
        return None;
    }
    if blake3::hash(body).as_bytes()[..] != *checksum {
        return None;
    }
    let entry_count = r.u32_usize()?;
    if entry_count > MAX_CACHE_ENTRIES {
        return None;
    }

    let string_count = r.count()?;
    budget.draw((string_count as u64).checked_mul(size_of::<&str>() as u64)?)?;
    let mut table: Vec<&str> = Vec::with_capacity(string_count);
    for _ in 0..string_count {
        let len = r.usize()?;
        table.push(std::str::from_utf8(r.take(len)?).ok()?);
    }

    let mut lengths = Vec::with_capacity(entry_count);
    for _ in 0..entry_count {
        lengths.push(r.u32_usize()?);
    }
    let mut slices = Vec::with_capacity(entry_count);
    for len in lengths {
        slices.push(r.take(len)?);
    }
    if !r.is_at_end() {
        return None;
    }
    slices
        .into_par_iter()
        .map(|slice| {
            EntryDecoder {
                r: Reader::new(slice),
                global: &table,
                table: Vec::new(),
                budget,
                reserve: 0,
            }
            .entry()
        })
        .collect()
}

/// Encode a single [`FileExtraction`] into a compact, deterministic binary blob suitable
/// for content-addressed storage.
///
/// Omits the source path and file hash so identical extractions from distinct files or
/// repositories deduplicate to the exact same BLAKE3 blob while still pinning
/// [`CACHE_SCHEMA_VERSION`] and `build_id`.
pub(crate) fn encode_single_extraction(
    build_id: &str,
    extraction: &FileExtraction,
) -> Result<Vec<u8>, String> {
    let mut table = StringTable::default();
    let mut encoder = EntryEncoder {
        out: Vec::new(),
        table: &mut table,
    };
    encoder.extraction(extraction);
    let body = encoder.out;

    let table_bytes: usize = table.strings.iter().map(|s| s.len() + 2).sum();
    let mut out = Vec::with_capacity(32 + build_id.len() + table_bytes + body.len());
    out.extend_from_slice(&SINGLE_EXTRACTION_MAGIC);
    out.extend_from_slice(&CACHE_SCHEMA_VERSION.to_le_bytes());
    put_u32(&mut out, build_id.len(), "build id length")?;
    out.extend_from_slice(build_id.as_bytes());
    put_len(&mut out, table.strings.len());
    for s in &table.strings {
        put_len(&mut out, s.len());
        out.extend_from_slice(s.as_bytes());
    }
    out.extend_from_slice(&body);
    if out.len() > MAX_CA_EXTRACTION_BLOB_BYTES {
        return Err(format!(
            "CA extraction blob would be {} bytes, over the {MAX_CA_EXTRACTION_BLOB_BYTES}-byte limit",
            out.len()
        ));
    }
    Ok(out)
}

/// Decode a single [`FileExtraction`] blob written by [`encode_single_extraction`],
/// validating magic, [`CACHE_SCHEMA_VERSION`], `build_id`, and decode memory budget.
pub(crate) fn decode_single_extraction(bytes: &[u8], build_id: &str) -> Option<FileExtraction> {
    let budget = Budget::for_file(bytes.len());
    let mut r = Reader::new(bytes);
    if r.take(SINGLE_EXTRACTION_MAGIC.len())? != SINGLE_EXTRACTION_MAGIC
        || r.u32()? != CACHE_SCHEMA_VERSION
    {
        return None;
    }
    let build_len = r.u32_usize()?;
    if r.take(build_len)? != build_id.as_bytes() {
        return None;
    }
    let string_count = r.count()?;
    budget.draw((string_count as u64).checked_mul(size_of::<&str>() as u64)?)?;
    let mut table: Vec<&str> = Vec::with_capacity(string_count);
    for _ in 0..string_count {
        let len = r.usize()?;
        table.push(std::str::from_utf8(r.take(len)?).ok()?);
    }
    let mut decoder = EntryDecoder {
        r,
        global: &[],
        table,
        budget: &budget,
        reserve: 0,
    };
    let extraction = decoder.extraction()?;
    if !decoder.r.is_at_end() {
        return None;
    }
    decoder.budget.refund(decoder.reserve);
    Some(extraction)
}

/// `$XDG_CACHE_HOME/vein`, else `$HOME/.cache/vein`; relative or empty values are
/// ignored per the XDG base-directory spec.
fn cache_root_from(xdg_cache_home: Option<OsString>, home: Option<OsString>) -> Option<PathBuf> {
    let absolute = |value: Option<OsString>| value.map(PathBuf::from).filter(|p| p.is_absolute());
    absolute(xdg_cache_home)
        .or_else(|| absolute(home).map(|home| home.join(".cache")))
        .map(|base| base.join("vein"))
}

/// `$XDG_CACHE_HOME/vein/<file>`, else `$HOME/.cache/vein/<file>`; relative or empty
/// values are ignored per the XDG base-directory spec.
fn cache_path_from(xdg_cache_home: Option<OsString>, home: Option<OsString>) -> Option<PathBuf> {
    cache_root_from(xdg_cache_home, home).map(|root| root.join(CACHE_FILE_NAME))
}

/// Default cache file location, or `None` when neither variable is usable.
pub fn default_cache_path() -> Option<PathBuf> {
    cache_path_from(std::env::var_os("XDG_CACHE_HOME"), std::env::var_os("HOME"))
}

/// Subdirectory under `<cache dir>/vein/` storing per-package dependency caches.
const DEP_CACHE_DIR_NAME: &str = "deps";

/// `$XDG_CACHE_HOME/vein/deps`, else `$HOME/.cache/vein/deps`.
fn dep_cache_dir_from(xdg_cache_home: Option<OsString>, home: Option<OsString>) -> Option<PathBuf> {
    cache_root_from(xdg_cache_home, home).map(|root| root.join(DEP_CACHE_DIR_NAME))
}

/// Default per-package dependency cache directory, or `None` when neither variable is
/// usable.
pub fn default_dep_cache_dir() -> Option<PathBuf> {
    dep_cache_dir_from(std::env::var_os("XDG_CACHE_HOME"), std::env::var_os("HOME"))
}

/// BLAKE3 of the running executable, identifying the extraction code that produced
/// cached entries.
fn current_build_id() -> Option<String> {
    let exe = std::env::current_exe().ok()?;
    let bytes = fs::read(exe).ok()?;
    Some(blake3::hash(&bytes).to_hex().to_string())
}

/// Outer cache key of every language for one set of extraction settings.
struct LanguageFingerprints {
    rust: String,
    nix: String,
    nickel: String,
    python: String,
    typescript: String,
    lean: String,
    nssa: String,
    c: String,
    go: String,
}

impl LanguageFingerprints {
    fn new(key: CacheKey) -> Self {
        let of = |lang| key.for_language(lang).fingerprint();
        Self {
            rust: of(SourceLanguage::Rust),
            nix: of(SourceLanguage::Nix),
            nickel: of(SourceLanguage::Nickel),
            python: of(SourceLanguage::Python),
            typescript: of(SourceLanguage::TypeScript),
            lean: of(SourceLanguage::Lean),
            nssa: of(SourceLanguage::Nssa),
            c: of(SourceLanguage::C),
            go: of(SourceLanguage::Go),
        }
    }

    fn get(&self, lang: SourceLanguage) -> &str {
        match lang {
            SourceLanguage::Rust => &self.rust,
            SourceLanguage::Nix => &self.nix,
            SourceLanguage::Nickel => &self.nickel,
            SourceLanguage::Python => &self.python,
            SourceLanguage::TypeScript => &self.typescript,
            SourceLanguage::Lean => &self.lean,
            SourceLanguage::Nssa => &self.nssa,
            SourceLanguage::C => &self.c,
            SourceLanguage::Go => &self.go,
        }
    }
}

/// Per-file content-addressed extraction cache backend backed by [`CaDiskStore`].
struct CaScanBackend {
    store: CaDiskStore,
    build_id: String,
    loaded: HashMap<CaBlobDigest, FileExtraction>,
    hits: usize,
    misses: usize,
    save_error: Option<String>,
    security_error: Option<String>,
}

enum CaProbe {
    InMemoryHit(CaBlobDigest),
    DiskHit(CaBlobDigest, FileExtraction),
    CorruptAndExtracted {
        key: CaBlobDigest,
        reason: String,
        fresh: Option<FileExtraction>,
    },
    Miss {
        key: CaBlobDigest,
        fresh: Option<FileExtraction>,
    },
    SecurityError(String),
}

impl CaScanBackend {
    fn new(store: CaDiskStore, build_id: String) -> Self {
        Self {
            store,
            build_id,
            loaded: HashMap::new(),
            hits: 0,
            misses: 0,
            save_error: None,
            security_error: None,
        }
    }

    fn ingest_files(
        &mut self,
        fingerprints: &LanguageFingerprints,
        analyzer: &mut Analyzer,
        repo: &str,
        files: &[(SourceFile, SourceLanguage)],
    ) {
        if self.security_error.is_some() {
            return;
        }
        let probes: Vec<CaProbe> = {
            let (store_ref, build_id, loaded_ref, analyzer_ref) = (
                &self.store,
                self.build_id.as_str(),
                &self.loaded,
                &*analyzer,
            );
            files
                .par_iter()
                .map(|(file, lang)| {
                    let file_hash = file_blake3(&file.source);
                    let fp = fingerprints.get(*lang);
                    let key = extraction_cache_key(build_id, fp, &file_hash);
                    if loaded_ref.contains_key(&key) {
                        return CaProbe::InMemoryHit(key);
                    }
                    match store_ref.get_extraction(&key) {
                        Ok(Some(bytes)) => match decode_single_extraction(&bytes, build_id) {
                            Some(extraction) => CaProbe::DiskHit(key, extraction),
                            None => CaProbe::CorruptAndExtracted {
                                key,
                                reason: "invalid or build-mismatched extraction payload".to_owned(),
                                fresh: analyzer_ref
                                    .extract_source_for_language(*lang, &file.source),
                            },
                        },
                        Ok(None) => CaProbe::Miss {
                            key,
                            fresh: analyzer_ref.extract_source_for_language(*lang, &file.source),
                        },
                        Err(err) if is_symlink_error(&err) => CaProbe::SecurityError(err),
                        Err(err) => CaProbe::CorruptAndExtracted {
                            key,
                            reason: err,
                            fresh: analyzer_ref.extract_source_for_language(*lang, &file.source),
                        },
                    }
                })
                .collect()
        };

        for ((file, lang), probe) in files.iter().zip(probes) {
            match probe {
                CaProbe::SecurityError(err) => {
                    if self.security_error.is_none() {
                        self.security_error = Some(err);
                    }
                    return;
                }
                CaProbe::InMemoryHit(key) => {
                    if let Some(cached) = self.loaded.get(&key) {
                        self.hits += 1;
                        ingest_for_path(analyzer, repo, file, *lang, cached);
                    }
                }
                CaProbe::DiskHit(key, extraction) => {
                    self.hits += 1;
                    ingest_for_path(analyzer, repo, file, *lang, &extraction);
                    self.loaded.entry(key).or_insert(extraction);
                }
                CaProbe::CorruptAndExtracted { key, reason, fresh } => {
                    if let Some(cached) = self.loaded.get(&key) {
                        self.hits += 1;
                        ingest_for_path(analyzer, repo, file, *lang, cached);
                        continue;
                    }
                    eprintln!(
                        "vein: warning: CA extraction entry {key} rejected ({reason}); re-extracting"
                    );
                    self.record_fresh(analyzer, repo, file, *lang, key, fresh);
                    if self.security_error.is_some() {
                        return;
                    }
                }
                CaProbe::Miss { key, fresh } => {
                    if let Some(cached) = self.loaded.get(&key) {
                        self.hits += 1;
                        ingest_for_path(analyzer, repo, file, *lang, cached);
                        continue;
                    }
                    self.record_fresh(analyzer, repo, file, *lang, key, fresh);
                    if self.security_error.is_some() {
                        return;
                    }
                }
            }
        }
    }

    fn record_fresh(
        &mut self,
        analyzer: &mut Analyzer,
        repo: &str,
        file: &SourceFile,
        lang: SourceLanguage,
        key: CaBlobDigest,
        fresh: Option<FileExtraction>,
    ) {
        self.misses += 1;
        match fresh {
            Some(extraction) => {
                ingest_for_path(analyzer, repo, file, lang, &extraction);
                match encode_single_extraction(&self.build_id, &extraction)
                    .and_then(|encoded| self.store.put_extraction(&key, &encoded))
                {
                    Ok(_) => {}
                    Err(err) if is_symlink_error(&err) => {
                        if self.security_error.is_none() {
                            self.security_error = Some(err);
                        }
                    }
                    Err(err) => {
                        if self.save_error.is_none() {
                            self.save_error = Some(err);
                        }
                    }
                }
                self.loaded.insert(key, extraction);
            }
            None => analyzer.record_parse_error(),
        }
    }

    fn stats(&self) -> CacheStats {
        let disk_entries = self.store.count_extraction_refs();
        CacheStats {
            entries: disk_entries.max(self.loaded.len()),
            hits: self.hits,
            misses: self.misses,
        }
    }
}

enum ScanCacheBackend {
    Monolithic {
        cache: ExtractionCache,
        /// `None` when persistence is disabled (`--no-cache` or no usable cache location).
        path: Option<PathBuf>,
    },
    CaStore(CaScanBackend),
}

/// Cache state for one scan: loaded entries, their persistence target, and the
/// per-language fingerprints of the active extraction settings.
pub struct ScanCache {
    backend: ScanCacheBackend,
    fingerprints: LanguageFingerprints,
}

/// Ingest one extraction, marking every unit of a non-Rust test path as test code.
///
/// Marking happens here rather than before caching because cache entries are keyed by
/// content, and identical content may live at both test and non-test paths.
fn ingest_for_path(
    analyzer: &mut Analyzer,
    repo: &str,
    file: &SourceFile,
    lang: SourceLanguage,
    extraction: &FileExtraction,
) {
    if lang != SourceLanguage::Rust && lang.is_test_path(&file.rel_path) {
        let mut marked = extraction.clone();
        vein_core::lang::mark_all_test(&mut marked);
        analyzer.ingest_extraction(repo, &file.rel_path, &marked);
    } else {
        analyzer.ingest_extraction(repo, &file.rel_path, extraction);
    }
}

/// Ingest `files` (in order) into `analyzer`, extracting cache misses in parallel and
/// inserting fresh extractions into `cache` when `record_misses` is true.
fn ingest_files_with_cache(
    cache: &mut ExtractionCache,
    fingerprints: &LanguageFingerprints,
    record_misses: bool,
    analyzer: &mut Analyzer,
    repo: &str,
    files: &[(SourceFile, SourceLanguage)],
) {
    let prepared: Vec<(String, Option<Option<FileExtraction>>)> = {
        let (cache_ref, analyzer_ref) = (&*cache, &*analyzer);
        files
            .par_iter()
            .map(|(file, lang)| {
                let hash = file_blake3(&file.source);
                let fresh = (!cache_ref.contains(fingerprints.get(*lang), &hash))
                    .then(|| analyzer_ref.extract_source_for_language(*lang, &file.source));
                (hash, fresh)
            })
            .collect()
    };
    for ((file, lang), (hash, fresh)) in files.iter().zip(prepared) {
        let fingerprint = fingerprints.get(*lang);
        if let Some(cached) = cache.get(fingerprint, &hash) {
            ingest_for_path(analyzer, repo, file, *lang, cached);
            continue;
        }
        // `fresh` is `None` only if the entry was evicted after the parallel probe.
        match fresh.unwrap_or_else(|| analyzer.extract_source_for_language(*lang, &file.source)) {
            Some(extraction) => {
                ingest_for_path(analyzer, repo, file, *lang, &extraction);
                if record_misses {
                    cache.insert(fingerprint.to_owned(), hash, extraction);
                }
            }
            None => analyzer.record_parse_error(),
        }
    }
}

impl ScanCache {
    /// Open a scan cache backed by `ca_store_dir` when provided, or fall back to the
    /// default monolithic extraction cache.
    pub fn open_with_ca_store(
        opts: &CacheOptions,
        key: CacheKey,
        ca_store_dir: Option<&Path>,
    ) -> Result<Self, String> {
        let Some(dir) = ca_store_dir else {
            return Self::open_at(opts, key, default_cache_path(), current_build_id());
        };
        Self::open_ca_at(opts, key, dir.to_path_buf(), current_build_id())
    }

    fn open_ca_at(
        opts: &CacheOptions,
        key: CacheKey,
        ca_store_dir: PathBuf,
        build_id: Option<String>,
    ) -> Result<Self, String> {
        let store = CaDiskStore::open(ca_store_dir)?;
        if opts.clear_first {
            store.clear_extractions()?;
        }
        let backend = match (opts.mode, build_id) {
            (CacheMode::Enabled, Some(build_id)) => {
                ScanCacheBackend::CaStore(CaScanBackend::new(store, build_id))
            }
            _ => ScanCacheBackend::Monolithic {
                cache: ExtractionCache::empty(""),
                path: None,
            },
        };
        Ok(Self {
            backend,
            fingerprints: LanguageFingerprints::new(key),
        })
    }

    fn open_at(
        opts: &CacheOptions,
        key: CacheKey,
        path: Option<PathBuf>,
        build_id: Option<String>,
    ) -> Result<Self, String> {
        if opts.clear_first {
            let path = path.as_deref().ok_or(
                "--clear-cache: no cache location (set XDG_CACHE_HOME or HOME to an absolute path)",
            )?;
            ExtractionCache::clear(path)?;
            if let Some(parent) = path.parent() {
                DepCache::clear_dir(&parent.join(DEP_CACHE_DIR_NAME))?;
            }
        }
        let persistent = match (opts.mode, path, build_id) {
            (CacheMode::Enabled, Some(path), Some(build_id)) => Some((path, build_id)),
            _ => None,
        };
        let (cache, path) = match persistent {
            Some((path, build_id)) => (ExtractionCache::load(&path, &build_id), Some(path)),
            None => (ExtractionCache::empty(""), None),
        };
        Ok(Self {
            backend: ScanCacheBackend::Monolithic { cache, path },
            fingerprints: LanguageFingerprints::new(key),
        })
    }

    /// Ingest `files` (in order) into `analyzer` with their languages' frontends,
    /// extracting cache misses in parallel and recording them when persistence is enabled.
    pub fn ingest_files(
        &mut self,
        analyzer: &mut Analyzer,
        repo: &str,
        files: &[(SourceFile, SourceLanguage)],
    ) {
        match &mut self.backend {
            ScanCacheBackend::Monolithic { cache, path } => {
                ingest_files_with_cache(
                    cache,
                    &self.fingerprints,
                    path.is_some(),
                    analyzer,
                    repo,
                    files,
                );
            }
            ScanCacheBackend::CaStore(ca) => {
                ca.ingest_files(&self.fingerprints, analyzer, repo, files);
            }
        }
    }

    /// Persist the cache if enabled and changed. Returns statistics and any save failure,
    /// which callers report as a warning rather than failing the scan.
    #[cfg(test)]
    pub fn finish(self) -> (CacheStats, Option<String>) {
        match self.backend {
            ScanCacheBackend::Monolithic { cache, path } => {
                let save_error = path
                    .as_deref()
                    .filter(|_| cache.is_dirty())
                    .and_then(|path| cache.save_atomic(path).err());
                (cache.stats(), save_error)
            }
            ScanCacheBackend::CaStore(ca) => {
                let stats = ca.stats();
                (stats, ca.security_error.or(ca.save_error))
            }
        }
    }

    /// Persist the cache if enabled and changed, failing closed (`Err`) if a symlink
    /// security violation was encountered in the CA store.
    pub fn finish_checked(self) -> Result<(CacheStats, Option<String>), String> {
        match self.backend {
            ScanCacheBackend::Monolithic { cache, path } => {
                let save_error = path
                    .as_deref()
                    .filter(|_| cache.is_dirty())
                    .and_then(|path| cache.save_atomic(path).err());
                Ok((cache.stats(), save_error))
            }
            ScanCacheBackend::CaStore(ca) => {
                if let Some(err) = ca.security_error {
                    return Err(err);
                }
                let stats = ca.stats();
                Ok((stats, ca.save_error))
            }
        }
    }
}

/// Length-framed BLAKE3 field update (matching `unit2nix/src/fingerprint.rs`) so
/// separator collisions are impossible regardless of field contents.
fn hash_framed_field(hasher: &mut blake3::Hasher, tag: &[u8], value: &[u8]) {
    for field in [tag, value] {
        hasher.update(&(field.len() as u64).to_le_bytes());
        hasher.update(field);
    }
}

/// Deterministic filename stem (64-char BLAKE3 hex) for one `(package_cache_key, cfg_key)`
/// pair in [`DepCache`].
pub fn dep_cache_file_stem(pkg_cache_key: &str, cfg_key: CacheKey) -> String {
    let mut hasher = blake3::Hasher::new();
    hash_framed_field(
        &mut hasher,
        b"vein-dep-cache-v1",
        &CACHE_SCHEMA_VERSION.to_le_bytes(),
    );
    hash_framed_field(&mut hasher, b"pkg", pkg_cache_key.as_bytes());
    hash_framed_field(&mut hasher, b"cfg", cfg_key.fingerprint().as_bytes());
    hasher.finalize().to_hex().to_string()
}

/// Per-package immutable dependency cache storing one compact binary file per
/// `(package_cache_key, config_fingerprint)` under `<cache_dir>/vein/deps/<blake3_hex>.bin`.
///
/// Uses the same binary codec (`encode_cache` / `decode_cache`), `build_id` validation,
/// and `reject_symlinks` security checks as [`ExtractionCache`], while isolating every
/// dependency package so cache hits read only that package's file and never rewrite the
/// monolithic first-party cache or contend with [`MAX_CACHE_ENTRIES`].
#[derive(Debug, Clone)]
pub struct DepCache {
    /// `<cache_dir>/vein/deps`, or `None` when persistence is disabled.
    dir: Option<PathBuf>,
    build_id: String,
}

impl DepCache {
    /// Honor `--clear-cache`, then open the per-package dependency cache unless disabled.
    pub fn open(opts: &CacheOptions) -> Result<Self, String> {
        Self::open_at(opts, default_dep_cache_dir(), current_build_id())
    }

    /// Open a dependency cache at an explicit directory and `build_id`.
    pub fn open_at(
        opts: &CacheOptions,
        dir: Option<PathBuf>,
        build_id: Option<String>,
    ) -> Result<Self, String> {
        if opts.clear_first {
            let dir = dir.as_deref().ok_or(
                "--clear-cache: no cache location (set XDG_CACHE_HOME or HOME to an absolute path)",
            )?;
            Self::clear_dir(dir)?;
        }
        let (dir, build_id) = match (opts.mode, dir, build_id) {
            (CacheMode::Enabled, Some(dir), Some(build_id)) => (Some(dir), build_id),
            _ => (None, String::new()),
        };
        Ok(Self { dir, build_id })
    }

    /// Remove cached package files from `dir` (absent is fine). Refuses a symlinked
    /// directory, symlinked ancestor, or symlinked entry inside `dir`.
    pub fn clear_dir(dir: &Path) -> Result<(), String> {
        reject_symlinks(dir)?;
        let meta = match fs::symlink_metadata(dir) {
            Ok(meta) => meta,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
            Err(e) => {
                return Err(format!(
                    "failed to inspect dep cache {}: {e}",
                    dir.display()
                ));
            }
        };
        if !meta.file_type().is_dir() {
            return Err(format!(
                "refusing to clear non-directory dep cache path {}",
                dir.display()
            ));
        }
        let entries = fs::read_dir(dir)
            .map_err(|e| format!("failed to read dep cache {}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry
                .map_err(|e| format!("failed to read dep cache entry in {}: {e}", dir.display()))?;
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
            if file_type.is_file() {
                fs::remove_file(&path)
                    .map_err(|e| format!("failed to remove dep cache {}: {e}", path.display()))?;
            }
        }
        Ok(())
    }

    /// Resolved path `<dir>/<blake3_hex>.bin` for one `(pkg_cache_key, cfg_key)` pair,
    /// or `None` when caching is disabled.
    pub fn package_path(&self, pkg_cache_key: &str, cfg_key: CacheKey) -> Option<PathBuf> {
        self.dir.as_ref().map(|dir| {
            dir.join(format!(
                "{}.bin",
                dep_cache_file_stem(pkg_cache_key, cfg_key)
            ))
        })
    }

    /// Load a single package's cache file if persistence is enabled and the file is
    /// present, non-symlinked, valid, and matches the current schema and `build_id`.
    #[cfg(test)]
    pub fn load_package(&self, pkg_cache_key: &str, cfg_key: CacheKey) -> Option<ExtractionCache> {
        let path = self.package_path(pkg_cache_key, cfg_key)?;
        let CacheRead::Bytes(bytes) = read_cache_file(&path) else {
            return None;
        };
        let entries = decode_cache(&bytes, &self.build_id)?;
        let stored = entries.len();
        let mut cache = ExtractionCache::empty(&self.build_id);
        for (fingerprint, hash, extraction) in entries {
            cache.insert(fingerprint, hash, extraction);
        }
        cache.dirty = cache.len != stored;
        Some(cache)
    }

    /// Atomically persist one package's cache file, enforcing symlink rejection.
    pub fn save_package(
        &self,
        pkg_cache_key: &str,
        cfg_key: CacheKey,
        cache: &ExtractionCache,
    ) -> Result<(), String> {
        let Some(path) = self.package_path(pkg_cache_key, cfg_key) else {
            return Ok(());
        };
        cache.save_atomic(&path)
    }

    /// Load cached extractions for one dependency package (or extract misses in parallel),
    /// ingest every file into `analyzer` in deterministic order, and atomically persist
    /// the package file only if it was missing, corrupt, or had cache misses.
    pub fn load_or_extract_package(
        &self,
        pkg_cache_key: &str,
        cfg_key: CacheKey,
        files: &[(SourceFile, SourceLanguage)],
        analyzer: &mut Analyzer,
        repo_name: &str,
    ) -> Result<CacheStats, String> {
        let fingerprints = LanguageFingerprints::new(cfg_key);
        let path = self.package_path(pkg_cache_key, cfg_key);
        let mut pkg_cache = if let Some(path) = &path {
            reject_symlinks(path)?;
            ExtractionCache::load(path, &self.build_id)
        } else {
            ExtractionCache::empty(&self.build_id)
        };
        ingest_files_with_cache(
            &mut pkg_cache,
            &fingerprints,
            path.is_some(),
            analyzer,
            repo_name,
            files,
        );
        if path.is_some() && pkg_cache.is_dirty() {
            self.save_package(pkg_cache_key, cfg_key, &pkg_cache)?;
        }
        Ok(pkg_cache.stats())
    }
}

/// Cache file name under `<cache dir>/vein/` for content-addressed Lean 4 drift probe verdicts.
const DRIFT_CACHE_FILE_NAME: &str = "drift-probes-v1.json";

/// Maximum entries persisted in [`DriftProbeCache`].
const MAX_DRIFT_CACHE_ENTRIES: usize = 20_000;

/// Maximum on-disk byte size accepted when loading [`DriftProbeCache`].
const MAX_DRIFT_CACHE_BYTES: u64 = 16 * 1024 * 1024;

/// Cached outcome of running Lean 4 probes for a single content-addressed [`DriftCandidate`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CachedDriftVerdict {
    pub equiv_ok: bool,
    pub left_implies_right: bool,
    pub right_implies_left: bool,
    pub counterexample: Option<String>,
}

impl CachedDriftVerdict {
    fn to_json_value(&self) -> serde_json::Value {
        let mut obj = serde_json::Map::new();
        obj.insert(
            "equiv_ok".to_owned(),
            serde_json::Value::Bool(self.equiv_ok),
        );
        obj.insert(
            "left_implies_right".to_owned(),
            serde_json::Value::Bool(self.left_implies_right),
        );
        obj.insert(
            "right_implies_left".to_owned(),
            serde_json::Value::Bool(self.right_implies_left),
        );
        if let Some(cex) = &self.counterexample {
            obj.insert(
                "counterexample".to_owned(),
                serde_json::Value::String(cex.clone()),
            );
        }
        serde_json::Value::Object(obj)
    }

    fn from_json_value(val: &serde_json::Value) -> Option<Self> {
        let obj = val.as_object()?;
        let equiv_ok = obj.get("equiv_ok")?.as_bool()?;
        let left_implies_right = obj.get("left_implies_right")?.as_bool()?;
        let right_implies_left = obj.get("right_implies_left")?.as_bool()?;
        let counterexample = match obj.get("counterexample") {
            None | Some(serde_json::Value::Null) => None,
            Some(serde_json::Value::String(s)) => Some(s.clone()),
            Some(_) => return None,
        };
        Some(Self {
            equiv_ok,
            left_implies_right,
            right_implies_left,
            counterexample,
        })
    }
}

/// Default path for the persistent Lean 4 drift probe cache (`$XDG_CACHE_HOME/vein/drift-probes-v1.json`).
pub fn default_drift_cache_path() -> Option<PathBuf> {
    cache_root_from(std::env::var_os("XDG_CACHE_HOME"), std::env::var_os("HOME"))
        .map(|root| root.join(DRIFT_CACHE_FILE_NAME))
}

/// Content-addressed persistent cache of Lean 4 semantic-drift probe outcomes keyed by the
/// BLAKE3 fingerprint of the synthesized Lean probe sources.
#[derive(Debug)]
pub struct DriftProbeCache {
    path: Option<PathBuf>,
    entries: BTreeMap<String, CachedDriftVerdict>,
    dirty: bool,
}

impl DriftProbeCache {
    /// Open the persistent drift probe cache, honoring `--no-cache` and `--clear-cache`.
    pub fn open(opts: &CacheOptions) -> Result<Self, String> {
        Self::open_at(opts, default_drift_cache_path())
    }

    /// Open a drift probe cache at an explicit path (used by tests).
    pub fn open_at(opts: &CacheOptions, path: Option<PathBuf>) -> Result<Self, String> {
        if opts.clear_first
            && let Some(p) = path.as_deref()
        {
            reject_symlinks(p)?;
            match fs::remove_file(p) {
                Ok(()) => {}
                Err(e) if e.kind() == ErrorKind::NotFound => {}
                Err(e) => {
                    return Err(format!(
                        "failed to remove drift probe cache {}: {e}",
                        p.display()
                    ));
                }
            }
        }
        if opts.mode == CacheMode::Disabled {
            return Ok(Self {
                path: None,
                entries: BTreeMap::new(),
                dirty: false,
            });
        }
        let entries = path
            .as_deref()
            .and_then(Self::load_entries)
            .unwrap_or_default();
        Ok(Self {
            path,
            entries,
            dirty: false,
        })
    }

    fn load_entries(path: &Path) -> Option<BTreeMap<String, CachedDriftVerdict>> {
        if reject_symlinks(path).is_err() {
            return None;
        }
        let meta = fs::symlink_metadata(path).ok()?;
        if !meta.file_type().is_file() || meta.len() > MAX_DRIFT_CACHE_BYTES {
            return None;
        }
        let bytes = fs::read(path).ok()?;
        let root: serde_json::Value = serde_json::from_slice(&bytes).ok()?;
        let obj = root.as_object()?;
        if obj.len() > MAX_DRIFT_CACHE_ENTRIES {
            return None;
        }
        let mut parsed = BTreeMap::new();
        for (k, v) in obj {
            parsed.insert(k.clone(), CachedDriftVerdict::from_json_value(v)?);
        }
        Some(parsed)
    }

    pub fn get(&self, fingerprint: &str) -> Option<&CachedDriftVerdict> {
        self.entries.get(fingerprint)
    }

    /// Number of cached drift probe verdicts loaded in memory.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Parse a [`DriftProbeCache`] strictly from verified JSON bytes (used by `vein daemon`
    /// single-fd file loading and `--ca-store` verified blob loading).
    pub fn from_json_bytes(bytes: &[u8], source_label: &str) -> Result<Self, String> {
        if bytes.len() as u64 > MAX_DRIFT_CACHE_BYTES {
            return Err(format!(
                "drift probe cache {source_label} exceeds {MAX_DRIFT_CACHE_BYTES}-byte limit"
            ));
        }
        let root: serde_json::Value = serde_json::from_slice(bytes)
            .map_err(|e| format!("invalid drift probe cache JSON {source_label}: {e}"))?;
        let obj = root.as_object().ok_or_else(|| {
            format!("invalid drift probe cache {source_label}: expected JSON object")
        })?;
        if obj.len() > MAX_DRIFT_CACHE_ENTRIES {
            return Err(format!(
                "drift probe cache {source_label} exceeds {MAX_DRIFT_CACHE_ENTRIES}-entry limit"
            ));
        }
        let mut entries = BTreeMap::new();
        for (k, v) in obj {
            let verdict = CachedDriftVerdict::from_json_value(v).ok_or_else(|| {
                format!("invalid drift probe verdict for key `{k}` in {source_label}")
            })?;
            entries.insert(k.clone(), verdict);
        }
        Ok(Self {
            path: None,
            entries,
            dirty: false,
        })
    }

    pub fn insert(&mut self, fingerprint: String, verdict: CachedDriftVerdict) {
        if self.entries.len() >= MAX_DRIFT_CACHE_ENTRIES
            && !self.entries.contains_key(&fingerprint)
            && let Some(first_key) = self.entries.keys().next().cloned()
        {
            self.entries.remove(&first_key);
        }
        if self.entries.get(&fingerprint) != Some(&verdict) {
            self.entries.insert(fingerprint, verdict);
            self.dirty = true;
        }
    }

    /// Atomically persist the drift probe cache when enabled and modified.
    pub fn finish(&self) -> Result<(), String> {
        let Some(path) = self.path.as_deref() else {
            return Ok(());
        };
        if !self.dirty {
            return Ok(());
        }
        reject_symlinks(path)?;
        let parent = path
            .parent()
            .ok_or_else(|| format!("drift cache path {} has no parent", path.display()))?;
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create drift cache dir {}: {e}", parent.display()))?;
        let mut obj = serde_json::Map::with_capacity(self.entries.len());
        for (k, v) in &self.entries {
            obj.insert(k.clone(), v.to_json_value());
        }
        let payload = serde_json::to_vec(&serde_json::Value::Object(obj))
            .map_err(|e| format!("failed to serialize drift probe cache: {e}"))?;
        let suffix = NEXT_TEMP_SUFFIX.fetch_add(1, Ordering::Relaxed);
        let tmp = parent.join(format!(
            ".{DRIFT_CACHE_FILE_NAME}.tmp.{}.{suffix}",
            std::process::id()
        ));
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp)
            .map_err(|e| format!("failed to create drift cache temp {}: {e}", tmp.display()))?;
        if let Err(e) = file.write_all(&payload).and_then(|()| file.sync_all()) {
            let _ = fs::remove_file(&tmp);
            return Err(format!("failed to write drift cache temp: {e}"));
        }
        drop(file);
        if let Err(e) = fs::rename(&tmp, path) {
            let _ = fs::remove_file(&tmp);
            return Err(format!(
                "failed to replace drift cache {}: {e}",
                path.display()
            ));
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Content-Addressed Fleet Leaf-Index Per-File Cache
// ---------------------------------------------------------------------------

const FLEET_INDEX_CACHE_SCHEMA_VERSION: u32 = 1;
const FLEET_INDEX_CACHE_FILE_NAME: &str = "fleet-index-cache-v1.json";
const MAX_FLEET_INDEX_CACHE_ENTRIES: usize = MAX_CACHE_ENTRIES;

/// Default path for the persistent fleet-index per-file cache
/// (`$XDG_CACHE_HOME/vein/fleet-index-cache-v1.json`).
pub fn default_fleet_index_cache_path() -> Option<PathBuf> {
    cache_root_from(std::env::var_os("XDG_CACHE_HOME"), std::env::var_os("HOME"))
        .map(|root| root.join(FLEET_INDEX_CACHE_FILE_NAME))
}

/// Content-addressed key for one pre-indexed Rust library file inside [`FleetIndexCache`].
pub fn fleet_file_cache_key(
    file_hash: &str,
    min_fn_tokens: usize,
    min_method_tokens: usize,
    shingle_width: usize,
) -> String {
    format!("fn{min_fn_tokens}:m{min_method_tokens}:w{shingle_width}:{file_hash}")
}

fn decode_fleet_index_cache(
    bytes: &[u8],
    expected_build_id: &str,
) -> Option<BTreeMap<String, vein_core::PreindexedRustFile>> {
    let root: serde_json::Value = serde_json::from_slice(bytes).ok()?;
    let obj = root.as_object()?;
    let schema_version = obj.get("schema_version")?.as_u64()?;
    if schema_version != u64::from(FLEET_INDEX_CACHE_SCHEMA_VERSION) {
        return None;
    }
    let build_id = obj.get("build_id")?.as_str()?;
    if build_id != expected_build_id {
        return None;
    }
    let entries_val = obj.get("entries")?;
    let entries_obj = entries_val.as_object()?;
    if entries_obj.len() > MAX_FLEET_INDEX_CACHE_ENTRIES {
        return None;
    }
    serde_json::from_value::<BTreeMap<String, vein_core::PreindexedRustFile>>(entries_val.clone())
        .ok()
}

fn encode_fleet_index_cache(
    build_id: &str,
    entries: &BTreeMap<String, vein_core::PreindexedRustFile>,
) -> Result<Vec<u8>, String> {
    let entries_val = serde_json::to_value(entries)
        .map_err(|e| format!("failed to serialize fleet index cache entries: {e}"))?;
    let root = serde_json::json!({
        "schema_version": FLEET_INDEX_CACHE_SCHEMA_VERSION,
        "build_id": build_id,
        "entries": entries_val,
    });
    serde_json::to_vec(&root).map_err(|e| format!("failed to serialize fleet index cache: {e}"))
}

/// Persistent content-addressed cache of [`vein_core::PreindexedRustFile`] summaries
/// keyed by `(blake3(source), min_fn_tokens, min_method_tokens, shingle_width)` and
/// invalidated automatically when the running `vein` binary changes (`build_id`).
#[derive(Debug)]
pub struct FleetIndexCache {
    build_id: String,
    path: Option<PathBuf>,
    entries: BTreeMap<String, vein_core::PreindexedRustFile>,
    dirty: bool,
    hits: AtomicUsize,
    misses: AtomicUsize,
}

impl FleetIndexCache {
    /// Open the persistent fleet-index cache, honoring `--no-cache` and `--clear-cache`.
    pub fn open(opts: &CacheOptions) -> Result<Self, String> {
        Self::open_at(opts, default_fleet_index_cache_path(), current_build_id())
    }

    /// Open a fleet-index cache at an explicit path and build id (used by tests).
    pub fn open_at(
        opts: &CacheOptions,
        path: Option<PathBuf>,
        build_id: Option<String>,
    ) -> Result<Self, String> {
        if opts.clear_first
            && let Some(p) = path.as_deref()
        {
            reject_symlinks(p)?;
            match fs::remove_file(p) {
                Ok(()) => {}
                Err(e) if e.kind() == ErrorKind::NotFound => {}
                Err(e) => {
                    return Err(format!(
                        "failed to remove fleet index cache {}: {e}",
                        p.display()
                    ));
                }
            }
        }
        let persistent = match (opts.mode, path, build_id) {
            (CacheMode::Enabled, Some(p), Some(id)) => Some((p, id)),
            _ => None,
        };
        let Some((path, build_id)) = persistent else {
            return Ok(Self {
                build_id: String::new(),
                path: None,
                entries: BTreeMap::new(),
                dirty: false,
                hits: AtomicUsize::new(0),
                misses: AtomicUsize::new(0),
            });
        };
        let (entries, dirty) = match read_cache_file(&path) {
            CacheRead::Absent | CacheRead::Refused => (BTreeMap::new(), false),
            CacheRead::Invalid => (BTreeMap::new(), true),
            CacheRead::Bytes(bytes) => match decode_fleet_index_cache(&bytes, &build_id) {
                Some(entries) => (entries, false),
                None => (BTreeMap::new(), true),
            },
        };
        Ok(Self {
            build_id,
            path: Some(path),
            entries,
            dirty,
            hits: AtomicUsize::new(0),
            misses: AtomicUsize::new(0),
        })
    }

    /// Pre-index `rust_sources` (slice of raw Rust file contents) in parallel via `rayon`,
    /// reusing cached entries for hits and recording fresh misses when persistence is enabled.
    ///
    /// Returns a deterministic `BTreeMap<file_blake3, PreindexedRustFile>` ready for
    /// [`vein_core::FleetLeafIndex::build_with_preindexed_rust`].
    pub fn preindex_rust_sources_parallel(
        &mut self,
        rust_sources: &[&str],
        min_fn_tokens: usize,
        min_method_tokens: usize,
        shingle_width: usize,
    ) -> BTreeMap<String, vein_core::PreindexedRustFile> {
        // Compute content hashes in parallel and deduplicate identical sources.
        let hashed: Vec<(String, &str)> = rust_sources
            .par_iter()
            .map(|&src| (file_blake3(src), src))
            .collect();
        let mut unique: BTreeMap<String, &str> = BTreeMap::new();
        for (hash, src) in hashed {
            unique.entry(hash).or_insert(src);
        }

        let mut resolved: BTreeMap<String, vein_core::PreindexedRustFile> = BTreeMap::new();
        let mut misses: Vec<(String, String, &str)> = Vec::new();
        for (hash, src) in unique {
            let key = fleet_file_cache_key(&hash, min_fn_tokens, min_method_tokens, shingle_width);
            if let Some(cached) = self.entries.get(&key) {
                self.hits.fetch_add(1, Ordering::Relaxed);
                resolved.insert(hash, cached.clone());
            } else {
                self.misses.fetch_add(1, Ordering::Relaxed);
                misses.push((hash, key, src));
            }
        }

        if !misses.is_empty() {
            let computed: Vec<(String, String, Option<vein_core::PreindexedRustFile>)> = misses
                .par_iter()
                .map(|(hash, key, src)| {
                    let pre = vein_core::preindex_rust_file(
                        src,
                        min_fn_tokens,
                        min_method_tokens,
                        shingle_width,
                    );
                    (hash.clone(), key.clone(), pre)
                })
                .collect();

            let persist = self.path.is_some();
            for (hash, key, pre_opt) in computed {
                if let Some(pre) = pre_opt {
                    if persist {
                        if self.entries.len() >= MAX_FLEET_INDEX_CACHE_ENTRIES
                            && !self.entries.contains_key(&key)
                            && let Some(victim) = self.entries.keys().next().cloned()
                        {
                            self.entries.remove(&victim);
                        }
                        self.entries.insert(key, pre.clone());
                        self.dirty = true;
                    }
                    resolved.insert(hash, pre);
                }
            }
        }

        resolved
    }

    pub fn stats(&self) -> CacheStats {
        CacheStats {
            entries: self.entries.len(),
            hits: self.hits.load(Ordering::Relaxed),
            misses: self.misses.load(Ordering::Relaxed),
        }
    }

    /// Atomically persist the fleet-index cache when enabled and modified.
    /// Refuses symlinked cache paths or ancestor directories.
    pub fn finish(&self) -> Result<(), String> {
        let Some(path) = self.path.as_deref() else {
            return Ok(());
        };
        if !self.dirty {
            return Ok(());
        }
        reject_symlinks(path)?;
        let parent = path
            .parent()
            .ok_or_else(|| format!("fleet index cache path {} has no parent", path.display()))?;
        fs::create_dir_all(parent).map_err(|e| {
            format!(
                "failed to create fleet index cache dir {}: {e}",
                parent.display()
            )
        })?;
        reject_symlinks(path)?;
        let payload = encode_fleet_index_cache(&self.build_id, &self.entries)?;
        if payload.len() as u64 > MAX_CACHE_FILE_BYTES {
            return Err(format!(
                "fleet index cache would be {} bytes, over the {MAX_CACHE_FILE_BYTES}-byte limit",
                payload.len()
            ));
        }
        let suffix = NEXT_TEMP_SUFFIX.fetch_add(1, Ordering::Relaxed);
        let tmp = parent.join(format!(
            ".{FLEET_INDEX_CACHE_FILE_NAME}.tmp.{}.{suffix}",
            std::process::id()
        ));
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp)
            .map_err(|e| {
                format!(
                    "failed to create fleet index cache temp {}: {e}",
                    tmp.display()
                )
            })?;
        if let Err(e) = file.write_all(&payload).and_then(|()| file.sync_all()) {
            let _ = fs::remove_file(&tmp);
            return Err(format!("failed to write fleet index cache temp: {e}"));
        }
        drop(file);
        if let Err(e) = fs::rename(&tmp, path) {
            let _ = fs::remove_file(&tmp);
            return Err(format!(
                "failed to replace fleet index cache {}: {e}",
                path.display()
            ));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};
    use vein_core::index::{AnalysisConfig, BlockDetectionPolicy};

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Self {
            let nonce = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let path = std::env::temp_dir()
                .join(format!("vein-cache-{label}-{}-{nonce}", std::process::id()));
            fs::create_dir_all(&path).unwrap();
            Self(path)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    const SRC_A: &str = "pub fn digest(input: &[u8]) -> usize {\n    let mut acc = 0usize;\n    for b in input { acc = acc.wrapping_add(*b as usize); }\n    if acc > 10 { return acc - 1; }\n    acc\n}\n";
    const SRC_B: &str = "pub fn digest(input: &[u8]) -> usize {\n    let mut acc = 1usize;\n    for b in input { acc = acc.wrapping_mul(*b as usize); }\n    acc\n}\n";
    /// Units of every kind (including tests and blocks), literals, and type shapes.
    const SRC_RICH: &str = r#"
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Job<'a, T> {
    #[serde(default)]
    pub id: String,
    pub retries: u32,
    pub payload: &'a T,
}

pub enum State { Idle, Busy(u32), Done { code: i32 } }

pub trait Runner { fn run(&self, job: &str) -> Result<u32, String>; }

impl State {
    pub fn describe(&self, verbose: bool) -> String {
        let mut out = String::new();
        match self {
            State::Idle => out.push_str("idle \u{1F600} \"quoted\""),
            State::Busy(n) => { for i in 0..*n { out.push_str(&format!("{i}:{}", 3.5f64)); } }
            State::Done { code } => { if *code != 0 && verbose { out.push('x'); } }
        }
        if verbose { out.push_str(&"suffix".repeat(2)); }
        out
    }

    pub(crate) fn tag_code(&self) -> u32 {
        match self {
            State::Idle => 0,
            State::Busy(n) => *n,
            State::Done { code } => (*code).unsigned_abs(),
        }
    }

    fn secret_len(&self) -> usize {
        self.describe(false).len()
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn checks_describe_output() {
        let s = super::State::Busy(3).describe(true);
        assert!(s.contains("0:3.5"), "{s}");
        assert_eq!(s.len(), 20);
    }
}
"#;

    fn analyzer(min_fn_tokens: usize) -> Analyzer {
        Analyzer::new(AnalysisConfig {
            min_fn_tokens,
            min_shared_shingles: 1,
            ..Default::default()
        })
    }

    fn extraction(min_fn_tokens: usize, src: &str) -> FileExtraction {
        analyzer(min_fn_tokens).extract_source(src).unwrap()
    }

    fn rich_extraction(src: &str) -> FileExtraction {
        Analyzer::new(AnalysisConfig {
            min_fn_tokens: 1,
            min_file_tokens: 1,
            block_detection: BlockDetectionPolicy::Enabled {
                min_block_tokens: 1,
            },
            ..Default::default()
        })
        .extract_source(src)
        .unwrap()
    }

    fn json(extraction: &FileExtraction) -> String {
        serde_json::to_string(extraction).unwrap()
    }

    fn enabled() -> CacheOptions {
        CacheOptions {
            mode: CacheMode::Enabled,
            print_stats: false,
            clear_first: false,
        }
    }

    fn sources(entries: &[(&str, &str)]) -> Vec<(SourceFile, SourceLanguage)> {
        entries
            .iter()
            .map(|(rel_path, source)| {
                let file = SourceFile {
                    rel_path: (*rel_path).to_owned(),
                    source: (*source).to_owned(),
                };
                (file, SourceLanguage::from_path(rel_path).unwrap())
            })
            .collect()
    }

    fn uncached_report(min_fn_tokens: usize, files: &[(SourceFile, SourceLanguage)]) -> String {
        let mut reference = analyzer(min_fn_tokens);
        for (f, lang) in files {
            reference.ingest_source_for_language(*lang, "repo", &f.rel_path, &f.source);
        }
        serde_json::to_string(&reference.finish()).unwrap()
    }

    /// Replace the trailing checksum so tampered bodies pass the integrity check and
    /// exercise the structural validation behind it.
    fn reseal(mut bytes: Vec<u8>) -> Vec<u8> {
        let body_len = bytes.len() - CHECKSUM_BYTES;
        bytes.truncate(body_len);
        let checksum = blake3::hash(&bytes);
        bytes.extend_from_slice(checksum.as_bytes());
        bytes
    }

    /// Header for a forged file with build id `b`, `entries` entries, and the given
    /// string table, ready for an entry length table and bodies.
    fn forged_header(entries: u32, strings: &[&[u8]]) -> Vec<u8> {
        let mut out = CACHE_MAGIC.to_vec();
        out.extend_from_slice(&CACHE_SCHEMA_VERSION.to_le_bytes());
        out.extend_from_slice(&1u32.to_le_bytes());
        out.push(b'b');
        out.extend_from_slice(&entries.to_le_bytes());
        put_len(&mut out, strings.len());
        for s in strings {
            put_len(&mut out, s.len());
            out.extend_from_slice(s);
        }
        out
    }

    fn sealed(mut body: Vec<u8>) -> Vec<u8> {
        let checksum = blake3::hash(&body);
        body.extend_from_slice(checksum.as_bytes());
        body
    }

    #[test]
    fn hits_on_identical_content_and_misses_on_changed_content_or_config() {
        let mut cache = ExtractionCache::empty("build");
        let key = CacheKey::new(10, 150).fingerprint();
        cache.insert(key.clone(), file_blake3(SRC_A), extraction(10, SRC_A));

        let hit = cache.get(&key, &file_blake3(SRC_A)).unwrap();
        assert_eq!(hit.units[0].symbol_name, "digest");
        assert!(cache.get(&key, &file_blake3(SRC_B)).is_none());
        let other_threshold = CacheKey::new(20, 150).fingerprint();
        assert_ne!(other_threshold, key);
        assert!(cache.get(&other_threshold, &file_blake3(SRC_A)).is_none());
        assert_eq!(
            cache.stats(),
            CacheStats {
                entries: 1,
                hits: 1,
                misses: 2
            }
        );
    }

    #[test]
    fn persists_atomically_and_round_trips() {
        let dir = TempDir::new("roundtrip");
        let path = dir.0.join("vein").join(CACHE_FILE_NAME);
        let key = CacheKey::new(10, 150).fingerprint();
        let original = extraction(10, SRC_A);
        let mut cache = ExtractionCache::empty("build-1");
        cache.insert(key.clone(), file_blake3(SRC_A), original.clone());
        cache.save_atomic(&path).unwrap();

        let leftovers: Vec<_> = fs::read_dir(path.parent().unwrap())
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        assert_eq!(leftovers, [CACHE_FILE_NAME]);
        assert!(fs::read(&path).unwrap().starts_with(b"VEINCAC2"));

        let loaded = ExtractionCache::load(&path, "build-1");
        assert!(!loaded.is_dirty());
        let restored = loaded.get(&key, &file_blake3(SRC_A)).unwrap();
        assert_eq!(json(restored), json(&original));
        // A different binary must not reuse entries.
        assert_eq!(ExtractionCache::load(&path, "build-2").stats().entries, 0);

        ExtractionCache::clear(&path).unwrap();
        assert!(!path.exists());
        ExtractionCache::clear(&path).unwrap();
    }

    #[test]
    fn binary_round_trip_is_exact_for_every_field_and_deterministic() {
        let dir = TempDir::new("exact");
        let path = dir.0.join(CACHE_FILE_NAME);
        let rich = rich_extraction(SRC_RICH);
        let kinds: Vec<UnitKind> = rich.units.iter().map(|u| u.kind).collect();
        for kind in [
            UnitKind::Function,
            UnitKind::Method,
            UnitKind::File,
            UnitKind::Block,
        ] {
            assert!(kinds.contains(&kind), "fixture lacks {kind:?}: {kinds:?}");
        }
        assert!(rich.units.iter().any(|u| u.is_test));
        assert!(
            rich.units
                .iter()
                .any(|u| u.visibility == Visibility::Public)
        );
        assert!(
            rich.units
                .iter()
                .any(|u| u.visibility == Visibility::Restricted)
        );
        assert!(
            rich.units
                .iter()
                .any(|u| u.visibility == Visibility::Private)
        );
        assert!(
            rich.units
                .iter()
                .any(|u| u.strict_tokens != u.normalized_tokens)
        );
        assert!(rich.type_shapes.iter().any(|s| !s.serde_attrs.is_empty()));
        assert_eq!(rich.type_decls.len(), 3);

        // Hashes that are not 64-digit lowercase hex are kept verbatim, and a
        // `literal_blake3` differing from `blake3_hex` is preserved.
        let mut odd = rich.clone();
        odd.units[0].blake3_hex = "ABCDEF".to_owned();
        odd.units[0].literal_blake3 = String::new();
        odd.units[1].strict_blake3 = "Z".repeat(64);
        odd.type_shapes[0].shape_blake3 = "0".repeat(63);

        let mut cache = ExtractionCache::empty("b");
        cache.insert("fp-a".to_owned(), file_blake3(SRC_RICH), rich.clone());
        cache.insert("fp-a".to_owned(), "not-a-hash".to_owned(), odd.clone());
        cache.insert("fp-b".to_owned(), file_blake3(SRC_A), extraction(10, SRC_A));
        cache.insert(
            "fp-b".to_owned(),
            "empty".to_owned(),
            FileExtraction {
                units: Vec::new(),
                type_decls: Vec::new(),
                type_shapes: Vec::new(),
            },
        );
        cache.save_atomic(&path).unwrap();
        let first = fs::read(&path).unwrap();

        let loaded = ExtractionCache::load(&path, "b");
        assert_eq!(loaded.stats().entries, 4);
        assert!(!loaded.is_dirty());
        for (fp, files) in &cache.entries {
            for (hash, original) in files {
                let restored = loaded.get(fp, hash).unwrap();
                assert_eq!(json(restored), json(original), "{fp}/{hash}");
            }
        }
        loaded.save_atomic(&path).unwrap();
        assert_eq!(
            fs::read(&path).unwrap(),
            first,
            "re-encoding is byte-identical"
        );
    }

    #[test]
    fn binary_cache_is_much_smaller_than_json_lines() {
        let fixtures = [
            include_str!("cache.rs"),
            include_str!("mcp.rs"),
            include_str!("main.rs"),
            include_str!("runner.rs"),
            include_str!("render.rs"),
            include_str!("walk.rs"),
            include_str!("cli.rs"),
        ];
        let key = CacheKey::new(10, 150).fingerprint();
        let mut cache = ExtractionCache::empty("b");
        let mut json_lines = 0;
        for src in fixtures {
            let extracted = extraction(10, src);
            let hash = file_blake3(src);
            json_lines += serde_json::to_string(&(&key, &hash, &extracted))
                .unwrap()
                .len()
                + 1;
            cache.insert(key.clone(), hash, extracted);
        }
        let binary = encode_cache("b", &cache.entries).unwrap().len();
        assert!(
            binary * 5 < json_lines,
            "binary {binary} bytes vs JSON Lines {json_lines} bytes"
        );
    }

    #[test]
    fn truncated_flipped_or_mismatched_files_load_empty_without_panicking() {
        let dir = TempDir::new("corrupt");
        let path = dir.0.join(CACHE_FILE_NAME);
        let mut valid = ExtractionCache::empty("b");
        valid.insert(
            "fp".to_owned(),
            file_blake3(SRC_RICH),
            rich_extraction(SRC_RICH),
        );
        valid.insert("fp".to_owned(), "h".to_owned(), extraction(10, SRC_A));
        let bytes = encode_cache("b", &valid.entries).unwrap();
        assert_eq!(decode_cache(&bytes, "b").map(|e| e.len()), Some(2));

        for len in 0..bytes.len() {
            assert!(decode_cache(&bytes[..len], "b").is_none(), "prefix {len}");
        }
        for pos in (0..bytes.len()).step_by(7) {
            let mut flipped = bytes.clone();
            flipped[pos] ^= 0x5a;
            assert!(decode_cache(&flipped, "b").is_none(), "flip at {pos}");
        }
        assert!(decode_cache(&bytes, "other-build").is_none());
        let mut magic = bytes.clone();
        magic[..8].copy_from_slice(b"VEINCAC1");
        assert!(decode_cache(&reseal(magic), "b").is_none());
        let mut schema = bytes.clone();
        schema[8..12].copy_from_slice(&999u32.to_le_bytes());
        assert!(decode_cache(&reseal(schema), "b").is_none());

        // Resealed structural corruption anywhere past the header never panics.
        let header = 8 + 4 + 4 + 1 + 4;
        for pos in header..bytes.len() - CHECKSUM_BYTES {
            for mask in [0x01, 0x80, 0xff] {
                let mut tampered = bytes.clone();
                tampered[pos] ^= mask;
                let _ = decode_cache(&reseal(tampered), "b");
            }
        }

        // An invalid file loads empty, is marked dirty, and a save replaces it.
        for garbage in [b"{not json".to_vec(), bytes[..bytes.len() - 1].to_vec()] {
            fs::write(&path, &garbage).unwrap();
            let cache = ExtractionCache::load(&path, "b");
            assert_eq!(cache.stats().entries, 0);
            assert!(cache.is_dirty());
            cache.save_atomic(&path).unwrap();
            let healed = ExtractionCache::load(&path, "b");
            assert!(!healed.is_dirty());
            assert_eq!(healed.stats().entries, 0);
        }
        fs::write(&path, &bytes).unwrap();
        assert_eq!(ExtractionCache::load(&path, "b").stats().entries, 2);
    }

    #[test]
    fn hostile_files_with_valid_checksums_are_rejected_within_budget() {
        // An entry count above the cap.
        let over = sealed(forged_header(MAX_CACHE_ENTRIES as u32 + 1, &[]));
        assert!(decode_cache(&over, "b").is_none());

        // A string-table count far beyond the remaining bytes.
        let mut huge_table = forged_header(0, &[]);
        huge_table.truncate(huge_table.len() - 1);
        put_varint(&mut huge_table, u64::MAX >> 1);
        assert!(decode_cache(&sealed(huge_table), "b").is_none());

        // A string id outside the table.
        let mut bad_id = forged_header(1, &[b"fp"]);
        let body = [1u8, 0, 9u8, HASH_STRING, 0, 0, 0, 0];
        bad_id.extend_from_slice(&(body.len() as u32).to_le_bytes());
        bad_id.extend_from_slice(&body);
        assert!(decode_cache(&sealed(bad_id), "b").is_none());

        // One 1 MiB table string referenced by a million tokens would decode to 1 TiB;
        // the decode budget stops it after a few dozen MiB.
        let big = vec![b'x'; 1 << 20];
        let mut bomb = forged_header(1, &[b"fp", &big]);
        let mut body = vec![2u8, 0, 1, 0u8, HASH_STRING, 0];
        put_len(&mut body, 1); // one unit
        body.extend_from_slice(&[0, 0, 1, 1, 1]); // kind, symbol, lines
        let tokens = 1_000_000;
        put_len(&mut body, tokens);
        body.extend(std::iter::repeat_n(1u8, tokens));
        bomb.extend_from_slice(&(body.len() as u32).to_le_bytes());
        bomb.extend_from_slice(&body);
        assert!(decode_cache(&sealed(bomb), "b").is_none());

        // A well-formed forged entry decodes, proving the rejections above are targeted.
        let mut ok = forged_header(1, &[b"fp", b"sym"]);
        let mut body = vec![2u8, 0, 1, 0u8, HASH_STRING, 0, 0];
        put_len(&mut body, 1); // one type decl
        body.extend_from_slice(&[1, 1, 7]);
        body.push(0); // no shapes
        ok.extend_from_slice(&(body.len() as u32).to_le_bytes());
        ok.extend_from_slice(&body);
        let decoded = decode_cache(&sealed(ok), "b").unwrap();
        assert_eq!(decoded[0].2.type_decls[0].name, "sym");
        assert_eq!(decoded[0].2.type_decls[0].kind, TypeDeclKind::Enum);
    }

    #[test]
    fn real_cache_decodes_well_inside_the_budget() {
        let mut cache = ExtractionCache::empty("b");
        for src in [include_str!("mcp.rs"), include_str!("runner.rs")] {
            cache.insert("fp".to_owned(), file_blake3(src), extraction(10, src));
        }
        let bytes = encode_cache("b", &cache.entries).unwrap();
        let granted = bytes.len() as u64 * DECODE_EXPANSION_LIMIT / 2;
        let budget = Budget(AtomicU64::new(granted));
        let decoded = decode_cache_within(&bytes, "b", &budget).map(|e| e.len());
        assert_eq!(decoded, Some(2), "real caches need under half the budget");
    }

    #[cfg(unix)]
    #[test]
    fn symlinked_cache_file_is_ignored_and_never_written_through() {
        let dir = TempDir::new("symlink");
        let target = dir.0.join("elsewhere.bin");
        fs::write(&target, "precious").unwrap();
        let path = dir.0.join(CACHE_FILE_NAME);
        std::os::unix::fs::symlink(&target, &path).unwrap();

        let cache = ExtractionCache::load(&path, "b");
        assert_eq!(cache.stats().entries, 0);
        assert!(!cache.is_dirty());
        let err = cache.save_atomic(&path).unwrap_err();
        assert!(err.contains("symlinked"), "{err}");
        assert_eq!(fs::read_to_string(&target).unwrap(), "precious");
    }

    #[cfg(unix)]
    #[test]
    fn symlinked_ancestor_directory_is_refused_for_load_and_save() {
        let dir = TempDir::new("ancestor");
        let real = dir.0.join("real");
        let mut cache = ExtractionCache::empty("b");
        cache.insert("fp".to_owned(), "h".to_owned(), extraction(10, SRC_A));
        cache
            .save_atomic(&real.join("vein").join(CACHE_FILE_NAME))
            .unwrap();
        let before = fs::read(real.join("vein").join(CACHE_FILE_NAME)).unwrap();
        std::os::unix::fs::symlink(&real, dir.0.join("link")).unwrap();

        let through_link = dir.0.join("link").join("vein").join(CACHE_FILE_NAME);
        assert_eq!(ExtractionCache::load(&through_link, "b").stats().entries, 0);
        let err = ExtractionCache::empty("b")
            .save_atomic(&through_link)
            .unwrap_err();
        assert!(err.contains("symlinked"), "{err}");
        // Not even a missing directory is created beneath the link.
        let nested = dir.0.join("link").join("new").join(CACHE_FILE_NAME);
        assert!(ExtractionCache::empty("b").save_atomic(&nested).is_err());
        assert!(!real.join("new").exists());
        assert_eq!(
            fs::read(real.join("vein").join(CACHE_FILE_NAME)).unwrap(),
            before
        );
    }

    #[cfg(unix)]
    #[test]
    fn clear_refuses_symlinked_file_and_symlinked_ancestor_directory() {
        let dir = TempDir::new("clear-symlink");
        // 1. Leaf symlink to a victim file must be refused without deleting the victim.
        let victim = dir.0.join("victim.bin");
        fs::write(&victim, "keep-me").unwrap();
        let leaf_link = dir.0.join(CACHE_FILE_NAME);
        std::os::unix::fs::symlink(&victim, &leaf_link).unwrap();
        let err = ExtractionCache::clear(&leaf_link).unwrap_err();
        assert!(err.contains("symlinked"), "{err}");
        assert_eq!(fs::read_to_string(&victim).unwrap(), "keep-me");
        assert!(leaf_link.symlink_metadata().is_ok());

        // 2. Ancestor directory symlink (`vein -> victim_dir`) must be refused without
        // deleting `victim_dir/extract-cache-v2.bin`.
        let victim_dir = dir.0.join("victim_dir");
        fs::create_dir_all(&victim_dir).unwrap();
        let victim_cache = victim_dir.join(CACHE_FILE_NAME);
        fs::write(&victim_cache, "do-not-delete").unwrap();
        let xdg = dir.0.join("xdg");
        fs::create_dir_all(&xdg).unwrap();
        std::os::unix::fs::symlink(&victim_dir, xdg.join("vein")).unwrap();
        let through_link = xdg.join("vein").join(CACHE_FILE_NAME);
        let err = ExtractionCache::clear(&through_link).unwrap_err();
        assert!(err.contains("symlinked"), "{err}");
        assert_eq!(fs::read_to_string(&victim_cache).unwrap(), "do-not-delete");
    }

    #[test]
    fn should_refuse_symlink_always_refuses_leaf_even_when_root_owned() {
        assert!(should_refuse_symlink(true, true));
        assert!(should_refuse_symlink(true, false));
        assert!(!should_refuse_symlink(false, true));
        assert!(should_refuse_symlink(false, false));
    }

    #[cfg(unix)]
    #[test]
    fn reject_symlinks_catches_relative_ancestors_eloop_and_permission_denied() {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let dir = TempDir::new("reject-symlinks-hardened");
        let real_base = dir.0.join("real_base");
        fs::create_dir_all(real_base.join("sub")).unwrap();
        let link_base = dir.0.join("link_base");
        symlink(&real_base, &link_base).unwrap();

        // 1. Relative path resolved against a symlinked base catches the symlinked ancestor.
        let rel_err = reject_symlinks_relative_to(Path::new("sub/store"), Some(&link_base))
            .expect_err("relative path under symlinked base must fail closed");
        assert!(rel_err.contains("symlinked"), "unexpected error: {rel_err}");

        // 2. Trailing slash on a leaf symlink is still caught as a symlink.
        let trailing = PathBuf::from(format!("{}/", link_base.display()));
        let trailing_err =
            reject_symlinks(&trailing).expect_err("trailing-slash leaf symlink must fail closed");
        assert!(
            trailing_err.contains("symlinked"),
            "unexpected error: {trailing_err}"
        );

        // 3. Symlink loop (ELOOP) fails closed.
        let loop_a = dir.0.join("loop_a");
        let loop_b = dir.0.join("loop_b");
        symlink(&loop_b, &loop_a).unwrap();
        symlink(&loop_a, &loop_b).unwrap();
        let loop_err = reject_symlinks(&loop_a.join("child"))
            .expect_err("symlink loop ancestor must fail closed");
        assert!(
            loop_err.contains("symlinked"),
            "unexpected error: {loop_err}"
        );

        // 4. Non-directory ancestor (`regular_file/child` -> ENOTDIR) fails closed.
        let regular_file = dir.0.join("not_a_dir");
        fs::write(&regular_file, b"hello").unwrap();
        let not_dir_err = reject_symlinks(&regular_file.join("child"))
            .expect_err("ENOTDIR ancestor must fail closed");
        assert!(
            not_dir_err.contains("failed to inspect"),
            "unexpected error: {not_dir_err}"
        );

        // 5. PermissionDenied on unreadable directory fails closed (unless running as root).
        let locked_dir = dir.0.join("locked");
        fs::create_dir_all(&locked_dir).unwrap();
        fs::set_permissions(&locked_dir, fs::Permissions::from_mode(0o000)).unwrap();
        let perm_result = reject_symlinks(&locked_dir.join("child"));
        // Always restore permissions before asserting so TempDir cleanup succeeds.
        fs::set_permissions(&locked_dir, fs::Permissions::from_mode(0o700)).unwrap();
        if fs::symlink_metadata(&locked_dir)
            .map(|m| !is_root_owned(&m))
            .unwrap_or(true)
        {
            let perm_err = perm_result.expect_err("PermissionDenied must fail closed");
            assert!(
                perm_err.contains("failed to inspect"),
                "unexpected error: {perm_err}"
            );
        }

        // 6. Not-yet-created descendants under a clean real directory succeed.
        reject_symlinks(&real_base.join("future_dir/future_file"))
            .expect("not-yet-created descendant under real dir must succeed");

        // 7. Empty path fails closed.
        assert!(reject_symlinks(Path::new("")).is_err());
    }

    #[test]
    fn entry_count_is_bounded() {
        let mut cache = ExtractionCache::empty("b");
        let sample = FileExtraction {
            units: Vec::new(),
            type_decls: Vec::new(),
            type_shapes: Vec::new(),
        };
        cache.insert("old".to_owned(), "x".to_owned(), sample.clone());
        for i in 0..MAX_CACHE_ENTRIES {
            cache.insert("cur".to_owned(), format!("{i:08}"), sample.clone());
        }
        assert_eq!(cache.stats().entries, MAX_CACHE_ENTRIES);
        // The entry under the other fingerprint was evicted first.
        assert!(!cache.contains("old", "x"));
        cache.insert("cur".to_owned(), "extra".to_owned(), sample);
        assert_eq!(cache.stats().entries, MAX_CACHE_ENTRIES);
        assert!(cache.contains("cur", "extra"));

        // A full cache round-trips through the binary format.
        let bytes = encode_cache("b", &cache.entries).unwrap();
        assert_eq!(
            decode_cache(&bytes, "b").map(|e| e.len()),
            Some(MAX_CACHE_ENTRIES)
        );
    }

    #[test]
    fn cache_path_prefers_absolute_xdg_then_home() {
        let file = Path::new("vein").join(CACHE_FILE_NAME);
        assert_eq!(
            cache_path_from(Some("/x".into()), Some("/h".into())),
            Some(Path::new("/x").join(&file))
        );
        assert_eq!(
            cache_path_from(Some("relative".into()), Some("/h".into())),
            Some(Path::new("/h/.cache").join(&file))
        );
        assert_eq!(cache_path_from(Some("".into()), None), None);
        assert_eq!(cache_path_from(None, None), None);
    }

    #[test]
    fn scan_cache_reuses_extractions_across_runs_and_matches_uncached_report() {
        let dir = TempDir::new("scan");
        let path = dir.0.join(CACHE_FILE_NAME);
        let files = sources(&[
            ("src/a.rs", SRC_A),
            ("src/b.rs", SRC_B),
            ("src/broken.rs", "fn ("),
        ]);
        let key = CacheKey::new(10, 150);
        let run = |opts: &CacheOptions| {
            let mut scan =
                ScanCache::open_at(opts, key, Some(path.clone()), Some("b".to_owned())).unwrap();
            let mut analyzer = analyzer(10);
            scan.ingest_files(&mut analyzer, "repo", &files);
            let (stats, err) = scan.finish();
            assert_eq!(err, None);
            (stats, serde_json::to_string(&analyzer.finish()).unwrap())
        };

        let reference = uncached_report(10, &files);

        let (cold, cold_report) = run(&enabled());
        assert_eq!((cold.hits, cold.misses, cold.entries), (0, 3, 2));
        let (warm, warm_report) = run(&enabled());
        assert_eq!((warm.hits, warm.misses, warm.entries), (2, 1, 2));
        assert_eq!(cold_report, reference);
        assert_eq!(warm_report, reference);

        // A changed threshold misses on every file.
        let mut scan = ScanCache::open_at(
            &enabled(),
            CacheKey::new(20, 150),
            Some(path.clone()),
            Some("b".to_owned()),
        )
        .unwrap();
        scan.ingest_files(&mut analyzer(20), "repo", &files);
        assert_eq!(scan.finish().0.hits, 0);

        let disabled = CacheOptions {
            mode: CacheMode::Disabled,
            print_stats: false,
            clear_first: true,
        };
        let (stats, report) = run(&disabled);
        assert_eq!((stats.hits, stats.entries), (0, 0));
        assert_eq!(report, reference);
        assert!(
            !path.exists(),
            "--clear-cache removed it and --no-cache did not rewrite it"
        );
    }

    #[test]
    fn identical_bytes_in_different_languages_never_share_a_cache_entry() {
        let dir = TempDir::new("langs");
        let path = dir.0.join(CACHE_FILE_NAME);
        let body = "def total(items, bias):\n    acc = bias\n    for item in items:\n        if item > 10:\n            acc = acc + item * 2\n        else:\n            acc = acc - item\n    return acc\n";
        let probe = analyzer(10);
        let as_json =
            |lang| serde_json::to_string(&probe.extract_source_for_language(lang, body)).unwrap();
        assert_ne!(
            as_json(SourceLanguage::Nix),
            as_json(SourceLanguage::Python),
            "fixture must extract differently per language"
        );
        // The same bytes as Nix, Python, and Python test code (marked at ingest, not cached).
        let files = sources(&[
            ("a/total.nix", body),
            ("b/total.py", body),
            ("c/test_total.py", body),
        ]);
        let reference = uncached_report(10, &files);
        let key = CacheKey::new(10, 150);
        let run = || {
            let mut scan =
                ScanCache::open_at(&enabled(), key, Some(path.clone()), Some("b".to_owned()))
                    .unwrap();
            let mut analyzer = analyzer(10);
            scan.ingest_files(&mut analyzer, "repo", &files);
            let (stats, err) = scan.finish();
            assert_eq!(err, None);
            (stats, serde_json::to_string(&analyzer.finish()).unwrap())
        };
        let (cold, cold_report) = run();
        assert_eq!((cold.hits, cold.entries), (1, 2), "one entry per language");
        let (warm, warm_report) = run();
        assert_eq!((warm.hits, warm.misses), (3, 0));
        assert_eq!(cold_report, reference);
        assert_eq!(warm_report, reference);
    }

    #[test]
    fn dep_cache_dir_prefers_absolute_xdg_then_home() {
        let deps = Path::new("vein").join(DEP_CACHE_DIR_NAME);
        assert_eq!(
            dep_cache_dir_from(Some("/x".into()), Some("/h".into())),
            Some(Path::new("/x").join(&deps))
        );
        assert_eq!(
            dep_cache_dir_from(Some("relative".into()), Some("/h".into())),
            Some(Path::new("/h/.cache").join(&deps))
        );
        assert_eq!(dep_cache_dir_from(Some("".into()), None), None);
        assert_eq!(dep_cache_dir_from(None, None), None);
        let _ = default_dep_cache_dir();
    }

    #[test]
    fn dep_cache_round_trip_hit_miss_and_immutable_on_hit() {
        let dir = TempDir::new("dep-roundtrip");
        let deps_dir = dir.0.join("vein").join(DEP_CACHE_DIR_NAME);
        let files = sources(&[
            ("src/a.rs", SRC_A),
            ("src/b.rs", SRC_B),
            ("src/broken.rs", "fn ("),
        ]);
        let key = CacheKey::new(10, 150);
        let pkg = "cargo:demo@1.0.0:0123456789abcdef";
        let reference = uncached_report(10, &files);

        let dep_cache = DepCache::open_at(
            &enabled(),
            Some(deps_dir.clone()),
            Some("build-1".to_owned()),
        )
        .unwrap();
        assert!(dep_cache.load_package(pkg, key).is_none());

        let mut cold_analyzer = analyzer(10);
        let cold = dep_cache
            .load_or_extract_package(pkg, key, &files, &mut cold_analyzer, "repo")
            .unwrap();
        assert_eq!(
            cold,
            CacheStats {
                entries: 2,
                hits: 0,
                misses: 3
            }
        );
        assert_eq!(
            serde_json::to_string(&cold_analyzer.finish()).unwrap(),
            reference
        );

        let pkg_path = dep_cache.package_path(pkg, key).unwrap();
        assert!(pkg_path.is_file());
        let saved_bytes = fs::read(&pkg_path).unwrap();
        assert!(saved_bytes.starts_with(b"VEINCAC2"));

        // Direct load_package succeeds for warm package without mutating disk.
        let loaded = dep_cache.load_package(pkg, key).unwrap();
        assert!(!loaded.is_dirty());
        assert_eq!(loaded.stats().entries, 2);

        // Second run hits all valid files without rewriting the package file.
        let mut warm_analyzer = analyzer(10);
        let warm = dep_cache
            .load_or_extract_package(pkg, key, &files, &mut warm_analyzer, "repo")
            .unwrap();
        assert_eq!(
            warm,
            CacheStats {
                entries: 2,
                hits: 2,
                misses: 1
            }
        );
        assert_eq!(
            serde_json::to_string(&warm_analyzer.finish()).unwrap(),
            reference
        );
        assert_eq!(fs::read(&pkg_path).unwrap(), saved_bytes);

        // Disabled mode works cleanly via open() and open_at().
        let disabled_opts = CacheOptions {
            mode: CacheMode::Disabled,
            print_stats: false,
            clear_first: false,
        };
        let opened_disabled = DepCache::open(&disabled_opts).unwrap();
        assert!(opened_disabled.package_path(pkg, key).is_none());
        let mut disabled_analyzer = analyzer(10);
        let disabled_stats = opened_disabled
            .load_or_extract_package(pkg, key, &files, &mut disabled_analyzer, "repo")
            .unwrap();
        assert_eq!(disabled_stats.hits, 0);
        assert_eq!(disabled_stats.entries, 0);
        assert!(opened_disabled.save_package(pkg, key, &loaded).is_ok());

        // clear_first empties the deps directory.
        let clear_opts = CacheOptions {
            mode: CacheMode::Disabled,
            print_stats: false,
            clear_first: true,
        };
        DepCache::open_at(&clear_opts, Some(deps_dir), Some("build-1".to_owned())).unwrap();
        assert!(!pkg_path.exists());
    }

    #[test]
    fn dep_cache_isolates_config_fingerprints_and_length_frames_keys() {
        let dir = TempDir::new("dep-isolation");
        let deps_dir = dir.0.join("deps");
        let dep_cache =
            DepCache::open_at(&enabled(), Some(deps_dir), Some("b".to_owned())).unwrap();
        let files = sources(&[("src/a.rs", SRC_A)]);
        let pkg = "cargo:serde@1.0.0:abcdef";
        let key_10 = CacheKey::new(10, 150);
        let key_20 = CacheKey::new(20, 150);
        let key_blocks = CacheKey::with_blocks(10, 150, Some(15));

        assert_ne!(
            dep_cache_file_stem(pkg, key_10),
            dep_cache_file_stem(pkg, key_20)
        );
        assert_ne!(
            dep_cache_file_stem(pkg, key_10),
            dep_cache_file_stem(pkg, key_blocks)
        );
        // Length framing prevents delimiter-shifting collisions.
        assert_ne!(
            dep_cache_file_stem("a\0v2:fn10", key_10),
            dep_cache_file_stem("a", key_10)
        );

        let s1 = dep_cache
            .load_or_extract_package(pkg, key_10, &files, &mut analyzer(10), "dep")
            .unwrap();
        assert_eq!((s1.hits, s1.misses), (0, 1));

        let s2 = dep_cache
            .load_or_extract_package(pkg, key_20, &files, &mut analyzer(20), "dep")
            .unwrap();
        assert_eq!((s2.hits, s2.misses), (0, 1));

        // Original config file is still intact and warm.
        let s3 = dep_cache
            .load_or_extract_package(pkg, key_10, &files, &mut analyzer(10), "dep")
            .unwrap();
        assert_eq!((s3.hits, s3.misses), (1, 0));
    }

    #[test]
    fn dep_cache_reextracts_changed_file_in_mutable_path_dep_with_same_key() {
        let dir = TempDir::new("dep-mutable-path");
        let deps_dir = dir.0.join("deps");
        let dep_cache =
            DepCache::open_at(&enabled(), Some(deps_dir), Some("b".to_owned())).unwrap();
        let key = CacheKey::new(10, 150);
        let pkg = "cargo:local-helper@0.1.0:path-abcdef0123456789";

        let initial = sources(&[("src/a.rs", SRC_A), ("src/b.rs", SRC_B)]);
        let mut a1 = analyzer(10);
        let s1 = dep_cache
            .load_or_extract_package(pkg, key, &initial, &mut a1, "local-helper")
            .unwrap();
        assert_eq!((s1.hits, s1.misses), (0, 2));

        // Same version & package key, but src/b.rs changed on disk.
        let modified_b = "pub fn digest(input: &[u8]) -> usize {\n    let mut acc = 7usize;\n    for b in input { acc = acc.wrapping_sub(*b as usize); }\n    if acc > 3 { return acc + 2; }\n    acc\n}\n";
        let updated = sources(&[("src/a.rs", SRC_A), ("src/b.rs", modified_b)]);
        let mut a2 = analyzer(10);
        let s2 = dep_cache
            .load_or_extract_package(pkg, key, &updated, &mut a2, "local-helper")
            .unwrap();
        // src/a.rs hit via file_blake3, src/b.rs missed and re-extracted cleanly.
        assert_eq!((s2.hits, s2.misses), (1, 1));
        assert_eq!(
            serde_json::to_string(&a2.finish()).unwrap(),
            uncached_report(10, &updated)
        );
    }

    #[test]
    fn dep_cache_recovers_from_corrupt_and_truncated_files() {
        let dir = TempDir::new("dep-corrupt");
        let deps_dir = dir.0.join("deps");
        fs::create_dir_all(&deps_dir).unwrap();
        let dep_cache =
            DepCache::open_at(&enabled(), Some(deps_dir), Some("b".to_owned())).unwrap();
        let files = sources(&[("src/a.rs", SRC_A)]);
        let key = CacheKey::new(10, 150);
        let pkg = "cargo:corrupt@0.1.0:deadbeef";
        let path = dep_cache.package_path(pkg, key).unwrap();

        for bad in [
            b"not a cache".to_vec(),
            b"VEINCAC2\x02\x00\x00\x00".to_vec(),
        ] {
            fs::write(&path, &bad).unwrap();
            assert!(dep_cache.load_package(pkg, key).is_none());

            let stats = dep_cache
                .load_or_extract_package(pkg, key, &files, &mut analyzer(10), "dep")
                .unwrap();
            assert_eq!((stats.hits, stats.misses, stats.entries), (0, 1, 1));

            // Subsequent load hits the healed file.
            let warm = dep_cache
                .load_or_extract_package(pkg, key, &files, &mut analyzer(10), "dep")
                .unwrap();
            assert_eq!((warm.hits, warm.misses, warm.entries), (1, 0, 1));
        }
    }

    #[test]
    fn dep_cache_invalidates_on_build_id_change() {
        let dir = TempDir::new("dep-buildid");
        let deps_dir = dir.0.join("deps");
        let files = sources(&[("src/a.rs", SRC_A)]);
        let key = CacheKey::new(10, 150);
        let pkg = "cargo:buildid@1.0.0:1111";

        let cache_v1 = DepCache::open_at(
            &enabled(),
            Some(deps_dir.clone()),
            Some("build-1".to_owned()),
        )
        .unwrap();
        let s1 = cache_v1
            .load_or_extract_package(pkg, key, &files, &mut analyzer(10), "dep")
            .unwrap();
        assert_eq!((s1.hits, s1.misses), (0, 1));

        let cache_v2 =
            DepCache::open_at(&enabled(), Some(deps_dir), Some("build-2".to_owned())).unwrap();
        assert!(cache_v2.load_package(pkg, key).is_none());
        let s2 = cache_v2
            .load_or_extract_package(pkg, key, &files, &mut analyzer(10), "dep")
            .unwrap();
        assert_eq!((s2.hits, s2.misses), (0, 1));

        let s3 = cache_v2
            .load_or_extract_package(pkg, key, &files, &mut analyzer(10), "dep")
            .unwrap();
        assert_eq!((s3.hits, s3.misses), (1, 0));
    }

    #[cfg(unix)]
    #[test]
    fn dep_cache_refuses_symlinks_on_load_save_and_clear() {
        let dir = TempDir::new("dep-symlink");
        let deps_dir = dir.0.join("deps");
        fs::create_dir_all(&deps_dir).unwrap();
        let files = sources(&[("src/a.rs", SRC_A)]);
        let key = CacheKey::new(10, 150);
        let pkg = "cargo:sym@1.0.0:abcd";

        // 1. Leaf symlink at the package cache file.
        let victim = dir.0.join("victim.bin");
        fs::write(&victim, "precious").unwrap();
        let dep_cache =
            DepCache::open_at(&enabled(), Some(deps_dir.clone()), Some("b".to_owned())).unwrap();
        let pkg_path = dep_cache.package_path(pkg, key).unwrap();
        std::os::unix::fs::symlink(&victim, &pkg_path).unwrap();

        assert!(dep_cache.load_package(pkg, key).is_none());
        let err = dep_cache
            .save_package(pkg, key, &ExtractionCache::empty("b"))
            .unwrap_err();
        assert!(err.contains("symlinked"), "{err}");
        let err = dep_cache
            .load_or_extract_package(pkg, key, &files, &mut analyzer(10), "dep")
            .unwrap_err();
        assert!(err.contains("symlinked"), "{err}");
        let err = DepCache::clear_dir(&deps_dir).unwrap_err();
        assert!(err.contains("symlinked"), "{err}");
        assert_eq!(fs::read_to_string(&victim).unwrap(), "precious");

        // 2. Ancestor directory symlink (`link -> real_dir`).
        let real_dir = dir.0.join("real");
        fs::create_dir_all(&real_dir).unwrap();
        let link_dir = dir.0.join("link");
        std::os::unix::fs::symlink(&real_dir, &link_dir).unwrap();
        let linked_deps = link_dir.join("deps");
        let linked_cache =
            DepCache::open_at(&enabled(), Some(linked_deps.clone()), Some("b".to_owned())).unwrap();
        assert!(linked_cache.load_package(pkg, key).is_none());
        let err = linked_cache
            .load_or_extract_package(pkg, key, &files, &mut analyzer(10), "dep")
            .unwrap_err();
        assert!(err.contains("symlinked"), "{err}");
        let err = DepCache::clear_dir(&linked_deps).unwrap_err();
        assert!(err.contains("symlinked"), "{err}");
        assert!(!real_dir.join("deps").exists());
    }

    #[test]
    #[ignore]
    fn zz_bench_real_cache() {
        let path = PathBuf::from(std::env::var("VEIN_BENCH_CACHE").unwrap());
        let bytes = fs::read(&path).unwrap();
        let mut r = Reader::new(&bytes);
        r.take(12).unwrap();
        let n = r.u32_usize().unwrap();
        let build = std::str::from_utf8(r.take(n).unwrap()).unwrap().to_owned();
        let t = std::time::Instant::now();
        let entries = decode_cache(&bytes, &build).unwrap();
        eprintln!("decode {} entries: {:?}", entries.len(), t.elapsed());
        let t = std::time::Instant::now();
        let h = blake3::hash(&bytes);
        eprintln!("blake3 {:?} {}", t.elapsed(), h.as_bytes()[0]);
        let t = std::time::Instant::now();
        let mut r = Reader::new(&bytes);
        r.take(12 + 4 + n + 4).unwrap();
        let sc = r.count().unwrap();
        let mut table = Vec::new();
        for _ in 0..sc {
            let len = r.usize().unwrap();
            table.push(std::str::from_utf8(r.take(len).unwrap()).unwrap());
        }
        eprintln!("table {} strings {:?}", sc, t.elapsed());
        let t = std::time::Instant::now();
        drop(entries);
        eprintln!("drop {:?}", t.elapsed());
        let entries = decode_cache(&bytes, &build).unwrap();
        let mut cache = ExtractionCache::empty(&build);
        for (fp, h, e) in entries {
            cache.insert(fp, h, e);
        }
        let t = std::time::Instant::now();
        let out = encode_cache(&build, &cache.entries).unwrap();
        eprintln!("encode {} bytes: {:?}", out.len(), t.elapsed());
        let t = std::time::Instant::now();
        let mut json = Vec::new();
        for (fp, files) in &cache.entries {
            for (h, e) in files {
                serde_json::to_writer(&mut json, &(fp, h, e)).unwrap();
                json.push(b'\n');
            }
        }
        eprintln!("json encode {} bytes: {:?}", json.len(), t.elapsed());
        let t = std::time::Instant::now();
        let lines: Vec<&[u8]> = json
            .split(|&b| b == b'\n')
            .filter(|l| !l.is_empty())
            .collect();
        let parsed: Vec<CacheEntry> = lines
            .par_iter()
            .map(|l| serde_json::from_slice(l).unwrap())
            .collect();
        eprintln!("json decode {}: {:?}", parsed.len(), t.elapsed());
    }

    #[test]
    fn drift_probe_cache_round_trips_atomically_and_honors_disabled_and_clear() {
        let dir = TempDir::new("drift-probes");
        let path = dir.0.join(DRIFT_CACHE_FILE_NAME);
        let enabled = CacheOptions {
            mode: CacheMode::Enabled,
            print_stats: false,
            clear_first: false,
        };
        let verdict = CachedDriftVerdict {
            equiv_ok: false,
            left_implies_right: true,
            right_implies_left: false,
            counterexample: Some("b = 67 ('C')".to_owned()),
        };

        let mut cache = DriftProbeCache::open_at(&enabled, Some(path.clone())).unwrap();
        assert!(cache.get("fp-1").is_none());
        cache.insert("fp-1".to_owned(), verdict.clone());
        cache.finish().unwrap();

        let reloaded = DriftProbeCache::open_at(&enabled, Some(path.clone())).unwrap();
        assert_eq!(reloaded.get("fp-1"), Some(&verdict));

        // Disabled mode ignores persisted entries.
        let disabled = CacheOptions {
            mode: CacheMode::Disabled,
            print_stats: false,
            clear_first: false,
        };
        let bypass = DriftProbeCache::open_at(&disabled, Some(path.clone())).unwrap();
        assert!(bypass.get("fp-1").is_none());

        // Corrupt file degrades safely to empty without error.
        fs::write(&path, b"{not valid json").unwrap();
        let corrupt = DriftProbeCache::open_at(&enabled, Some(path.clone())).unwrap();
        assert!(corrupt.get("fp-1").is_none());

        // Clear removes file cleanly.
        let clear = CacheOptions {
            mode: CacheMode::Enabled,
            print_stats: false,
            clear_first: true,
        };
        let cleared = DriftProbeCache::open_at(&clear, Some(path.clone())).unwrap();
        assert!(cleared.get("fp-1").is_none());
        assert!(!path.exists());
    }
}
