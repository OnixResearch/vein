//! Content-addressed incremental extraction cache.
//!
//! Parsing and alpha-normalizing every file dominates repeat scans of large repo fleets.
//! [`FileExtraction`] is a pure function of the file contents and the extraction
//! thresholds, so it is cached under `(config fingerprint, file BLAKE3)` in one JSON file
//! (default `$XDG_CACHE_HOME/vein/extract-cache-v1.json`). The file also records the
//! BLAKE3 of the running `vein` executable: a rebuilt binary may normalize differently,
//! so its cache starts empty instead of serving stale extractions.
//!
//! The cache never fails a scan: a missing, symlinked, or mismatched file loads as an
//! empty cache, corrupt entry lines are dropped, and the file is rewritten (atomically,
//! via a sibling temp file) whenever its entries change.

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::{BufWriter, ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use rayon::prelude::*;
use vein_core::Analyzer;
use vein_core::normalize::FileExtraction;

use crate::cli::{CacheMode, CacheOptions};
use crate::walk::SourceFile;

/// Bumped whenever the on-disk layout or the meaning of a cached entry changes.
pub const CACHE_SCHEMA_VERSION: u32 = 1;

/// Cache file name under `<cache dir>/vein/`.
const CACHE_FILE_NAME: &str = "extract-cache-v1.json";

/// Upper bound on cached files so the cache never grows without limit.
pub const MAX_CACHE_ENTRIES: usize = 50_000;

/// Extraction settings an entry depends on, besides the file contents.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CacheKey {
    pub schema_version: u32,
    pub min_fn_tokens: usize,
    pub min_file_tokens: usize,
    pub min_block_tokens: Option<usize>,
}

impl CacheKey {
    #[cfg(test)]
    pub fn new(min_fn_tokens: usize, min_file_tokens: usize) -> Self {
        Self::with_blocks(min_fn_tokens, min_file_tokens, None)
    }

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
        }
    }

    /// Stable string form used as the outer cache key.
    pub fn fingerprint(&self) -> String {
        match self.min_block_tokens {
            Some(blk) => format!(
                "v{}:fn{}:file{}:blk{}",
                self.schema_version, self.min_fn_tokens, self.min_file_tokens, blk
            ),
            None => format!(
                "v{}:fn{}:file{}",
                self.schema_version, self.min_fn_tokens, self.min_file_tokens
            ),
        }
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
///
/// On disk (JSON Lines): a header line `{"build_id":"<hex>","schema_version":N}`, then
/// one `["<fingerprint>","<file blake3>",<extraction>]` line per entry, so a stale header
/// is rejected before the body is parsed and entry lines deserialize in parallel.
#[derive(Debug)]
pub struct ExtractionCache {
    build_id: String,
    entries: Entries,
    len: usize,
    /// Entries changed since load, so an unchanged cache is not rewritten.
    dirty: bool,
    hits: AtomicUsize,
    misses: AtomicUsize,
}

type Entries = BTreeMap<String, BTreeMap<String, FileExtraction>>;

/// One on-disk entry line: `(fingerprint, file blake3, extraction)`.
type CacheLine = (String, String, FileExtraction);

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
    /// corrupt, or mismatched (schema or build) file yields an empty cache.
    pub fn load(path: &Path, build_id: &str) -> Self {
        let mut cache = Self::empty(build_id);
        let is_regular_file = fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_file());
        let Some((line_count, entries)) = is_regular_file
            .then(|| fs::read(path).ok())
            .flatten()
            .and_then(|bytes| parse_cache_file(&bytes, build_id))
        else {
            return cache;
        };
        for (fingerprint, hash, extraction) in entries {
            cache.insert(fingerprint, hash, extraction);
        }
        // Rewrite on save if corrupt or duplicate lines were dropped or entries evicted.
        cache.dirty = cache.len != line_count;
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
    /// Refuses a symlinked cache directory or cache file.
    pub fn save_atomic(&self, path: &Path) -> Result<(), String> {
        let (dir, file_name) = match (path.parent(), path.file_name()) {
            (Some(dir), Some(name)) => (dir, name),
            _ => return Err(format!("invalid cache path {}", path.display())),
        };
        fs::create_dir_all(dir)
            .map_err(|e| format!("failed to create cache directory {}: {e}", dir.display()))?;
        reject_symlink(dir)?;
        reject_symlink(path)?;

        let mut tmp_name: OsString = file_name.to_owned();
        tmp_name.push(format!(".tmp.{}", std::process::id()));
        let tmp = dir.join(tmp_name);
        match fs::remove_file(&tmp) {
            Ok(()) => {}
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) => return Err(format!("failed to remove stale {}: {e}", tmp.display())),
        }
        let written = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp)
            .map_err(|e| format!("failed to create {}: {e}", tmp.display()))
            .and_then(|file| self.write_json(file, &tmp))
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

    fn write_json(&self, file: File, tmp: &Path) -> Result<(), String> {
        let io_err = |e: std::io::Error| format!("failed to write {}: {e}", tmp.display());
        let json_err = |e: serde_json::Error| format!("failed to write {}: {e}", tmp.display());
        let mut out = BufWriter::new(file);
        let header = serde_json::json!({
            "schema_version": CACHE_SCHEMA_VERSION,
            "build_id": self.build_id,
        });
        serde_json::to_writer(&mut out, &header).map_err(json_err)?;
        for (fingerprint, files) in &self.entries {
            for (hash, extraction) in files {
                out.write_all(b"\n").map_err(io_err)?;
                serde_json::to_writer(&mut out, &(fingerprint, hash, extraction))
                    .map_err(json_err)?;
            }
        }
        out.write_all(b"\n").map_err(io_err)?;
        let file = out.into_inner().map_err(|e| io_err(e.into_error()))?;
        file.sync_all().map_err(io_err)
    }

    /// Delete the cache file at `path` (absent is fine).
    pub fn clear(path: &Path) -> Result<(), String> {
        match fs::remove_file(path) {
            Ok(()) => Ok(()),
            Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
            Err(e) => Err(format!("failed to clear cache {}: {e}", path.display())),
        }
    }
}

/// Parse a cache file whose header matches this schema and build into its entry-line
/// count and every well-formed `(fingerprint, file blake3, extraction)` entry.
fn parse_cache_file(bytes: &[u8], build_id: &str) -> Option<(usize, Vec<CacheLine>)> {
    let mut lines = bytes.split(|&b| b == b'\n');
    let header: serde_json::Value = serde_json::from_slice(lines.next()?).ok()?;
    let matches = header
        .get("schema_version")
        .and_then(serde_json::Value::as_u64)
        == Some(u64::from(CACHE_SCHEMA_VERSION))
        && header.get("build_id").and_then(serde_json::Value::as_str) == Some(build_id);
    if !matches {
        return None;
    }
    let body: Vec<&[u8]> = lines.filter(|line| !line.is_empty()).collect();
    let entries = body
        .par_iter()
        .filter_map(|line| serde_json::from_slice(line).ok())
        .collect();
    Some((body.len(), entries))
}

fn reject_symlink(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => Err(format!(
            "refusing to use symlinked cache path {}",
            path.display()
        )),
        _ => Ok(()),
    }
}

/// `$XDG_CACHE_HOME/vein/<file>`, else `$HOME/.cache/vein/<file>`; relative or empty
/// values are ignored per the XDG base-directory spec.
fn cache_path_from(xdg_cache_home: Option<OsString>, home: Option<OsString>) -> Option<PathBuf> {
    let absolute = |value: Option<OsString>| value.map(PathBuf::from).filter(|p| p.is_absolute());
    absolute(xdg_cache_home)
        .or_else(|| absolute(home).map(|home| home.join(".cache")))
        .map(|base| base.join("vein").join(CACHE_FILE_NAME))
}

/// Default cache file location, or `None` when neither variable is usable.
pub fn default_cache_path() -> Option<PathBuf> {
    cache_path_from(std::env::var_os("XDG_CACHE_HOME"), std::env::var_os("HOME"))
}

/// BLAKE3 of the running executable, identifying the extraction code that produced
/// cached entries.
fn current_build_id() -> Option<String> {
    let exe = std::env::current_exe().ok()?;
    let bytes = fs::read(exe).ok()?;
    Some(blake3::hash(&bytes).to_hex().to_string())
}

/// Cache state for one scan: loaded entries, their persistence target, and the
/// fingerprint of the active extraction settings.
pub struct ScanCache {
    cache: ExtractionCache,
    fingerprint: String,
    /// `None` when persistence is disabled (`--no-cache` or no usable cache location).
    path: Option<PathBuf>,
}

impl ScanCache {
    /// Honor `--clear-cache`, then load the persistent cache unless disabled.
    pub fn open(opts: &CacheOptions, key: CacheKey) -> Result<Self, String> {
        Self::open_at(opts, key, default_cache_path(), current_build_id())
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
            cache,
            fingerprint: key.fingerprint(),
            path,
        })
    }

    /// Ingest `files` (in order) into `analyzer`, extracting cache misses in parallel and
    /// recording them when persistence is enabled.
    pub fn ingest_files(&mut self, analyzer: &mut Analyzer, repo: &str, files: &[SourceFile]) {
        let Self {
            cache,
            fingerprint,
            path,
        } = self;
        let prepared: Vec<(String, Option<Option<FileExtraction>>)> = {
            let (cache, analyzer, fingerprint) = (&*cache, &*analyzer, fingerprint.as_str());
            files
                .par_iter()
                .map(|file| {
                    let hash = file_blake3(&file.source);
                    let fresh = (!cache.contains(fingerprint, &hash))
                        .then(|| analyzer.extract_source(&file.source));
                    (hash, fresh)
                })
                .collect()
        };
        for (file, (hash, fresh)) in files.iter().zip(prepared) {
            if let Some(cached) = cache.get(fingerprint, &hash) {
                analyzer.ingest_extraction(repo, &file.rel_path, cached);
                continue;
            }
            // `fresh` is `None` only if the entry was evicted after the parallel probe.
            match fresh.unwrap_or_else(|| analyzer.extract_source(&file.source)) {
                Some(extraction) => {
                    analyzer.ingest_extraction(repo, &file.rel_path, &extraction);
                    if path.is_some() {
                        cache.insert(fingerprint.clone(), hash, extraction);
                    }
                }
                None => analyzer.record_parse_error(),
            }
        }
    }

    /// Persist the cache if enabled and changed. Returns statistics and any save failure,
    /// which callers report as a warning rather than failing the scan.
    pub fn finish(self) -> (CacheStats, Option<String>) {
        let save_error = self
            .path
            .as_deref()
            .filter(|_| self.cache.is_dirty())
            .and_then(|path| self.cache.save_atomic(path).err());
        (self.cache.stats(), save_error)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};
    use vein_core::index::AnalysisConfig;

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

    fn enabled() -> CacheOptions {
        CacheOptions {
            mode: CacheMode::Enabled,
            print_stats: false,
            clear_first: false,
        }
    }

    fn sources(entries: &[(&str, &str)]) -> Vec<SourceFile> {
        entries
            .iter()
            .map(|(rel_path, source)| SourceFile {
                rel_path: (*rel_path).to_owned(),
                source: (*source).to_owned(),
            })
            .collect()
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

        let loaded = ExtractionCache::load(&path, "build-1");
        let restored = loaded.get(&key, &file_blake3(SRC_A)).unwrap();
        assert_eq!(
            serde_json::to_string(restored).unwrap(),
            serde_json::to_string(&original).unwrap()
        );
        // A different binary must not reuse entries.
        assert_eq!(ExtractionCache::load(&path, "build-2").stats().entries, 0);

        ExtractionCache::clear(&path).unwrap();
        assert!(!path.exists());
        ExtractionCache::clear(&path).unwrap();
    }

    #[test]
    fn corrupt_or_mismatched_cache_loads_empty_and_is_overwritten() {
        let dir = TempDir::new("corrupt");
        let path = dir.0.join(CACHE_FILE_NAME);
        let mut valid = ExtractionCache::empty("b");
        valid.insert("fp".to_owned(), "h".to_owned(), extraction(10, SRC_A));
        valid.save_atomic(&path).unwrap();
        let valid_bytes = fs::read(&path).unwrap();
        assert_eq!(ExtractionCache::load(&path, "b").stats().entries, 1);

        let truncated = valid_bytes[..valid_bytes.len() - 10].to_vec();
        let wrong_schema = String::from_utf8(valid_bytes.clone()).unwrap().replacen(
            "\"schema_version\":1",
            "\"schema_version\":999",
            1,
        );
        for garbage in [
            b"{not json".to_vec(),
            b"[]\n{}".to_vec(),
            truncated,
            wrong_schema.into_bytes(),
            b"{\"build_id\":\"b\",\"schema_version\":1}\n{\"fp\":{\"h\":{\"units\":7}}}".to_vec(),
        ] {
            fs::write(&path, &garbage).unwrap();
            let cache = ExtractionCache::load(&path, "b");
            assert_eq!(
                cache.stats().entries,
                0,
                "{}",
                String::from_utf8_lossy(&garbage)
            );
        }
        let mut cache = ExtractionCache::load(&path, "b");
        cache.insert("fp".to_owned(), "h".to_owned(), extraction(10, SRC_A));
        cache.save_atomic(&path).unwrap();
        assert_eq!(fs::read(&path).unwrap(), valid_bytes);

        // One corrupt line drops only that entry and marks the cache for rewrite.
        let mut mixed = valid_bytes.clone();
        mixed.extend_from_slice(b"[\"fp\",\"h2\",{\"units\":\n");
        fs::write(&path, &mixed).unwrap();
        let healed = ExtractionCache::load(&path, "b");
        assert!(healed.contains("fp", "h"));
        assert_eq!(healed.stats().entries, 1);
        assert!(healed.is_dirty());
        healed.save_atomic(&path).unwrap();
        assert_eq!(fs::read(&path).unwrap(), valid_bytes);
        assert!(!ExtractionCache::load(&path, "b").is_dirty());
    }

    #[cfg(unix)]
    #[test]
    fn symlinked_cache_file_is_ignored_and_never_written_through() {
        let dir = TempDir::new("symlink");
        let target = dir.0.join("elsewhere.json");
        fs::write(&target, "precious").unwrap();
        let path = dir.0.join(CACHE_FILE_NAME);
        std::os::unix::fs::symlink(&target, &path).unwrap();

        let cache = ExtractionCache::load(&path, "b");
        assert_eq!(cache.stats().entries, 0);
        let err = cache.save_atomic(&path).unwrap_err();
        assert!(err.contains("symlinked"), "{err}");
        assert_eq!(fs::read_to_string(&target).unwrap(), "precious");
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

        let mut reference = analyzer(10);
        for f in &files {
            reference.ingest_source("repo", &f.rel_path, &f.source);
        }
        let reference = serde_json::to_string(&reference.finish()).unwrap();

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
}
