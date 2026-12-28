//! Integration tests for the Content-Addressed Object Store (`--ca-store` / `VEIN_CA_STORE`),
//! verifying Noble `DiskBlobStore` layout compatibility (`<store>/blobs/<64-hex>.blob`),
//! cross-path deduplication, hostile-store corruption detection, symlink rejection,
//! `--build-fleet-index` / `vein guard` / `vein daemon` hot-reload, and `--emit-store-promotions`.

use std::collections::BTreeSet;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use vein_core::ca_store::{CA_STORE_MANIFEST_SCHEMA_V1, CaArtifactKind, CaBlobDigest, CaStoreRef};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

const FN_DUP_A: &str = r#"
pub fn verify_digest_alpha(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {
    let mut acc = 0usize;
    for b in input_bytes {
        acc = acc.wrapping_add((*b as usize).wrapping_mul(31));
    }
    if expected_hex.is_empty() {
        return Err("empty".to_owned());
    }
    Ok(acc.wrapping_add(expected_hex.len()))
}
"#;

const FN_DUP_B: &str = r#"
pub fn check_hash_beta(raw_data: &[u8], target_digest: &str) -> Result<usize, String> {
    let mut total = 0usize;
    for byte in raw_data {
        total = total.wrapping_add((*byte as usize).wrapping_mul(31));
    }
    if target_digest.is_empty() {
        return Err("empty".to_owned());
    }
    Ok(total.wrapping_add(target_digest.len()))
}
"#;

const LEAF_HELPER_V1: &str = r#"
pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#;

const LEAF_HELPER_V2: &str = r#"
pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub fn is_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
}
"#;

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("vein-ca-store-{label}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let full = self.path.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(&full, content).expect("write fixture file");
        full
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

struct ChildGuard(Option<Child>);

impl ChildGuard {
    fn take(&mut self) -> Option<Child> {
        self.0.take()
    }
}

impl Drop for ChildGuard {
    fn drop(&mut self) {
        if let Some(mut child) = self.0.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

fn vein_bin() -> &'static str {
    env!("CARGO_BIN_EXE_vein")
}

fn run_vein(args: &[&str]) -> Output {
    Command::new(vein_bin())
        .env_remove("VEIN_CA_STORE")
        .env_remove("VEIN_FLEET_INDEX")
        .env_remove("VEIN_VALENCE_CACHE")
        .args(args)
        .output()
        .expect("execute vein binary")
}

fn run_vein_with_env(args: &[&str], envs: &[(&str, &Path)]) -> Output {
    let mut cmd = Command::new(vein_bin());
    cmd.env_remove("VEIN_CA_STORE")
        .env_remove("VEIN_FLEET_INDEX")
        .env_remove("VEIN_VALENCE_CACHE")
        .args(args);
    for (k, v) in envs {
        cmd.env(k, v);
    }
    cmd.output().expect("execute vein binary")
}

fn list_files_with_ext(dir: &Path, ext: &str) -> Vec<PathBuf> {
    let Ok(entries) = fs::read_dir(dir) else {
        return Vec::new();
    };
    let mut out: Vec<PathBuf> = entries
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some(ext))
        .collect();
    out.sort();
    out
}

/// Assert every `<ca_store>/blobs/<hex>.blob` file is a valid 64-char lowercase hex
/// BLAKE3 digest matching the exact BLAKE3 hash of its on-disk bytes (Noble DiskBlobStore layout).
fn assert_all_blobs_match_noble_disk_layout(ca_dir: &Path) -> Vec<PathBuf> {
    let blobs_dir = ca_dir.join("blobs");
    let blobs = list_files_with_ext(&blobs_dir, "blob");
    assert!(
        !blobs.is_empty(),
        "expected immutable blobs in {}",
        blobs_dir.display()
    );
    for blob in &blobs {
        let stem = blob
            .file_stem()
            .and_then(|s| s.to_str())
            .expect("blob filename stem");
        let expected = CaBlobDigest::parse_hex(stem)
            .expect("blob filename stem must be 64-char lowercase BLAKE3 hex");
        let bytes = fs::read(blob).expect("read blob bytes");
        let actual = CaBlobDigest::from_bytes(&bytes);
        assert_eq!(
            actual,
            expected,
            "blob {} contents must hash to its exact filename",
            blob.display()
        );
    }
    blobs
}

#[test]
fn cold_to_warm_scan_uses_per_file_ca_store_with_noble_blob_layout_and_clear_cache() {
    let tmp = TempDir::new("cold-warm");
    let ca_dir = tmp.path().join("ca-store");
    let repo = tmp.path().join("repo");
    tmp.write("repo/src/alpha.rs", FN_DUP_A);
    tmp.write("repo/src/beta.rs", FN_DUP_B);

    // Cold scan with --ca-store and --cache-stats.
    let cold = run_vein(&[
        "--json",
        "--cache-stats",
        "--ca-store",
        ca_dir.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(
        cold.status.success(),
        "cold scan failed: {}",
        String::from_utf8_lossy(&cold.stderr)
    );
    let cold_stderr = String::from_utf8_lossy(&cold.stderr);
    assert!(
        cold_stderr.contains("extraction cache: 2 entries, 0 hits, 2 misses"),
        "expected 0 hits / 2 misses on cold scan, got:\n{cold_stderr}"
    );
    let cold_json: serde_json::Value =
        serde_json::from_slice(&cold.stdout).expect("parse cold JSON");
    assert!(
        cold_json["matches"]
            .as_array()
            .is_some_and(|m| !m.is_empty()),
        "expected clone match in cold scan"
    );

    // Every blob in `<ca_store>/blobs/<64-hex>.blob` hashes to its exact filename.
    let blobs = assert_all_blobs_match_noble_disk_layout(&ca_dir);
    assert_eq!(blobs.len(), 2, "expected 2 distinct extraction blobs");
    let refs = list_files_with_ext(&ca_dir.join("vein/extractions"), "ref");
    assert_eq!(refs.len(), 2, "expected 2 extraction .ref entries");

    // Warm scan via VEIN_CA_STORE env var (without explicit --ca-store flag) hits cache.
    let warm = run_vein_with_env(
        &["--json", "--cache-stats", repo.to_str().unwrap()],
        &[("VEIN_CA_STORE", &ca_dir)],
    );
    assert!(
        warm.status.success(),
        "warm scan failed: {}",
        String::from_utf8_lossy(&warm.stderr)
    );
    let warm_stderr = String::from_utf8_lossy(&warm.stderr);
    assert!(
        warm_stderr.contains("extraction cache: 2 entries, 2 hits, 0 misses"),
        "expected 2 hits / 0 misses on warm scan, got:\n{warm_stderr}"
    );
    assert_eq!(
        cold.stdout, warm.stdout,
        "warm CA-cached scan must be byte-for-byte identical to cold scan"
    );

    // `--clear-cache` clears `vein/extractions/*.ref` and causes a fresh miss while
    // preserving immutable content-addressed blobs under `blobs/`.
    let cleared = run_vein(&[
        "--json",
        "--cache-stats",
        "--clear-cache",
        "--ca-store",
        ca_dir.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(
        cleared.status.success(),
        "clear-cache scan failed: {}",
        String::from_utf8_lossy(&cleared.stderr)
    );
    let cleared_stderr = String::from_utf8_lossy(&cleared.stderr);
    assert!(
        cleared_stderr.contains("extraction cache: 2 entries, 0 hits, 2 misses"),
        "expected 0 hits / 2 misses after --clear-cache, got:\n{cleared_stderr}"
    );
    assert_all_blobs_match_noble_disk_layout(&ca_dir);
}

#[test]
fn cross_path_content_deduplication_shares_single_blob_digest() {
    let tmp = TempDir::new("dedup");
    let ca_dir = tmp.path().join("ca-store");
    let repo_a = tmp.path().join("repo-a");
    let repo_b = tmp.path().join("repo-b");

    // Two identical files in different repos AND a third file with only a different comment
    // (different file BLAKE3 -> distinct `.ref`, but identical normalized FileExtraction ->
    // same content-addressed blob in `blobs/`!).
    tmp.write("repo-a/src/a.rs", FN_DUP_A);
    tmp.write("repo-b/src/b.rs", FN_DUP_A);
    tmp.write(
        "repo-b/src/c_commented.rs",
        &format!("// distinct comment changing source hash\n{FN_DUP_A}"),
    );

    let out = run_vein(&[
        "--json",
        "--ca-store",
        ca_dir.to_str().unwrap(),
        repo_a.to_str().unwrap(),
        repo_b.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "dedup scan failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    let blobs = assert_all_blobs_match_noble_disk_layout(&ca_dir);
    let refs = list_files_with_ext(&ca_dir.join("vein/extractions"), "ref");
    assert_eq!(
        refs.len(),
        2,
        "expected 2 extraction .ref entries (exact identical pair shares key; commented file has its own key)"
    );

    // Check which blob digests are referenced by the `.ref` files.
    let referenced_blobs: BTreeSet<String> = refs
        .iter()
        .map(|p| fs::read_to_string(p).expect("read ref"))
        .collect();
    assert_eq!(
        blobs.len(),
        referenced_blobs.len(),
        "every blob must correspond to a referenced digest"
    );

    // Exact identical pair in repo-a/src/a.rs and repo-b/src/b.rs: verify a 2-file scan of
    // ONLY exact copies produces strictly 1 blob and 1 ref across both repos!
    let ca_exact = tmp.path().join("ca-exact");
    let exact_a = tmp.path().join("exact-a");
    let exact_b = tmp.path().join("exact-b");
    tmp.write("exact-a/src/one.rs", FN_DUP_A);
    tmp.write("exact-b/src/nested/two.rs", FN_DUP_A);

    let exact_out = run_vein(&[
        "--json",
        "--cache-stats",
        "--ca-store",
        ca_exact.to_str().unwrap(),
        exact_a.to_str().unwrap(),
        exact_b.to_str().unwrap(),
    ]);
    assert!(
        exact_out.status.success(),
        "exact dedup scan failed: {}",
        String::from_utf8_lossy(&exact_out.stderr)
    );
    let exact_blobs = assert_all_blobs_match_noble_disk_layout(&ca_exact);
    assert_eq!(
        exact_blobs.len(),
        1,
        "two identical files under different repos/paths must share 1 blob in blobs/"
    );
    let exact_stderr = String::from_utf8_lossy(&exact_out.stderr);
    assert!(
        exact_stderr.contains("1 hits, 1 misses"),
        "second identical file in same scan should hit deduplicated entry, got:\n{exact_stderr}"
    );
}

#[test]
fn hostile_store_corruption_is_detected_fail_closed_for_extractions_and_artifact_refs() {
    let tmp = TempDir::new("hostile");
    let ca_dir = tmp.path().join("ca-store");
    let repo = tmp.path().join("repo");
    tmp.write("repo/src/alpha.rs", FN_DUP_A);
    tmp.write("repo/src/beta.rs", FN_DUP_B);

    // 1. Extraction blob corruption: populate CA store, then corrupt a `.blob` on disk.
    let first = run_vein(&[
        "--json",
        "--ca-store",
        ca_dir.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(first.status.success());

    let blobs = assert_all_blobs_match_noble_disk_layout(&ca_dir);
    let victim_blob = &blobs[0];
    let mut corrupted = fs::read(victim_blob).expect("read blob");
    corrupted[0] ^= 0xff;
    fs::write(victim_blob, &corrupted).expect("write corrupt blob");

    // Subsequent scan MUST detect mismatch, refuse to trust corrupt blob (reports 1 miss),
    // re-extract accurately, and heal the blob on disk.
    let second = run_vein(&[
        "--json",
        "--cache-stats",
        "--ca-store",
        ca_dir.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(
        second.status.success(),
        "scan should safely re-extract on corrupt extraction blob: {}",
        String::from_utf8_lossy(&second.stderr)
    );
    let second_stderr = String::from_utf8_lossy(&second.stderr);
    assert!(
        second_stderr.contains("mismatch"),
        "expected BLAKE3 mismatch warning on stderr, got:\n{second_stderr}"
    );
    assert!(
        second_stderr.contains("1 hits, 1 misses"),
        "expected corrupt blob to be rejected as miss (1 hit, 1 miss), got:\n{second_stderr}"
    );
    assert_eq!(
        first.stdout, second.stdout,
        "re-extracted scan output must match uncorrupted output"
    );
    // And the blob on disk is healed back to a valid Noble blob.
    assert_all_blobs_match_noble_disk_layout(&ca_dir);

    // 2. Artifact ref blob corruption: build fleet-index into CA store, corrupt its `.blob`,
    // then verify `vein guard --ca-store` fails closed (non-zero exit).
    let leaf = tmp.path().join("leaf");
    tmp.write(
        "leaf/Cargo.toml",
        "[package]\nname = \"content-identity-core\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    tmp.write("leaf/src/lib.rs", LEAF_HELPER_V1);
    let idx_out = tmp.path().join("fleet.json");
    let build = run_vein(&[
        "--build-fleet-index",
        idx_out.to_str().unwrap(),
        "--ca-store",
        ca_dir.to_str().unwrap(),
        leaf.to_str().unwrap(),
    ]);
    assert!(
        build.status.success(),
        "build-fleet-index failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );

    let ref_bytes = fs::read(ca_dir.join("vein/refs/fleet-index.json")).expect("read fleet ref");
    let store_ref = CaStoreRef::from_json_bytes(&ref_bytes).expect("parse fleet ref");
    let fleet_blob = ca_dir
        .join("blobs")
        .join(format!("{}.blob", store_ref.blob_blake3().as_str()));
    let mut bad_fleet = fs::read(&fleet_blob).expect("read fleet blob");
    bad_fleet[0] ^= 0xff;
    fs::write(&fleet_blob, &bad_fleet).expect("corrupt fleet blob");

    let target = tmp.write("consumer/src/lib.rs", LEAF_HELPER_V1);
    let guard_out = run_vein(&[
        "guard",
        "--json",
        "--ca-store",
        ca_dir.to_str().unwrap(),
        target.to_str().unwrap(),
    ]);
    assert!(
        !guard_out.status.success(),
        "vein guard must fail closed when fleet-index CA blob is corrupted"
    );
    let guard_stderr = String::from_utf8_lossy(&guard_out.stderr);
    assert!(
        guard_stderr.contains("mismatch"),
        "expected digest mismatch error, got:\n{guard_stderr}"
    );
}

#[cfg(unix)]
#[test]
fn symlinked_blobs_dir_and_blob_file_are_rejected_fail_closed() {
    use std::os::unix::fs::symlink;

    let tmp = TempDir::new("symlink");
    let outside = tmp.path().join("outside");
    fs::create_dir_all(&outside).expect("mkdir outside");
    let repo = tmp.path().join("repo");
    tmp.write("repo/src/alpha.rs", FN_DUP_A);

    // 1. Symlinked `blobs/` directory is rejected fail-closed.
    let ca_sym_dir = tmp.path().join("ca-sym-dir");
    fs::create_dir_all(&ca_sym_dir).expect("mkdir ca_sym_dir");
    symlink(&outside, ca_sym_dir.join("blobs")).expect("symlink blobs/");

    let out_dir = run_vein(&[
        "--json",
        "--ca-store",
        ca_sym_dir.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(
        !out_dir.status.success(),
        "scan with symlinked blobs/ dir must fail closed"
    );
    let stderr_dir = String::from_utf8_lossy(&out_dir.stderr);
    assert!(
        stderr_dir.contains("symlink"),
        "expected symlink refusal error, got:\n{stderr_dir}"
    );

    // 2. Symlinked `.blob` file is rejected fail-closed on subsequent scan.
    let ca_sym_blob = tmp.path().join("ca-sym-blob");
    let seed = run_vein(&[
        "--json",
        "--ca-store",
        ca_sym_blob.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(seed.status.success());

    let blobs = assert_all_blobs_match_noble_disk_layout(&ca_sym_blob);
    let blob_path = &blobs[0];
    let decoy = outside.join("decoy.blob");
    fs::copy(blob_path, &decoy).expect("copy blob to decoy");
    fs::remove_file(blob_path).expect("remove real blob");
    symlink(&decoy, blob_path).expect("symlink .blob");

    let out_blob = run_vein(&[
        "--json",
        "--ca-store",
        ca_sym_blob.to_str().unwrap(),
        repo.to_str().unwrap(),
    ]);
    assert!(
        !out_blob.status.success(),
        "scan with symlinked .blob file must fail closed"
    );
    let stderr_blob = String::from_utf8_lossy(&out_blob.stderr);
    assert!(
        stderr_blob.contains("symlink"),
        "expected symlink refusal error for .blob, got:\n{stderr_blob}"
    );
}

#[test]
fn fleet_index_guard_daemon_and_store_promotions_round_trip_through_ca_store() {
    let tmp = TempDir::new("artifacts");
    let ca_dir = tmp.path().join("ca-store");

    // 1. Build fleet index with `--ca-store <DIR>` -> writes `vein/refs/fleet-index.json` + blob.
    let leaf = tmp.path().join("leaf");
    tmp.write(
        "leaf/Cargo.toml",
        "[package]\nname = \"content-identity-core\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    tmp.write("leaf/src/lib.rs", LEAF_HELPER_V1);
    let fleet_json_path = tmp.path().join("fleet.json");

    let build = run_vein(&[
        "--json",
        "--build-fleet-index",
        fleet_json_path.to_str().unwrap(),
        "--ca-store",
        ca_dir.to_str().unwrap(),
        leaf.to_str().unwrap(),
    ]);
    assert!(
        build.status.success(),
        "--build-fleet-index failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let build_stdout: serde_json::Value =
        serde_json::from_slice(&build.stdout).expect("parse build-fleet-index JSON");
    assert_eq!(build_stdout["mode"], "build-fleet-index");
    assert_eq!(build_stdout["functions"], 1);

    let fleet_ref_path = ca_dir.join("vein/refs/fleet-index.json");
    assert!(fleet_ref_path.is_file(), "fleet-index ref must be written");
    let fleet_ref =
        CaStoreRef::from_json_bytes(&fs::read(&fleet_ref_path).unwrap()).expect("parse fleet ref");
    assert_eq!(fleet_ref.schema(), CA_STORE_MANIFEST_SCHEMA_V1);
    assert_eq!(fleet_ref.kind(), CaArtifactKind::FleetIndex);
    let fleet_disk_bytes = fs::read(&fleet_json_path).unwrap();
    assert_eq!(
        fleet_ref.blob_blake3(),
        &CaBlobDigest::from_bytes(&fleet_disk_bytes)
    );

    // 2. `vein guard --ca-store <DIR>` WITHOUT `--fleet-index` detects duplicate from CA store!
    let consumer_file = tmp.write(
        "consumer/src/lib.rs",
        "pub fn dup_blake3(s: &str) -> bool {\n    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))\n}\n",
    );
    let guard = run_vein(&[
        "guard",
        "--json",
        "--ca-store",
        ca_dir.to_str().unwrap(),
        consumer_file.to_str().unwrap(),
    ]);
    assert!(
        guard.status.success(),
        "vein guard --ca-store failed: {}",
        String::from_utf8_lossy(&guard.stderr)
    );
    let guard_json: serde_json::Value =
        serde_json::from_slice(&guard.stdout).expect("parse guard JSON");
    assert_eq!(guard_json["mode"], "guard");
    assert_eq!(
        guard_json["duplicate_count"], 1,
        "vein guard --ca-store must detect fleet duplicate without --fleet-index: {guard_json}"
    );

    // 3. `vein --emit-store-promotions --ca-store <DIR>` keeps stdout intact AND writes
    //    `vein/refs/store-promotions.json` + verified `.blob`.
    let promo_repo = tmp.path().join("promo-repo");
    tmp.write("promo-repo/src/a.rs", FN_DUP_A);
    tmp.write("promo-repo/src/b.rs", FN_DUP_B);
    let promo = run_vein(&[
        "--emit-store-promotions",
        "--ca-store",
        ca_dir.to_str().unwrap(),
        promo_repo.to_str().unwrap(),
    ]);
    assert!(
        promo.status.success(),
        "--emit-store-promotions failed: {}",
        String::from_utf8_lossy(&promo.stderr)
    );
    let promo_json: serde_json::Value =
        serde_json::from_slice(&promo.stdout).expect("stdout must remain untouched JSON");
    assert_eq!(promo_json["schema"], "vein-store-promotions/v1");
    assert!(
        promo_json["candidate_count"].as_u64().unwrap_or(0) >= 1,
        "expected >= 1 store promotion candidate: {promo_json}"
    );

    let promo_ref_path = ca_dir.join("vein/refs/store-promotions.json");
    assert!(
        promo_ref_path.is_file(),
        "store-promotions ref must be written"
    );
    let promo_ref =
        CaStoreRef::from_json_bytes(&fs::read(&promo_ref_path).unwrap()).expect("parse promo ref");
    assert_eq!(promo_ref.schema(), CA_STORE_MANIFEST_SCHEMA_V1);
    assert_eq!(promo_ref.kind(), CaArtifactKind::StorePromotions);
    assert_eq!(promo_ref.artifact_schema(), "vein-store-promotions/v1");
    let promo_blob_path = ca_dir
        .join("blobs")
        .join(format!("{}.blob", promo_ref.blob_blake3().as_str()));
    let promo_blob_bytes = fs::read(&promo_blob_path).expect("read promo blob");
    assert_eq!(
        promo_blob_bytes, promo.stdout,
        "stored store-promotions blob must match stdout bytes exactly"
    );
    assert_all_blobs_match_noble_disk_layout(&ca_dir);

    // 4. `vein daemon --ca-store <DIR>` loads fleet-index from CA store AND hot-reloads
    //    when `vein/refs/fleet-index.json` updates via `--build-fleet-index --ca-store <DIR>`.
    #[cfg(unix)]
    {
        use std::os::unix::net::UnixStream;

        let sock = tmp.path().join("vein-ca.sock");
        let child = Command::new(vein_bin())
            .env_remove("VEIN_CA_STORE")
            .env_remove("VEIN_FLEET_INDEX")
            .env_remove("VEIN_VALENCE_CACHE")
            .args([
                "daemon",
                "--socket",
                sock.to_str().unwrap(),
                "--ca-store",
                ca_dir.to_str().unwrap(),
            ])
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn vein daemon");
        let mut guard_child = ChildGuard(Some(child));

        let deadline = Instant::now() + Duration::from_secs(5);
        while !sock.exists() && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(20));
        }
        assert!(sock.exists(), "daemon socket did not appear in time");

        let rpc = |req: &str| -> serde_json::Value {
            let mut stream = UnixStream::connect(&sock).expect("connect daemon");
            stream
                .write_all(format!("{req}\n").as_bytes())
                .expect("write rpc");
            stream.flush().expect("flush rpc");
            let mut reader = BufReader::new(stream);
            let mut line = String::new();
            reader.read_line(&mut line).expect("read rpc response");
            serde_json::from_str(&line).expect("parse rpc response")
        };

        let ping1 = rpc(r#"{"op":"ping"}"#);
        assert_eq!(ping1["ok"], true);
        assert_eq!(ping1["fleet_entries"], 1);

        // Rebuild fleet index with a second exported function -> daemon watches
        // `vein/refs/fleet-index.json` and hot-reloads!
        tmp.write("leaf/src/lib.rs", LEAF_HELPER_V2);
        let rebuild = run_vein(&[
            "--build-fleet-index",
            fleet_json_path.to_str().unwrap(),
            "--ca-store",
            ca_dir.to_str().unwrap(),
            leaf.to_str().unwrap(),
        ]);
        assert!(rebuild.status.success());

        let ping2 = rpc(r#"{"op":"ping"}"#);
        assert_eq!(ping2["ok"], true);
        assert_eq!(
            ping2["fleet_entries"], 2,
            "daemon must hot-reload updated CA fleet-index ref: {ping2}"
        );

        // Replacing CA fleet-index ref with a dangling symlink MUST fail closed on RPC.
        let saved_ref = fs::read(&fleet_ref_path).expect("save ref");
        fs::remove_file(&fleet_ref_path).expect("remove ref");
        std::os::unix::fs::symlink(tmp.path().join("nonexistent-ref.json"), &fleet_ref_path)
            .expect("plant dangling symlink");
        let ping_sym = rpc(r#"{"op":"ping"}"#);
        assert_eq!(
            ping_sym["ok"], false,
            "daemon must fail closed on dangling symlink CA ref: {ping_sym}"
        );
        assert!(
            ping_sym["error"]
                .as_str()
                .is_some_and(|e| e.contains("symlinked")),
            "expected symlink refusal in RPC error: {ping_sym}"
        );

        // Restoring the valid ref recovers cleanly.
        fs::remove_file(&fleet_ref_path).expect("remove dangling symlink");
        fs::write(&fleet_ref_path, &saved_ref).expect("restore ref");
        let ping3 = rpc(r#"{"op":"ping"}"#);
        assert_eq!(ping3["ok"], true, "restored CA ref should recover: {ping3}");
        assert_eq!(ping3["fleet_entries"], 2);

        // Tampering with CA ref (unknown field) MUST fail closed instead of serving stale state.
        let unknown_field_ref = String::from_utf8(saved_ref.clone())
            .expect("utf8 ref")
            .replace("\"byte_len\"", "\"extra_tamper\": true,\n  \"byte_len\"");
        fs::write(&fleet_ref_path, unknown_field_ref.as_bytes()).expect("write tampered ref");
        let ping_unknown = rpc(r#"{"op":"ping"}"#);
        assert_eq!(
            ping_unknown["ok"], false,
            "daemon must fail closed on unknown-field CA ref: {ping_unknown}"
        );

        // Tampering with CA ref (duplicate JSON key) MUST also fail closed.
        let dup_key_ref = String::from_utf8(saved_ref.clone())
            .expect("utf8 ref")
            .replace("\"byte_len\":", "\"byte_len\": 1,\n  \"byte_len\":");
        fs::write(&fleet_ref_path, dup_key_ref.as_bytes()).expect("write dup-key ref");
        let ping_dup = rpc(r#"{"op":"ping"}"#);
        assert_eq!(
            ping_dup["ok"], false,
            "daemon must fail closed on duplicate-key CA ref: {ping_dup}"
        );

        let bye = rpc(r#"{"op":"shutdown"}"#);
        assert_eq!(bye["ok"], true);
        assert_eq!(bye["status"], "shutting_down");

        if let Some(mut c) = guard_child.take() {
            let status = c.wait().expect("wait daemon exit");
            assert!(status.success(), "daemon shutdown must exit cleanly");
        }
    }
}
