use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use vein_core::ca_store::CaBlobDigest;
use vein_core::cas_proof_cache::{
    CAS_FORMAT_CA_BAO_16K_V1, CasLookupOutcome, CasProofKeyInput, CasProofRecord,
    cas_entry_rel_path, compute_ca_bao_root_digest, parse_and_verify_record,
};

static NEXT_TEST_ID: AtomicU64 = AtomicU64::new(0);

fn temp_dir(label: &str) -> PathBuf {
    let id = NEXT_TEST_ID.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("vein-cas-e2e-{label}-{}-{id}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn collect_json_files(root: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let Ok(entries) = fs::read_dir(root) else {
        return out;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            out.extend(collect_json_files(&path));
        } else if path.extension().and_then(|e| e.to_str()) == Some("json") {
            out.push(path);
        }
    }
    out.sort();
    out
}

#[test]
fn vein_guard_cas_proof_cache_hit_miss_binary_change_and_tamper_fail_closed() {
    let bin = env!("CARGO_BIN_EXE_vein");
    let repo_dir = temp_dir("repo");
    let cas_dir = temp_dir("cas");
    let src_file = repo_dir.join("src").join("lib.rs");
    fs::create_dir_all(src_file.parent().expect("parent")).expect("create src");
    fs::write(&src_file, "pub fn add_one(x: u32) -> u32 { x + 1 }\n").expect("write lib.rs");

    // 0. Without VEIN_CAS_DIR, cache stays completely off (backward compatible).
    let out_off = Command::new(bin)
        .args(["guard", "--json", "--no-mneme-guards"])
        .arg(&src_file)
        .arg("--repo")
        .arg(&repo_dir)
        .env_remove("VEIN_CAS_DIR")
        .output()
        .expect("run vein guard without VEIN_CAS_DIR");
    assert!(
        out_off.status.success(),
        "vein guard failed: {}",
        String::from_utf8_lossy(&out_off.stderr)
    );
    assert!(
        collect_json_files(&cas_dir).is_empty(),
        "CAS dir must stay empty when VEIN_CAS_DIR is unset"
    );

    // 1. With VEIN_CAS_DIR: first run populates CAS entry; second identical run hits it.
    let out_first = Command::new(bin)
        .args(["guard", "--json", "--no-mneme-guards"])
        .arg(&src_file)
        .arg("--repo")
        .arg(&repo_dir)
        .env("VEIN_CAS_DIR", &cas_dir)
        .output()
        .expect("run vein guard with VEIN_CAS_DIR (miss -> store)");
    assert!(out_first.status.success());
    let entries_after_first = collect_json_files(&cas_dir);
    assert_eq!(entries_after_first.len(), 1, "expected 1 CAS entry");

    let entry_path = entries_after_first[0].clone();
    let stored_bytes = fs::read(&entry_path).expect("read CAS entry");
    let stored_record: CasProofRecord =
        serde_json::from_slice(&stored_bytes).expect("parse stored CasProofRecord");
    assert_eq!(stored_record.cas_format, CAS_FORMAT_CA_BAO_16K_V1);
    assert_eq!(
        stored_record.payload_bao_root,
        compute_ca_bao_root_digest(stored_record.payload_json.as_bytes())
    );
    assert_eq!(
        entry_path,
        cas_dir.join(cas_entry_rel_path(&stored_record.cache_key))
    );
    assert_eq!(
        parse_and_verify_record(&stored_record.cache_key, &stored_bytes),
        CasLookupOutcome::Hit(stored_record.clone())
    );

    let out_second = Command::new(bin)
        .args(["guard", "--json", "--no-mneme-guards"])
        .arg(&src_file)
        .arg("--repo")
        .arg(&repo_dir)
        .env("VEIN_CAS_DIR", &cas_dir)
        .output()
        .expect("run vein guard with VEIN_CAS_DIR (hit)");
    assert!(out_second.status.success());
    assert_eq!(collect_json_files(&cas_dir).len(), 1);

    // 2. 1-byte source edit -> MISS (produces a distinct CAS key/entry).
    fs::write(&src_file, "pub fn add_one(x: u32) -> u32 { x + 2 }\n").expect("1-byte edit");
    let out_edited = Command::new(bin)
        .args(["guard", "--json", "--no-mneme-guards"])
        .arg(&src_file)
        .arg("--repo")
        .arg(&repo_dir)
        .env("VEIN_CAS_DIR", &cas_dir)
        .output()
        .expect("run vein guard after 1-byte source edit");
    assert!(out_edited.status.success());
    assert_eq!(
        collect_json_files(&cas_dir).len(),
        2,
        "1-byte source edit must miss and write a distinct CAS entry"
    );

    // 3. Binary-hash change -> MISS (different key for identical sources).
    let bin_v1 = CaBlobDigest::from_bytes(b"vein-exe-v1");
    let bin_v2 = CaBlobDigest::from_bytes(b"vein-exe-v2");
    let src_bytes = fs::read(&src_file).expect("read src");
    let key_v1 = CasProofKeyInput::from_raw_sources([("src/lib.rs", src_bytes.as_slice())], bin_v1)
        .compute_key();
    let key_v2 = CasProofKeyInput::from_raw_sources([("src/lib.rs", src_bytes.as_slice())], bin_v2)
        .compute_key();
    assert_ne!(
        key_v1, key_v2,
        "binary-hash change must produce a distinct CAS key"
    );

    // 4. 1-byte tampered cache JSON -> fail-closed rejection (never false HIT).
    fs::write(&src_file, "pub fn add_one(x: u32) -> u32 { x + 1 }\n").expect("restore src");
    let mut tampered = stored_bytes.clone();
    let pos = tampered
        .windows(12)
        .position(|w| w == b"payload_json")
        .expect("payload_json field present");
    // Mutate 1 byte inside payload_json value after the key.
    let value_pos = pos + 18;
    tampered[value_pos] ^= 0x01;
    assert!(
        matches!(
            parse_and_verify_record(&stored_record.cache_key, &tampered),
            CasLookupOutcome::Tampered { .. }
        ),
        "1-byte tampered CAS JSON must return Tampered"
    );
    fs::write(&entry_path, &tampered).expect("write tampered entry to disk");

    let out_after_tamper = Command::new(bin)
        .args(["guard", "--json", "--no-mneme-guards"])
        .arg(&src_file)
        .arg("--repo")
        .arg(&repo_dir)
        .env("VEIN_CAS_DIR", &cas_dir)
        .output()
        .expect("run vein guard against tampered CAS entry");
    assert!(out_after_tamper.status.success());
    // Re-evaluation should have healed/overwritten the tampered entry with a valid record.
    let healed_bytes = fs::read(&entry_path).expect("read healed entry");
    assert!(matches!(
        parse_and_verify_record(&stored_record.cache_key, &healed_bytes),
        CasLookupOutcome::Hit(_)
    ));

    let _ = fs::remove_dir_all(&repo_dir);
    let _ = fs::remove_dir_all(&cas_dir);
}
