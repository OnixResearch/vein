//! Imperative CLI runner for `--verify-triple-kernel`.
//!
//! Compiles Lean 4.35 modules strictly into an isolated temporary `.olean` directory
//! (leaving zero stray `.olean` files in any repository), verifies `#print axioms` and
//! `leanexport` NDJSON axiom closures against `["propext", "Classical.choice", "Quot.sound"]`,
//! and replays the exported kernel DAG in parallel through all three independent checkers:
//! 1. `nanoda_bin` under strict 8 MiB stack (`prlimit --stack=8388608` + `stack_size_bytes: 8388608`,
//!    `unpermitted_axiom_hard_error: true`, `unsafe_permit_all_axioms: false`),
//! 2. `con-ron --verified --jobs=1`,
//! 3. `leanchecker-paranoid --fresh --from-export --verbose`.

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use vein_core::triple_kernel::{
    TRIPLE_KERNEL_NANODA_STACK_BYTES, TRIPLE_KERNEL_TRUST_MODEL, TripleKernelModuleReport,
    TripleKernelPolicy, TripleKernelReport, extract_lean_export_roots,
    parse_con_ron_verified_count, parse_nanoda_checked_count, parse_print_axioms_output,
    render_nanoda_config_json, render_print_axioms_probe, scan_ndjson_export_axioms,
    validate_paranoid_output, validate_permitted_axioms,
};

use crate::walk::canonical_or_self;

static TRIPLE_KERNEL_TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct IsolatedTempDir(PathBuf);

impl IsolatedTempDir {
    fn new(label: &str) -> Result<Self, String> {
        let seq = TRIPLE_KERNEL_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "vein-triple-kernel-{label}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).map_err(|e| {
            format!(
                "failed to create isolated triple-kernel temp directory {}: {e}",
                dir.display()
            )
        })?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for IsolatedTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Resolved executables for `--verify-triple-kernel` (zero hardcoded store paths).
#[derive(Debug, Clone)]
pub struct TripleKernelToolchain {
    pub lean_bin: PathBuf,
    pub leanexport_bin: PathBuf,
    pub nanoda_bin: PathBuf,
    pub con_ron_bin: PathBuf,
    pub leanchecker_paranoid_bin: PathBuf,
    pub prlimit_bin: Option<PathBuf>,
}

impl TripleKernelToolchain {
    /// Resolve all five triple-kernel binaries from explicit env vars (`VEIN_*_BIN` /
    /// `LEAN_BIN`), `PATH`, and the resolved `lean` sibling `bin/` directory.
    pub fn resolve() -> Result<Self, String> {
        let path_var = env::var("PATH").unwrap_or_default();
        let home_elan = env::var_os("HOME")
            .filter(|v| !v.is_empty())
            .map(|h| PathBuf::from(h).join(".elan").join("bin"));

        let lean_bin = resolve_tool(
            "lean",
            &["VEIN_LEAN_BIN", "LEAN_BIN"],
            &path_var,
            None,
            home_elan.as_deref(),
        )?;
        let lean_dir = lean_bin
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .map(Path::to_path_buf);

        let leanexport_bin = resolve_tool(
            "leanexport",
            &["VEIN_LEANEXPORT_BIN"],
            &path_var,
            lean_dir.as_deref(),
            None,
        )?;
        let nanoda_bin = resolve_tool(
            "nanoda_bin",
            &["VEIN_NANODA_BIN"],
            &path_var,
            lean_dir.as_deref(),
            None,
        )?;
        let con_ron_bin = resolve_tool(
            "con-ron",
            &["VEIN_CON_RON_BIN"],
            &path_var,
            lean_dir.as_deref(),
            None,
        )?;
        let leanchecker_paranoid_bin = resolve_tool(
            "leanchecker-paranoid",
            &["VEIN_LEANCHECKER_PARANOID_BIN"],
            &path_var,
            lean_dir.as_deref(),
            None,
        )?;
        let prlimit_bin = find_in_path("prlimit", &path_var);

        Ok(Self {
            lean_bin,
            leanexport_bin,
            nanoda_bin,
            con_ron_bin,
            leanchecker_paranoid_bin,
            prlimit_bin,
        })
    }

    fn path_with_lean_dir(&self) -> String {
        let existing = env::var("PATH").unwrap_or_default();
        let mut dirs: Vec<PathBuf> = Vec::new();
        if let Some(parent) = self.lean_bin.parent().filter(|p| !p.as_os_str().is_empty()) {
            dirs.push(parent.to_path_buf());
        }
        for d in env::split_paths(&existing) {
            if !dirs.contains(&d) {
                dirs.push(d);
            }
        }
        env::join_paths(&dirs)
            .map(|os| os.to_string_lossy().into_owned())
            .unwrap_or(existing)
    }
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn find_in_path(name: &str, path_var: &str) -> Option<PathBuf> {
    for dir in env::split_paths(path_var) {
        let candidate = dir.join(name);
        if is_executable_file(&candidate) {
            return Some(candidate);
        }
    }
    None
}

fn resolve_tool(
    tool_name: &str,
    env_keys: &[&str],
    path_var: &str,
    sibling_dir: Option<&Path>,
    extra_dir: Option<&Path>,
) -> Result<PathBuf, String> {
    for key in env_keys {
        if let Some(val) = env::var_os(key).filter(|v| !v.is_empty()) {
            let p = PathBuf::from(&val);
            if is_executable_file(&p) {
                return Ok(p);
            }
            if let Some(found) = find_in_path(&val.to_string_lossy(), path_var) {
                return Ok(found);
            }
            return Err(format!(
                "triple-kernel tool override `{key}={}` is not an executable file",
                p.display()
            ));
        }
    }
    if let Some(found) = find_in_path(tool_name, path_var) {
        return Ok(found);
    }
    if let Some(dir) = sibling_dir {
        let candidate = dir.join(tool_name);
        if is_executable_file(&candidate) {
            return Ok(candidate);
        }
    }
    if let Some(dir) = extra_dir {
        let candidate = dir.join(tool_name);
        if is_executable_file(&candidate) {
            return Ok(candidate);
        }
    }
    Err(format!(
        "triple-kernel verification requires `{tool_name}` on PATH (or set {})",
        env_keys.join(" / ")
    ))
}

/// Verify a list of `(root_dir, lean_file)` pairs using the full Lean 4.35 triple-kernel
/// pipeline in an isolated temporary `.olean` directory (leaving zero `.olean`s in repo).
pub fn verify_lean_files_triple_kernel(
    targets: &[(PathBuf, PathBuf)],
    policy: &TripleKernelPolicy,
) -> Result<TripleKernelReport, String> {
    if targets.is_empty() {
        return Err("triple-kernel verification received zero `.lean` files".to_owned());
    }
    let toolchain = TripleKernelToolchain::resolve()?;
    let mut modules = Vec::with_capacity(targets.len());
    for (root_dir, lean_file) in targets {
        modules.push(verify_single_lean_file(
            root_dir,
            lean_file,
            policy,
            &toolchain,
        ));
    }
    Ok(TripleKernelReport::from_modules(modules))
}

/// Verify one Lean file and return `Ok(module_report)` on full triple-kernel acceptance
/// or `Err(message)` on any elaboration, axiom, export, or kernel failure.
pub fn verify_one_lean_file_strict(
    root_dir: &Path,
    lean_file: &Path,
    policy: &TripleKernelPolicy,
) -> Result<TripleKernelModuleReport, String> {
    let toolchain = TripleKernelToolchain::resolve()?;
    let report = verify_single_lean_file(root_dir, lean_file, policy, &toolchain);
    if report.passed {
        Ok(report)
    } else {
        Err(report
            .error
            .unwrap_or_else(|| format!("triple-kernel verification failed for {}", lean_file.display())))
    }
}

fn verify_single_lean_file(
    root_dir: &Path,
    lean_file: &Path,
    policy: &TripleKernelPolicy,
    toolchain: &TripleKernelToolchain,
) -> TripleKernelModuleReport {
    let source_path = lean_file.to_string_lossy().into_owned();
    let module_name = derive_module_name(root_dir, lean_file);
    let fail = |msg: String, checked: Vec<String>, axioms: BTreeSet<String>| {
        TripleKernelModuleReport {
            module_name: module_name.clone(),
            source_path: source_path.clone(),
            checked_declarations: checked,
            axioms,
            nanoda_declarations_checked: 0,
            nanoda_stack_size_bytes: policy.nanoda_stack_bytes,
            con_ron_declarations_checked: 0,
            leanchecker_paranoid_passed: false,
            trust_model: TRIPLE_KERNEL_TRUST_MODEL.to_owned(),
            passed: false,
            error: Some(msg),
        }
    };

    let source = match fs::read_to_string(lean_file) {
        Ok(s) => s,
        Err(e) => {
            return fail(
                format!("failed to read Lean file {}: {e}", lean_file.display()),
                Vec::new(),
                BTreeSet::new(),
            );
        }
    };

    let roots = extract_lean_export_roots(&source);
    if roots.is_empty() {
        return fail(
            format!(
                "{}: no exportable non-private Lean declarations found for triple-kernel verification",
                lean_file.display()
            ),
            Vec::new(),
            BTreeSet::new(),
        );
    }

    let tmp = match IsolatedTempDir::new("mod") {
        Ok(t) => t,
        Err(e) => return fail(e, roots, BTreeSet::new()),
    };
    let olean_dir = tmp.path().join("oleans");
    if let Err(e) = fs::create_dir_all(&olean_dir) {
        return fail(
            format!("failed to create isolated olean dir: {e}"),
            roots,
            BTreeSet::new(),
        );
    }

    let lean_path_env = build_lean_path(&olean_dir);
    let tool_path_env = toolchain.path_with_lean_dir();

    // Compile local imported `.lean` modules topologically into `olean_dir` first.
    if let Err(e) = compile_local_deps_into_temp(
        root_dir,
        lean_file,
        &olean_dir,
        &lean_path_env,
        &tool_path_env,
        toolchain,
    ) {
        return fail(e, roots, BTreeSet::new());
    }

    // Compile the target `.lean` file into `olean_dir` (NEVER into the source directory!).
    let olean_out = module_olean_path(&olean_dir, &module_name);
    if let Some(parent) = olean_out.parent()
        && let Err(e) = fs::create_dir_all(parent)
    {
        return fail(
            format!("failed to create olean parent dir: {e}"),
            roots,
            BTreeSet::new(),
        );
    }
    let effective_root = effective_lean_root(root_dir, lean_file);
    let elab_out = Command::new(&toolchain.lean_bin)
        .arg("-R")
        .arg(&effective_root)
        .arg("-o")
        .arg(&olean_out)
        .arg(lean_file)
        .env("LEAN_PATH", &lean_path_env)
        .env("PATH", &tool_path_env)
        .output();
    let elab_out = match elab_out {
        Ok(o) => o,
        Err(e) => {
            return fail(
                format!("failed to spawn `{}`: {e}", toolchain.lean_bin.display()),
                roots,
                BTreeSet::new(),
            );
        }
    };
    let elab_stdout = String::from_utf8_lossy(&elab_out.stdout);
    let elab_stderr = String::from_utf8_lossy(&elab_out.stderr);
    if !elab_out.status.success() {
        return fail(
            format!(
                "Lean elaboration failed (exit {}):\n{}{}",
                elab_out.status,
                truncate_diag(&elab_stdout),
                truncate_diag(&elab_stderr)
            ),
            roots,
            BTreeSet::new(),
        );
    }
    if elab_stdout.contains("uses 'sorry'") || elab_stderr.contains("uses 'sorry'") {
        return fail(
            format!(
                "Lean elaboration reported `sorry` usage in {}:\n{}{}",
                lean_file.display(),
                truncate_diag(&elab_stdout),
                truncate_diag(&elab_stderr)
            ),
            roots,
            BTreeSet::from(["sorryAx".to_owned()]),
        );
    }

    // Step 2: `#print axioms` strict subset check (`⊆ ["propext", "Classical.choice", "Quot.sound"]`).
    let probe_src = render_print_axioms_probe(&module_name, &roots);
    let probe_path = tmp.path().join("PrintAxiomsProbe.lean");
    if let Err(e) = fs::write(&probe_path, &probe_src) {
        return fail(
            format!("failed to write #print axioms probe: {e}"),
            roots,
            BTreeSet::new(),
        );
    }
    let probe_out = Command::new(&toolchain.lean_bin)
        .arg(&probe_path)
        .env("LEAN_PATH", &lean_path_env)
        .env("PATH", &tool_path_env)
        .output();
    let probe_out = match probe_out {
        Ok(o) => o,
        Err(e) => {
            return fail(
                format!("failed to run #print axioms probe: {e}"),
                roots,
                BTreeSet::new(),
            );
        }
    };
    let probe_stdout = String::from_utf8_lossy(&probe_out.stdout);
    let probe_stderr = String::from_utf8_lossy(&probe_out.stderr);
    if !probe_out.status.success() {
        return fail(
            format!(
                "`#print axioms` probe failed (exit {}):\n{}{}",
                probe_out.status,
                truncate_diag(&probe_stdout),
                truncate_diag(&probe_stderr)
            ),
            roots,
            BTreeSet::new(),
        );
    }
    let mut all_axioms: BTreeSet<String> = BTreeSet::new();
    match parse_print_axioms_output(&probe_stdout, &roots) {
        Ok(map) => {
            for set in map.values() {
                all_axioms.extend(set.iter().cloned());
            }
        }
        Err(e) => return fail(e, roots, all_axioms),
    }
    if let Err(e) = validate_permitted_axioms(&all_axioms, policy) {
        return fail(e, roots, all_axioms);
    }

    // Step 3: `leanexport <Mod> -- <roots...>` to isolated NDJSON file.
    let mut exp_cmd = Command::new(&toolchain.leanexport_bin);
    exp_cmd
        .arg(&module_name)
        .arg("--")
        .args(&roots)
        .env("LEAN_PATH", &lean_path_env)
        .env("PATH", &tool_path_env);
    let exp_out = match exp_cmd.output() {
        Ok(o) => o,
        Err(e) => {
            return fail(
                format!("failed to spawn `{}`: {e}", toolchain.leanexport_bin.display()),
                roots,
                all_axioms,
            );
        }
    };
    if !exp_out.status.success() {
        let stderr = String::from_utf8_lossy(&exp_out.stderr);
        let stdout = String::from_utf8_lossy(&exp_out.stdout);
        return fail(
            format!(
                "leanexport failed (exit {}):\n{}{}",
                exp_out.status,
                truncate_diag(&stderr),
                truncate_diag(&stdout)
            ),
            roots,
            all_axioms,
        );
    }
    let ndjson_str = String::from_utf8_lossy(&exp_out.stdout);
    match scan_ndjson_export_axioms(&ndjson_str) {
        Ok(ndjson_axioms) => {
            all_axioms.extend(ndjson_axioms);
        }
        Err(e) => return fail(e, roots, all_axioms),
    }
    if let Err(e) = validate_permitted_axioms(&all_axioms, policy) {
        return fail(e, roots, all_axioms);
    }

    let ndjson_path = tmp.path().join("export.ndjson");
    if let Err(e) = fs::write(&ndjson_path, &exp_out.stdout) {
        return fail(
            format!("failed to write leanexport NDJSON: {e}"),
            roots,
            all_axioms,
        );
    }

    // Step 4: Write strict 8 MiB `nanoda_bin` JSON configuration.
    let nanoda_cfg_path = tmp.path().join("nanoda_8mb.json");
    let nanoda_cfg = match render_nanoda_config_json(&ndjson_path.to_string_lossy(), policy) {
        Ok(s) => s,
        Err(e) => return fail(e, roots, all_axioms),
    };
    if let Err(e) = fs::write(&nanoda_cfg_path, nanoda_cfg) {
        return fail(
            format!("failed to write nanoda_bin config: {e}"),
            roots,
            all_axioms,
        );
    }

    // Step 5: Parallel replay across all three independent kernels.
    let jobs_arg = format!("--jobs={}", policy.con_ron_jobs);
    let (nan_res, cr_res, par_res) = std::thread::scope(|scope| {
        let nan_handle = scope.spawn(|| -> Result<usize, String> {
            let mut cmd = if let Some(prlimit) = &toolchain.prlimit_bin {
                let mut c = Command::new(prlimit);
                c.arg(format!("--stack={TRIPLE_KERNEL_NANODA_STACK_BYTES}"))
                    .arg("--")
                    .arg(&toolchain.nanoda_bin)
                    .arg(&nanoda_cfg_path);
                c
            } else {
                let mut c = Command::new(&toolchain.nanoda_bin);
                c.arg(&nanoda_cfg_path);
                c
            };
            let out = cmd.output().map_err(|e| {
                format!("failed to spawn `{}`: {e}", toolchain.nanoda_bin.display())
            })?;
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            if !out.status.success() {
                return Err(format!(
                    "nanoda_bin (strict 8 MiB stack) rejected `{module_name}` (exit {}):\n{}{}",
                    out.status,
                    truncate_diag(&stdout),
                    truncate_diag(&stderr)
                ));
            }
            parse_nanoda_checked_count(&stdout)
        });

        let cr_handle = scope.spawn(|| -> Result<usize, String> {
            let out = Command::new(&toolchain.con_ron_bin)
                .args(["--verified", jobs_arg.as_str()])
                .arg(&ndjson_path)
                .output()
                .map_err(|e| {
                    format!("failed to spawn `{}`: {e}", toolchain.con_ron_bin.display())
                })?;
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            if !out.status.success() {
                return Err(format!(
                    "con-ron --verified rejected `{module_name}` (exit {}):\n{}{}",
                    out.status,
                    truncate_diag(&stdout),
                    truncate_diag(&stderr)
                ));
            }
            parse_con_ron_verified_count(&stdout, &stderr)
        });

        let par_handle = scope.spawn(|| -> Result<(), String> {
            let out = Command::new(&toolchain.leanchecker_paranoid_bin)
                .args(["--fresh", "--from-export", "--verbose"])
                .arg(&ndjson_path)
                .env("PATH", &tool_path_env)
                .output()
                .map_err(|e| {
                    format!(
                        "failed to spawn `{}`: {e}",
                        toolchain.leanchecker_paranoid_bin.display()
                    )
                })?;
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            if !out.status.success() {
                return Err(format!(
                    "leanchecker-paranoid --fresh rejected `{module_name}` (exit {}):\n{}{}",
                    out.status,
                    truncate_diag(&stdout),
                    truncate_diag(&stderr)
                ));
            }
            validate_paranoid_output(&stdout, &stderr)
        });

        let nan_joined = nan_handle
            .join()
            .unwrap_or_else(|_| Err("nanoda_bin thread panicked".to_owned()));
        let cr_joined = cr_handle
            .join()
            .unwrap_or_else(|_| Err("con-ron thread panicked".to_owned()));
        let par_joined = par_handle
            .join()
            .unwrap_or_else(|_| Err("leanchecker-paranoid thread panicked".to_owned()));
        (nan_joined, cr_joined, par_joined)
    });

    // Strict deterministic error precedence: nanoda_bin -> con-ron -> leanchecker-paranoid.
    let nanoda_checked = match nan_res {
        Ok(n) => n,
        Err(e) => return fail(e, roots, all_axioms),
    };
    let con_ron_checked = match cr_res {
        Ok(n) => n,
        Err(e) => return fail(e, roots, all_axioms),
    };
    if let Err(e) = par_res {
        return fail(e, roots, all_axioms);
    }

    TripleKernelModuleReport {
        module_name,
        source_path,
        checked_declarations: roots,
        axioms: all_axioms,
        nanoda_declarations_checked: nanoda_checked,
        nanoda_stack_size_bytes: policy.nanoda_stack_bytes,
        con_ron_declarations_checked: con_ron_checked,
        leanchecker_paranoid_passed: true,
        trust_model: TRIPLE_KERNEL_TRUST_MODEL.to_owned(),
        passed: true,
        error: None,
    }
}

fn effective_lean_root(root_dir: &Path, lean_file: &Path) -> PathBuf {
    let canon_root = canonical_or_self(root_dir);
    let canon_file = canonical_or_self(lean_file);
    if canon_file.starts_with(&canon_root) {
        canon_root
    } else {
        canon_file
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or(canon_root)
    }
}

fn derive_module_name(root_dir: &Path, lean_file: &Path) -> String {
    let eff_root = effective_lean_root(root_dir, lean_file);
    let canon_file = canonical_or_self(lean_file);
    let rel = canon_file
        .strip_prefix(&eff_root)
        .unwrap_or(lean_file)
        .with_extension("");
    let parts: Vec<String> = rel
        .components()
        .filter_map(|c| c.as_os_str().to_str().map(str::to_owned))
        .filter(|s| !s.is_empty())
        .collect();
    if parts.is_empty() {
        lean_file
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("Main")
            .to_owned()
    } else {
        parts.join(".")
    }
}

fn module_olean_path(olean_dir: &Path, module_name: &str) -> PathBuf {
    let mut p = olean_dir.to_path_buf();
    let parts: Vec<&str> = module_name.split('.').collect();
    for (idx, part) in parts.iter().enumerate() {
        if idx + 1 == parts.len() {
            p.push(format!("{part}.olean"));
        } else {
            p.push(part);
        }
    }
    p
}

fn build_lean_path(olean_dir: &Path) -> String {
    let mut entries = vec![olean_dir.to_path_buf()];
    if let Ok(existing) = env::var("LEAN_PATH") {
        for d in env::split_paths(&existing) {
            if !d.as_os_str().is_empty() && !entries.contains(&d) {
                entries.push(d);
            }
        }
    }
    env::join_paths(&entries)
        .map(|os| os.to_string_lossy().into_owned())
        .unwrap_or_else(|_| olean_dir.to_string_lossy().into_owned())
}

fn compile_local_deps_into_temp(
    root_dir: &Path,
    lean_file: &Path,
    olean_dir: &Path,
    lean_path_env: &str,
    tool_path_env: &str,
    toolchain: &TripleKernelToolchain,
) -> Result<(), String> {
    let eff_root = effective_lean_root(root_dir, lean_file);
    let mut visiting = BTreeSet::new();
    let mut visited = BTreeSet::new();
    let mut ordered: Vec<(PathBuf, PathBuf, String)> = Vec::new();
    let target_canon = canonical_or_self(lean_file);

    fn visit(
        eff_root: &Path,
        cur_file: &Path,
        target_canon: &Path,
        visiting: &mut BTreeSet<PathBuf>,
        visited: &mut BTreeSet<PathBuf>,
        ordered: &mut Vec<(PathBuf, PathBuf, String)>,
    ) {
        let key = canonical_or_self(cur_file);
        if visited.contains(&key) || !visiting.insert(key.clone()) {
            return;
        }
        if let Ok(src) = fs::read_to_string(cur_file) {
            for imp in parse_imports(&src) {
                if let Some((dep_root, dep_file)) = resolve_local_import(eff_root, &imp) {
                    visit(
                        &dep_root,
                        &dep_file,
                        target_canon,
                        visiting,
                        visited,
                        ordered,
                    );
                }
            }
        }
        visiting.remove(&key);
        visited.insert(key.clone());
        if key != target_canon {
            let mod_name = derive_module_name(eff_root, cur_file);
            ordered.push((eff_root.to_path_buf(), cur_file.to_path_buf(), mod_name));
        }
    }

    visit(
        &eff_root,
        lean_file,
        &target_canon,
        &mut visiting,
        &mut visited,
        &mut ordered,
    );

    for (dep_root, dep_file, mod_name) in ordered {
        let out_olean = module_olean_path(olean_dir, &mod_name);
        if let Some(parent) = out_olean.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create dep olean dir: {e}"))?;
        }
        let out = Command::new(&toolchain.lean_bin)
            .arg("-R")
            .arg(&dep_root)
            .arg("-o")
            .arg(&out_olean)
            .arg(&dep_file)
            .env("LEAN_PATH", lean_path_env)
            .env("PATH", tool_path_env)
            .output()
            .map_err(|e| format!("failed to compile local Lean dep {}: {e}", dep_file.display()))?;
        if !out.status.success() {
            return Err(format!(
                "failed to compile local Lean dependency `{mod_name}` (exit {}):\n{}{}",
                out.status,
                truncate_diag(&String::from_utf8_lossy(&out.stdout)),
                truncate_diag(&String::from_utf8_lossy(&out.stderr))
            ));
        }
    }
    Ok(())
}

fn parse_imports(src: &str) -> Vec<String> {
    let mut mods = Vec::new();
    for raw_line in src.lines() {
        let line = raw_line.split("--").next().unwrap_or("").trim();
        if line.is_empty() || line == "prelude" || line == "module" {
            continue;
        }
        let mut parts = line.split_whitespace();
        let first = parts.next();
        let kw = match first {
            Some("public" | "private" | "meta") => parts.next(),
            other => other,
        };
        if kw != Some("import") {
            break;
        }
        for tok in parts {
            if matches!(tok, "all" | "meta" | "private" | "public") {
                continue;
            }
            if !tok.is_empty()
                && tok
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-'))
            {
                mods.push(tok.to_owned());
            }
        }
    }
    mods
}

fn resolve_local_import(root_dir: &Path, mod_name: &str) -> Option<(PathBuf, PathBuf)> {
    let parts: Vec<&str> = mod_name.split('.').collect();
    if parts.is_empty()
        || parts
            .iter()
            .any(|p| p.is_empty() || *p == "." || *p == "..")
    {
        return None;
    }
    let mut rel = PathBuf::new();
    for (idx, part) in parts.iter().enumerate() {
        if idx + 1 == parts.len() {
            rel.push(format!("{part}.lean"));
        } else {
            rel.push(part);
        }
    }
    for base in [
        root_dir.to_path_buf(),
        root_dir.join("lean"),
        root_dir.join("src"),
    ] {
        let cand = base.join(&rel);
        if cand.is_file() {
            return Some((base, cand));
        }
    }
    None
}

fn truncate_diag(s: &str) -> String {
    let lines: Vec<&str> = s.lines().take(12).collect();
    if lines.is_empty() {
        String::new()
    } else {
        format!("{}\n", lines.join("\n"))
    }
}
