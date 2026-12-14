//! End-to-end Wave 16 Lean 4 Polymorphic & Higher-Order Operator Anti-Unification tests,
//! kernel-verified against real Lean 4.36.0 & Lake 5.0.0 (`--verify-lake`).

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vein-w16-lean-poly-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn put(&self, rel: &str, body: &str) -> PathBuf {
        let p = self.0.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(&p, body).unwrap();
        p
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn lake_available() -> bool {
    let on_path = Command::new("lake")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if on_path {
        return true;
    }
    std::env::var_os("HOME")
        .filter(|v| !v.is_empty())
        .map(|h| PathBuf::from(h).join(".elan/bin/lake"))
        .is_some_and(|p| p.is_file())
}

fn exec_vein(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_vein"))
        .arg("--no-cache")
        .args(args)
        .output()
        .unwrap()
}

fn parse_stdout_json(out: &std::process::Output) -> Value {
    assert!(
        out.status.success(),
        "vein failed (status={}):\nstdout: {}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    serde_json::from_slice(&out.stdout).expect("valid JSON stdout")
}

fn assert_no_unsound_tokens(src: &str, label: &str) {
    for line in src.lines() {
        let code = line.split("--").next().unwrap_or("");
        for word in code.split(|c: char| !c.is_alphanumeric() && c != '_') {
            assert!(
                !matches!(word, "sorry" | "admit" | "axiom"),
                "unsound token `{word}` found in `{label}`:\n{src}"
            );
        }
    }
}

const DEMO_LAKEFILE: &str = concat!(
    "name = \"vein_poly_demo\"\n",
    "version = \"0.1.0\"\n",
    "defaultTargets = [\"Demo\"]\n\n",
    "[[lean_lib]]\n",
    "name = \"Demo\"\n",
    "srcDir = \"lean\"\n",
);

#[test]
fn cross_file_list_nat_vs_string_poly_anti_unify_lake_verified_and_pass2_fixpoint() {
    assert!(
        lake_available(),
        "Lean 4 / Lake toolchain required for Wave 16 live verification"
    );

    let root = ScratchDir::new("list-nat-str");
    root.put("lakefile.toml", DEMO_LAKEFILE);
    root.put("lean/Demo.lean", "import Demo.ModA\nimport Demo.ModB\n");
    root.put(
        "lean/Demo/ModA.lean",
        concat!(
            "theorem len_append_nat (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length := by\n",
            "  simp\n\n",
            "theorem rev_rev_nat (xs : List Nat) : xs.reverse.reverse = xs := by\n",
            "  simp\n",
        ),
    );
    root.put(
        "lean/Demo/ModB.lean",
        concat!(
            "theorem len_append_str (as bs : List String) : (as ++ bs).length = as.length + bs.length := by\n",
            "  simp\n\n",
            "theorem rev_rev_str (ys : List String) : ys.reverse.reverse = ys := by\n",
            "  simp\n",
        ),
    );

    let repo_arg = root.0.to_str().unwrap();

    // Pass 1: polymorphic anti-unification + real `lake build` verification (`--verify-lake`).
    let pass1 = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "6",
        "--extract-lean",
        "lean/Demo/Shared.lean",
        "--parameterize",
        "--apply",
        "--verify-lake",
        repo_arg,
    ]));

    let actions1 = pass1["plan"]["actions"].as_array().unwrap();
    assert_eq!(actions1.len(), 1, "{pass1}");
    assert_eq!(actions1[0]["kind"], "lean-parameterized-extract");
    assert_eq!(pass1["outcomes"][0]["status"], "applied", "{pass1}");
    assert_eq!(pass1["outcomes"][0]["verified"], true, "{pass1}");

    let shared_after_1 = fs::read_to_string(root.0.join("lean/Demo/Shared.lean")).unwrap();
    assert_no_unsound_tokens(&shared_after_1, "lean/Demo/Shared.lean");
    assert!(
        shared_after_1.contains(
            "theorem len_append_nat_gen (α0 : Type) (xs ys : List α0) : (xs ++ ys).length = xs.length + ys.length := by"
        ),
        "{shared_after_1}"
    );
    assert!(
        shared_after_1.contains(
            "theorem rev_rev_nat_gen (α0 : Type) (xs : List α0) : xs.reverse.reverse = xs := by"
        ),
        "{shared_after_1}"
    );

    let mod_a_after_1 = fs::read_to_string(root.0.join("lean/Demo/ModA.lean")).unwrap();
    assert!(
        mod_a_after_1.starts_with("import Demo.Shared\n"),
        "{mod_a_after_1}"
    );
    assert!(
        mod_a_after_1.contains(":= VeinShared.len_append_nat_gen Nat xs ys"),
        "{mod_a_after_1}"
    );
    assert!(
        mod_a_after_1.contains(":= VeinShared.rev_rev_nat_gen Nat xs"),
        "{mod_a_after_1}"
    );

    let mod_b_after_1 = fs::read_to_string(root.0.join("lean/Demo/ModB.lean")).unwrap();
    assert!(
        mod_b_after_1.starts_with("import Demo.Shared\n"),
        "{mod_b_after_1}"
    );
    assert!(
        mod_b_after_1.contains(":= VeinShared.len_append_nat_gen String as bs"),
        "{mod_b_after_1}"
    );
    assert!(
        mod_b_after_1.contains(":= VeinShared.rev_rev_nat_gen String ys"),
        "{mod_b_after_1}"
    );

    // Pass 2: strict 0-action fixpoint (no wrapper stacking, no spurious manual plans).
    let pass2 = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "6",
        "--extract-lean",
        "lean/Demo/Shared.lean",
        "--parameterize",
        "--apply",
        "--verify-lake",
        repo_arg,
    ]));
    assert!(
        pass2["plan"]["actions"].as_array().unwrap().is_empty(),
        "Pass 2 must emit 0 actions: {pass2}"
    );
    assert!(
        pass2["plan"]["manual_plans"].as_array().unwrap().is_empty(),
        "Pass 2 must emit 0 manual plans: {pass2}"
    );
    assert_eq!(
        fs::read_to_string(root.0.join("lean/Demo/Shared.lean")).unwrap(),
        shared_after_1
    );
    assert_eq!(
        fs::read_to_string(root.0.join("lean/Demo/ModA.lean")).unwrap(),
        mod_a_after_1
    );
    assert_eq!(
        fs::read_to_string(root.0.join("lean/Demo/ModB.lean")).unwrap(),
        mod_b_after_1
    );
}

#[test]
fn option_nat_vs_bool_and_third_file_option_string_reuses_existing_shared_without_gen_2() {
    assert!(
        lake_available(),
        "Lean 4 / Lake toolchain required for Wave 16 live verification"
    );

    let root = ScratchDir::new("option-3rd-file");
    root.put("lakefile.toml", DEMO_LAKEFILE);
    root.put(
        "lean/Demo.lean",
        "import Demo.OptNat\nimport Demo.OptBool\n",
    );
    root.put(
        "lean/Demo/OptNat.lean",
        concat!(
            "theorem opt_map_id_nat (o : Option Nat) : o.map id = o := by\n",
            "  cases o <;> rfl\n",
        ),
    );
    root.put(
        "lean/Demo/OptBool.lean",
        concat!(
            "theorem opt_map_id_bool (x : Option Bool) : x.map id = x := by\n",
            "  cases x <;> rfl\n",
        ),
    );

    let repo_arg = root.0.to_str().unwrap();

    // Pass 1: extract Option Nat vs Option Bool into polymorphic `VeinShared.opt_map_id_nat_gen`.
    let pass1 = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "6",
        "--extract-lean",
        "lean/Demo/Shared.lean",
        "--parameterize",
        "--apply",
        "--verify-lake",
        repo_arg,
    ]));
    assert_eq!(
        pass1["plan"]["actions"].as_array().unwrap().len(),
        1,
        "{pass1}"
    );
    assert_eq!(pass1["outcomes"][0]["status"], "applied", "{pass1}");
    assert_eq!(pass1["outcomes"][0]["verified"], true, "{pass1}");

    let shared_after_1 = fs::read_to_string(root.0.join("lean/Demo/Shared.lean")).unwrap();
    assert_no_unsound_tokens(&shared_after_1, "lean/Demo/Shared.lean");
    // `Demo/OptBool.lean` sorts before `Demo/OptNat.lean`, so `opt_map_id_bool_gen` is canonical.
    assert!(
        shared_after_1.contains(
            "theorem opt_map_id_bool_gen (α0 : Type) (x : Option α0) : x.map id = x := by"
        ),
        "{shared_after_1}"
    );

    // Add a 3rd file (`Option String`) and re-run: MUST reuse `VeinShared.opt_map_id_bool_gen`
    // without touching `Shared.lean` or minting `_gen_2`.
    root.put(
        "lean/Demo.lean",
        "import Demo.OptNat\nimport Demo.OptBool\nimport Demo.OptStr\n",
    );
    root.put(
        "lean/Demo/OptStr.lean",
        concat!(
            "theorem opt_map_id_str (opt : Option String) : opt.map id = opt := by\n",
            "  cases opt <;> rfl\n",
        ),
    );

    let pass2 = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "6",
        "--extract-lean",
        "lean/Demo/Shared.lean",
        "--parameterize",
        "--apply",
        "--verify-lake",
        repo_arg,
    ]));
    assert_eq!(
        pass2["plan"]["actions"].as_array().unwrap().len(),
        1,
        "{pass2}"
    );
    assert_eq!(pass2["outcomes"][0]["status"], "applied", "{pass2}");
    assert_eq!(pass2["outcomes"][0]["verified"], true, "{pass2}");

    let shared_after_2 = fs::read_to_string(root.0.join("lean/Demo/Shared.lean")).unwrap();
    assert_eq!(
        shared_after_2, shared_after_1,
        "3rd-file reuse must leave Shared.lean byte-for-byte unchanged"
    );
    assert!(!shared_after_2.contains("_gen_2"), "{shared_after_2}");

    let opt_str_after = fs::read_to_string(root.0.join("lean/Demo/OptStr.lean")).unwrap();
    assert!(
        opt_str_after.starts_with("import Demo.Shared\n"),
        "{opt_str_after}"
    );
    assert!(
        opt_str_after.contains(":= VeinShared.opt_map_id_bool_gen String opt"),
        "{opt_str_after}"
    );

    // Pass 3: strict 0-action fixpoint across all 3 files.
    let pass3 = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "6",
        "--extract-lean",
        "lean/Demo/Shared.lean",
        "--parameterize",
        "--apply",
        "--verify-lake",
        repo_arg,
    ]));
    assert!(
        pass3["plan"]["actions"].as_array().unwrap().is_empty(),
        "Pass 3 must emit 0 actions: {pass3}"
    );
    assert!(
        pass3["plan"]["manual_plans"].as_array().unwrap().is_empty(),
        "Pass 3 must emit 0 manual plans: {pass3}"
    );
}

#[test]
fn same_file_polymorphic_def_theorem_and_higher_order_op_lake_verified_and_fixpoint() {
    assert!(
        lake_available(),
        "Lean 4 / Lake toolchain required for Wave 16 live verification"
    );

    let root = ScratchDir::new("same-file-poly-op");
    root.put("lakefile.toml", DEMO_LAKEFILE);
    root.put("lean/Demo.lean", "import Demo.Poly\n");
    root.put(
        "lean/Demo/Poly.lean",
        concat!(
            "def reverseTwiceNat (xs : List Nat) : List Nat :=\n",
            "  xs.reverse.reverse\n\n",
            "def reverseTwiceStr (ys : List String) : List String :=\n",
            "  ys.reverse.reverse\n\n",
            "theorem eq_symm_nat (x y : Nat) (h : x = y) : y = x := by\n",
            "  exact h.symm\n\n",
            "theorem eq_symm_str (a b : String) (k : a = b) : b = a := by\n",
            "  exact k.symm\n\n",
            "def takeTwoNat (xs : List Nat) : List Nat :=\n",
            "  (xs.take 2).reverse\n\n",
            "def takeFiveStr (ys : List String) : List String :=\n",
            "  (ys.take 5).reverse\n\n",
            "def foldMin (xs : List Nat) (init : Nat) : Nat :=\n",
            "  xs.foldl Nat.min init\n\n",
            "def foldMax (ys : List Nat) (acc : Nat) : Nat :=\n",
            "  ys.foldl Nat.max acc\n",
        ),
    );

    let repo_arg = root.0.to_str().unwrap();

    // Pass 1: same-file polymorphic defs, polymorphic theorem, combined type+literal, and op hole.
    let pass1 = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "6",
        "--extract-lean",
        "lean/Demo/Shared.lean",
        "--parameterize",
        "--apply",
        "--verify-lake",
        repo_arg,
    ]));
    assert_eq!(
        pass1["plan"]["actions"].as_array().unwrap().len(),
        1,
        "{pass1}"
    );
    assert_eq!(pass1["outcomes"][0]["status"], "applied", "{pass1}");
    assert_eq!(pass1["outcomes"][0]["verified"], true, "{pass1}");

    let shared = fs::read_to_string(root.0.join("lean/Demo/Shared.lean")).unwrap();
    assert_no_unsound_tokens(&shared, "lean/Demo/Shared.lean");
    assert!(
        shared.contains("def reverseTwiceNat_gen (α0 : Type) (xs : List α0) : List α0 :="),
        "{shared}"
    );
    assert!(
        shared.contains("theorem eq_symm_nat_gen (α0 : Type) (x y : α0) (h : x = y) : y = x := by"),
        "{shared}"
    );
    assert!(
        shared.contains("def takeTwoNat_gen (α0 : Type) (p0 : Nat) (xs : List α0) : List α0 :="),
        "{shared}"
    );
    assert!(
        shared.contains(
            "def foldMin_gen (op0 : Nat → Nat → Nat) (xs : List Nat) (init : Nat) : Nat :="
        ),
        "{shared}"
    );

    let poly = fs::read_to_string(root.0.join("lean/Demo/Poly.lean")).unwrap();
    assert!(poly.starts_with("import Demo.Shared\n"), "{poly}");
    assert!(
        poly.contains(":= VeinShared.reverseTwiceNat_gen Nat xs"),
        "{poly}"
    );
    assert!(
        poly.contains(":= VeinShared.reverseTwiceNat_gen String ys"),
        "{poly}"
    );
    assert!(
        poly.contains(":= VeinShared.eq_symm_nat_gen Nat x y h"),
        "{poly}"
    );
    assert!(
        poly.contains(":= VeinShared.eq_symm_nat_gen String a b k"),
        "{poly}"
    );
    assert!(
        poly.contains(":= VeinShared.takeTwoNat_gen Nat 2 xs"),
        "{poly}"
    );
    assert!(
        poly.contains(":= VeinShared.takeTwoNat_gen String 5 ys"),
        "{poly}"
    );
    assert!(
        poly.contains(":= VeinShared.foldMin_gen Nat.min xs init"),
        "{poly}"
    );
    assert!(
        poly.contains(":= VeinShared.foldMin_gen Nat.max ys acc"),
        "{poly}"
    );

    // Pass 2: strict 0-action fixpoint.
    let pass2 = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "6",
        "--extract-lean",
        "lean/Demo/Shared.lean",
        "--parameterize",
        "--apply",
        "--verify-lake",
        repo_arg,
    ]));
    assert!(
        pass2["plan"]["actions"].as_array().unwrap().is_empty(),
        "Pass 2 must emit 0 actions: {pass2}"
    );
    assert!(
        pass2["plan"]["manual_plans"].as_array().unwrap().is_empty(),
        "Pass 2 must emit 0 manual plans: {pass2}"
    );
}

#[test]
fn fail_closed_rejects_non_generalizable_type_holes_and_import_cycles() {
    let root = ScratchDir::new("fail-closed");
    let bad_a = concat!(
        "theorem omega_nat (n : Nat) : n + 0 = n := by\n",
        "  omega\n\n",
        "theorem decide_nat (x : Nat) : x = x := by\n",
        "  decide\n\n",
        "def add_bare_nat (x : Nat) : Nat :=\n",
        "  x + x + x\n\n",
        "def beq_list_nat (xs ys : List Nat) : Bool :=\n",
        "  xs == ys\n",
    );
    let bad_b = concat!(
        "theorem omega_int (m : Int) : m + 0 = m := by\n",
        "  omega\n\n",
        "theorem decide_str (s : String) : s = s := by\n",
        "  decide\n\n",
        "def add_bare_int (y : Int) : Int :=\n",
        "  y + y + y\n\n",
        "def beq_list_str (as bs : List String) : Bool :=\n",
        "  as == bs\n",
    );
    root.put("lean/BadA.lean", bad_a);
    root.put("lean/BadB.lean", bad_b);

    let dry = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "6",
        "--extract-lean",
        "lean/Shared.lean",
        "--parameterize",
        root.0.to_str().unwrap(),
    ]));
    assert!(
        dry["plan"]["actions"].as_array().unwrap().is_empty(),
        "non-generalizable type holes must fail closed with 0 actions: {dry}"
    );
    let manuals = dry["plan"]["manual_plans"].as_array().unwrap();
    assert!(
        manuals.len() >= 4,
        "expected fail-closed manual plans for omega, decide, bare `+`, and `==`: {dry}"
    );
    assert_eq!(
        fs::read_to_string(root.0.join("lean/BadA.lean")).unwrap(),
        bad_a
    );
    assert_eq!(
        fs::read_to_string(root.0.join("lean/BadB.lean")).unwrap(),
        bad_b
    );

    // Import cycle rejection on polymorphic pair (`ModB` imports `ModA`).
    let cyc = ScratchDir::new("poly-cycle");
    cyc.put(
        "lean/ModA.lean",
        "theorem len_nat (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length := by\n  simp\n",
    );
    cyc.put(
        "lean/ModB.lean",
        "import ModA\ntheorem len_str (as bs : List String) : (as ++ bs).length = as.length + bs.length := by\n  simp\n",
    );
    let cyc_dry = parse_stdout_json(&exec_vein(&[
        "--json",
        "--min-tokens",
        "6",
        "--extract-lean",
        "lean/Shared.lean",
        "--parameterize",
        cyc.0.to_str().unwrap(),
    ]));
    assert!(
        cyc_dry["plan"]["actions"].as_array().unwrap().is_empty(),
        "polymorphic extraction with import cycle must fail closed: {cyc_dry}"
    );
    let cyc_manuals = cyc_dry["plan"]["manual_plans"].as_array().unwrap();
    assert!(
        cyc_manuals.iter().any(|p| {
            p["reason"]["detail"]
                .as_str()
                .is_some_and(|d| d.contains("import cycle"))
        }),
        "expected import cycle diagnostic: {cyc_dry}"
    );
}
