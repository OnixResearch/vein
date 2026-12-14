# Typed Lattice DAG: Closed-Loop Lean 4 Proof Generation, Extraction & Kernel Verification
#   schema-drift-gate -> algo-equiv-lean-synth -> lean-elab-dump -> lean-proof-extract-verify -> verified-fleet-index-publish
#
# Validate:  lattice import --check workflows/generate-lean-proofs.ncl
# Import:    lattice import workflows/generate-lean-proofs.ncl
# Run:       lattice run generate-lean-proofs --allow-local-effects \
#              --env TARGET_REPO="$HOME/git/OnixResearch/bounded-cache" \
#              --env PROOF_OUT="target/lean-proofs" \
#              --env SHARED_LEAN_MODULE="lean/VeinShared.lean" \
#              --env LEAN_MODULES="BoundedCache.Proofs" \
#              --env VEIN_BIN="vein"
let Port = (import "./shared.ncl").Port in
let Node = (import "./shared.ncl").Node in
let Edge = (import "./shared.ncl").Edge in
let EnvVar = (import "./shared.ncl").EnvVar in
let SecretEnvVar = (import "./shared.ncl").SecretEnvVar in
let NodeConfig = (import "./shared.ncl").NodeConfig in
let Meta = (import "./shared.ncl").Meta in
let Workflow = (import "./shared.ncl").Workflow in

let proof_env = [
  { key = "VEIN_BIN", value = "vein" },
  { key = "TARGET_REPO", value = "." },
  { key = "PROOF_OUT", value = "target/lean-proofs" },
  { key = "SHARED_LEAN_MODULE", value = "lean/VeinShared.lean" },
  { key = "LEAN_MODULES", value = "" },
  { key = "FAIL_ON_DRIFT", value = "1" },
] in

let shell_node = (import "./shared.ncl").shell_node
in
let chain = (import "./shared.ncl").chain in
let shell_config = (import "./shared.ncl").shell_config_with proof_env false in

let schema_drift_gate = 1 in
let algo_equiv_lean_synth = 2 in
let lean_elab_dump = 3 in
let lean_proof_extract_verify = 4 in
let verified_fleet_index_publish = 5 in

(
  {
    meta = {
      name = "generate-lean-proofs",
      description = "Closed-loop Lean 4 proof generation, elaboration, parameterized/tactic-macro extraction with zero-sorry kernel bisection rollback, and verified fleet-index publication.",
      created = "2026-12-14T01:30:00Z",
      modified = "2026-12-14T01:30:00Z",
    },
    nodes = [
      shell_node schema_drift_gate "schema-drift-gate",
      shell_node algo_equiv_lean_synth "algo-equiv-lean-synth",
      shell_node lean_elab_dump "lean-elab-dump",
      shell_node lean_proof_extract_verify "lean-proof-extract-verify",
      shell_node verified_fleet_index_publish "verified-fleet-index-publish",
    ],
    edges = [
      chain schema_drift_gate algo_equiv_lean_synth,
      chain algo_equiv_lean_synth lean_elab_dump,
      chain lean_elab_dump lean_proof_extract_verify,
      chain lean_proof_extract_verify verified_fleet_index_publish,
    ],
    configs = [
      # 1. Cross-language Rust/Verus <-> Lean schema & spec-fn drift gate.
      shell_config schema_drift_gate 600 m%"
        set -eu
        mkdir -p "$PROOF_OUT"
        if [ "${FAIL_ON_DRIFT:-1}" = "1" ]; then
          "$VEIN_BIN" --json --check-schema-drift --fail-on-schema-drift "$TARGET_REPO" > "$PROOF_OUT/schema-drift.json"
        else
          "$VEIN_BIN" --json --check-schema-drift "$TARGET_REPO" > "$PROOF_OUT/schema-drift.json"
        fi
        printf 'schema_drift=%s\n' "$PROOF_OUT/schema-drift.json"
      "%,
      # 2. Machine-generate & kernel-verify Lean 4 equivalence proofs from Rust algorithmic clones.
      shell_config algo_equiv_lean_synth 1800 m%"
        set -eu
        mkdir -p "$PROOF_OUT/equiv"
        export PATH="$HOME/.elan/bin:$PATH"
        "$VEIN_BIN" --json --find-algo-equiv --emit-lean-proofs "$PROOF_OUT/equiv" --verify-lake "$TARGET_REPO" > "$PROOF_OUT/algo-equiv.json"
        printf 'algo_equiv_proofs=%s\n' "$PROOF_OUT/equiv"
      "%,
      # 3. Emit Vein's Lean 4 elaborated-Expr dumper and dump kernel Lean.Expr JSON when Lake + LEAN_MODULES are present.
      shell_config lean_elab_dump 1800 m%"
        set -eu
        mkdir -p "$PROOF_OUT"
        export PATH="$HOME/.elan/bin:$PATH"
        DUMPER_PATH="$PROOF_OUT/vein_elab_dump.lean"
        "$VEIN_BIN" --emit-lean-dumper "$DUMPER_PATH"
        ABS_DUMPER="$(cd "$(dirname "$DUMPER_PATH")" && pwd)/$(basename "$DUMPER_PATH")"
        ABS_OUT="$(cd "$PROOF_OUT" && pwd)/lean-elab.json"
        set -f
        set -- ${LEAN_MODULES:-}
        if [ "$#" -gt 0 ] && { [ -f "$TARGET_REPO/lakefile.lean" ] || [ -f "$TARGET_REPO/lakefile.toml" ]; }; then
          (
            cd "$TARGET_REPO"
            lake env lean --run "$ABS_DUMPER" "$@"
          ) > "$ABS_OUT"
          printf 'lean_elab=%s\n' "$PROOF_OUT/lean-elab.json"
        else
          rm -f "$PROOF_OUT/lean-elab.json"
          printf 'lean_elab=skipped\n'
        fi
      "%,
      # 4. Hoist shared Lean lemmas, anti-unified theorems, and Tier-1 tactic macros with kernel bisection rollback,
      #    guarded by a .lean tree content-hash fixpoint/oscillation circuit breaker and Pass-2 idempotency check.
      shell_config lean_proof_extract_verify 1800 m%"
        set -eu
        mkdir -p "$PROOF_OUT"
        export PATH="$HOME/.elan/bin:$PATH"
        hash_stream() {
          if command -v sha256sum >/dev/null 2>&1; then
            sha256sum | awk '{print $1}'
          elif command -v b3sum >/dev/null 2>&1; then
            b3sum --no-names
          else
            shasum -a 256 | awk '{print $1}'
          fi
        }
        hash_lean_tree() {
          (
            cd "$1"
            LC_ALL=C find . \
              \( -name .git -o -name .lake -o -name target \) -prune -o \
              -type f -name '*.lean' -print \
            | LC_ALL=C sort \
            | while IFS= read -r _f; do
                printf '%s\n' "$_f"
                hash_stream < "$_f"
              done
          ) | hash_stream
        }
        HISTORY_FILE="$PROOF_OUT/fixpoint-history.txt"
        touch "$HISTORY_FILE"
        PRE_HASH="$(hash_lean_tree "$TARGET_REPO")"
        LAST_HASH="$(tail -n 1 "$HISTORY_FILE" 2>/dev/null || true)"
        if [ "$PRE_HASH" != "$LAST_HASH" ]; then
          printf '%s\n' "$PRE_HASH" >> "$HISTORY_FILE"
        fi
        "$VEIN_BIN" --json --lang lean --blocks --parameterize --extract-lean "$SHARED_LEAN_MODULE" --apply --verify-lake "$TARGET_REPO" > "$PROOF_OUT/lean-extract.json"
        POST_HASH="$(hash_lean_tree "$TARGET_REPO")"
        if [ "$POST_HASH" = "$PRE_HASH" ]; then
          printf 'lean_extract=%s fixpoint=unchanged:%s\n' "$PROOF_OUT/lean-extract.json" "$POST_HASH"
          exit 0
        fi
        if grep -Fxq "$POST_HASH" "$HISTORY_FILE"; then
          printf 'lean-proof-extract-verify: fixpoint circuit breaker tripped (oscillating .lean tree hash %s already recorded in %s)\n' "$POST_HASH" "$HISTORY_FILE" >&2
          exit 1
        fi
        printf '%s\n' "$POST_HASH" >> "$HISTORY_FILE"
        PASS2_JSON="$PROOF_OUT/lean-extract-pass2.json"
        "$VEIN_BIN" --json --lang lean --blocks --parameterize --extract-lean "$SHARED_LEAN_MODULE" "$TARGET_REPO" > "$PASS2_JSON"
        if command -v jq >/dev/null 2>&1; then
          PASS2_ACTIONS="$(jq -r '.plan.actions | length' "$PASS2_JSON")"
        elif command -v python3 >/dev/null 2>&1; then
          PASS2_ACTIONS="$(python3 -c 'import json,sys; print(len(json.load(open(sys.argv[1]))["plan"]["actions"]))' "$PASS2_JSON")"
        elif grep -Eq '"actions"[[:space:]]*:[[:space:]]*\[\]' "$PASS2_JSON"; then
          PASS2_ACTIONS=0
        else
          PASS2_ACTIONS=1
        fi
        if [ "$PASS2_ACTIONS" != "0" ]; then
          printf 'lean-proof-extract-verify: Pass-2 dry-run idempotency circuit breaker tripped (expected 0 actions, got %s in %s)\n' "$PASS2_ACTIONS" "$PASS2_JSON" >&2
          exit 1
        fi
        printf 'lean_extract=%s fixpoint=converged:%s\n' "$PROOF_OUT/lean-extract.json" "$POST_HASH"
      "%,
      # 5. Publish newly verified Rust + Lean proofs (and elaborated Lean.Expr JSON when available) for `vein mcp`.
      shell_config verified_fleet_index_publish 600 m%"
        set -eu
        mkdir -p "$PROOF_OUT"
        if [ -s "$PROOF_OUT/lean-elab.json" ]; then
          "$VEIN_BIN" --lang rust,lean --lean-elab-json "$PROOF_OUT/lean-elab.json" --build-fleet-index "$PROOF_OUT/verified-fleet-index.json" "$TARGET_REPO" > /dev/null
        else
          "$VEIN_BIN" --lang rust,lean --build-fleet-index "$PROOF_OUT/verified-fleet-index.json" "$TARGET_REPO" > /dev/null
        fi
        printf 'fleet_index=%s\n' "$PROOF_OUT/verified-fleet-index.json"
      "%,
    ],
  }
) | Workflow
