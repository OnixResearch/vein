# Typed Lattice DAG: Verus + Vermilion + Vein Verification Pipeline
#   schema-drift-gate -> vermilion-kernel-verify -> lean-proof-seam-audit -> fleet-index-publish
#
# Validate:  lattice import --check workflows/verify-vermilion-core.ncl
# Import:    lattice import workflows/verify-vermilion-core.ncl
# Run:       lattice run verify-vermilion-core --allow-local-effects \
#              --env TARGET_REPO="$HOME/git/OnixResearch/bounded-cache" \
#              --env VERUS_DIR="verification" \
#              --env VERUS_FILE="bounds_proofs.rs" \
#              --env VRML_BIN="$HOME/git/vermilion/scripts/vrml" \
#              --env VEIN_BIN="vein" \
#              --env VERIFY_OUT="target/vermilion-verify"
let Port = { id | Number, label | String, type_tag | String } in
let Node = {
  id | Number,
  label | String,
  x | Number,
  y | Number,
  input_ports | Array Port,
  output_ports | Array Port,
} in
let Edge = { source | Number, target | Number } in
let EnvVar = { key | String, value | String } in
let SecretEnvVar = {
  name | String,
  provider | String,
  key | String,
  field | Array String,
} in
let NodeConfig = {
  node_id | Number,
  kind | String,
  command | String,
  cwd | Array String,
  env | Array EnvVar,
  secret_env | Array SecretEnvVar,
  http_method | String,
  url | String,
  headers | Array EnvVar,
  body | Array String,
  file_operation | String,
  file_path | String,
  file_content | Array String,
  overwrite | Bool,
  allowed_roots | Array String,
  timeout_secs | Number,
  pipe_stdin | Bool,
} in
let Meta = {
  name | String,
  description | String,
  created | String,
  modified | String,
} in
let Workflow = {
  meta | Meta,
  nodes | Array Node,
  edges | Array Edge,
  configs | Array NodeConfig,
} in

let verify_env = [
  { key = "VEIN_BIN", value = "vein" },
  { key = "VRML_BIN", value = "vrml" },
  { key = "TARGET_REPO", value = "." },
  { key = "VERUS_DIR", value = "verification" },
  { key = "VERUS_FILE", value = "bounds_proofs.rs" },
  { key = "VERIFY_OUT", value = "target/vermilion-verify" },
  { key = "FAIL_ON_DRIFT", value = "1" },
] in

let shell_node = fun n name =>
  {
    id = n,
    label = name,
    x = (n - 1) * 260,
    y = 0,
    input_ports = [{ id = 10 * n, label = "stdin", type_tag = "string" }],
    output_ports = [
      { id = 10 * n + 1, label = "stdout", type_tag = "string" },
      { id = 10 * n + 2, label = "stderr", type_tag = "string" },
      { id = 10 * n + 3, label = "exit", type_tag = "exitcode" },
    ],
  }
in
let chain = fun from to => { source = 10 * from + 1, target = 10 * to } in
let shell_config = fun n timeout script =>
  {
    node_id = n,
    kind = "shell",
    command = script,
    cwd = [],
    env = verify_env,
    secret_env = [],
    http_method = "",
    url = "",
    headers = [],
    body = [],
    file_operation = "",
    file_path = "",
    file_content = [],
    overwrite = false,
    allowed_roots = [],
    timeout_secs = timeout,
    pipe_stdin = n > 1,
  }
in

let schema_drift_gate = 1 in
let vermilion_kernel_verify = 2 in
let lean_proof_seam_audit = 3 in
let fleet_index_publish = 4 in

(
  {
    meta = {
      name = "verify-vermilion-core",
      description = "Verus + Vermilion Lean 4 kernel verification gated by Vein cross-language schema/spec drift, proof-tactic seam audit, and verified fleet-index publication.",
      created = "2026-12-13T19:54:00Z",
      modified = "2026-12-13T19:54:00Z",
    },
    nodes = [
      shell_node schema_drift_gate "schema-drift-gate",
      shell_node vermilion_kernel_verify "vermilion-kernel-verify",
      shell_node lean_proof_seam_audit "lean-proof-seam-audit",
      shell_node fleet_index_publish "fleet-index-publish",
    ],
    edges = [
      chain schema_drift_gate vermilion_kernel_verify,
      chain vermilion_kernel_verify lean_proof_seam_audit,
      chain lean_proof_seam_audit fleet_index_publish,
    ],
    configs = [
      # 1. Cross-language Rust/Verus <-> Lean schema & spec-fn drift gate.
      shell_config schema_drift_gate 600 m%"
        set -eu
        mkdir -p "$VERIFY_OUT"
        if [ "${FAIL_ON_DRIFT:-1}" = "1" ]; then
          "$VEIN_BIN" --json --check-schema-drift --fail-on-schema-drift "$TARGET_REPO" > "$VERIFY_OUT/schema-drift.json"
        else
          "$VEIN_BIN" --json --check-schema-drift "$TARGET_REPO" > "$VERIFY_OUT/schema-drift.json"
        fi
        printf 'schema_drift=%s\n' "$VERIFY_OUT/schema-drift.json"
      "%,
      # 2. Run Vermilion (`vrml run`) to generate Lean 4 VCs and kernel-check every obligation.
      shell_config vermilion_kernel_verify 1800 m%"
        set -eu
        mkdir -p "$VERIFY_OUT"
        export PATH="$HOME/.elan/bin:$PATH"
        if [ -n "${NIX_LD_LIBRARY_PATH:-}" ]; then
          export LD_LIBRARY_PATH="${LD_LIBRARY_PATH:+$LD_LIBRARY_PATH:}$NIX_LD_LIBRARY_PATH"
        fi
        (
          cd "$TARGET_REPO"
          "$VRML_BIN" run "$VERUS_DIR" "$VERUS_FILE"
        ) > "$VERIFY_OUT/vermilion.log" 2>&1
        printf 'vermilion_verified=%s/%s/%s\n' "$TARGET_REPO" "$VERUS_DIR" "$VERUS_FILE"
      "%,
      # 3. Audit Verus + generated Lean proofs for duplicated contracts/tactics (`--blocks` + `--extract-lean`).
      shell_config lean_proof_seam_audit 600 m%"
        set -eu
        mkdir -p "$VERIFY_OUT"
        "$VEIN_BIN" --json --lang rust,lean --blocks --min-tokens 12 "$TARGET_REPO" > "$VERIFY_OUT/proof-seams.json"
        printf 'proof_seams=%s\n' "$VERIFY_OUT/proof-seams.json"
      "%,
      # 4. Publish multi-language (Rust/Verus + Lean) verified leaf index for `vein mcp`.
      shell_config fleet_index_publish 600 m%"
        set -eu
        mkdir -p "$VERIFY_OUT"
        "$VEIN_BIN" --lang rust,lean --build-fleet-index "$VERIFY_OUT/verified-fleet-index.json" "$TARGET_REPO" > /dev/null
        printf 'fleet_index=%s\n' "$VERIFY_OUT/verified-fleet-index.json"
      "%,
    ],
  }
) | Workflow
