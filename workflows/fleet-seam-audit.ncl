# Fleet seam audit: SARIF scan -> baseline ratchet gate -> Cairn proposals -> Mneme command.
#
# Validate:  lattice import --check workflows/fleet-seam-audit.ncl
# Import:    lattice import workflows/fleet-seam-audit.ncl
# Run:       lattice run fleet-seam-audit --allow-local-effects \
#              --env VEIN_REPOS="$HOME/git/OnixResearch/vein $HOME/git/OnixResearch/kiln" \
#              --env VEIN_OUT=target/vein-audit --env VEIN_BASE_REV="$(git rev-parse HEAD)"
#
# Every node scans with the same `--blocks --lang all` settings so the ratchet baseline,
# SARIF results, Cairn proposals, and Mneme command describe one consistent seam set.
# Each node writes its artifact under $VEIN_OUT and prints only that path on stdout, which
# feeds the next node's stdin to order the chain. A failing node (including a ratchet
# regression, which makes `vein --baseline` exit non-zero) stops every later node.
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

# Defaults for every node; override any of them with `lattice run --env KEY=VALUE`.
# VEIN_REPOS is a space-separated list of repository directories.
let audit_env = [
  { key = "VEIN_BIN", value = "vein" },
  { key = "VEIN_REPOS", value = "." },
  { key = "VEIN_OUT", value = "target/vein-audit" },
  { key = "VEIN_BASELINE", value = "target/vein-audit/baseline.json" },
  { key = "VEIN_BASE_REV", value = "" },
  { key = "VEIN_IDEMPOTENCY_KEY", value = "vein-fleet-seam-audit" },
] in
let scan_flags = "--blocks --lang all" in

# One shell node with stdin/stdout/stderr/exit ports; port ids are `10 * n + 0..3`.
# (Nickel record fields are recursive, so parameters never share a field's name.)
let shell_node = fun n name =>
  {
    id = n,
    label = name,
    x = (n - 1) * 240,
    y = 0,
    input_ports = [{ id = 10 * n, label = "stdin", type_tag = "string" }],
    output_ports = [
      { id = 10 * n + 1, label = "stdout", type_tag = "string" },
      { id = 10 * n + 2, label = "stderr", type_tag = "string" },
      { id = 10 * n + 3, label = "exit", type_tag = "exitcode" },
    ],
  }
in
# Pipe node `from`'s stdout into node `to`'s stdin.
let chain = fun from to => { source = 10 * from + 1, target = 10 * to } in
let shell_config = fun n timeout script =>
  {
    node_id = n,
    kind = "shell",
    command = script,
    cwd = [],
    env = audit_env,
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
    pipe_stdin = true,
  }
in

let scan_and_sarif = 1 in
let ratchet_gate = 2 in
let emit_cairn = 3 in
let emit_mneme = 4 in
(
  {
    meta = {
      name = "fleet-seam-audit",
      description = "Scan repositories for structural seams (SARIF), gate on the clone baseline ratchet, then emit Cairn proposals and a Mneme workspace command.",
      created = "2026-12-07T00:00:00Z",
      modified = "2026-12-07T00:00:00Z",
    },
    nodes = [
      shell_node scan_and_sarif "scan-and-sarif",
      shell_node ratchet_gate "ratchet-gate",
      shell_node emit_cairn "emit-cairn",
      shell_node emit_mneme "emit-mneme",
    ],
    edges = [
      chain scan_and_sarif ratchet_gate,
      chain ratchet_gate emit_cairn,
      chain emit_cairn emit_mneme,
    ],
    configs = [
      shell_config scan_and_sarif 1800 m%"
        set -eu
        mkdir -p "$VEIN_OUT"
        "$VEIN_BIN" --sarif --semantic %{scan_flags} $VEIN_REPOS > "$VEIN_OUT/vein.sarif"
        printf 'sarif=%s\n' "$VEIN_OUT/vein.sarif"
      "%,
      # The first run records the baseline; later runs fail on any clone regression.
      shell_config ratchet_gate 1800 m%"
        set -eu
        mkdir -p "$VEIN_OUT" "$(dirname "$VEIN_BASELINE")"
        if [ -f "$VEIN_BASELINE" ]; then
          "$VEIN_BIN" --json --baseline "$VEIN_BASELINE" %{scan_flags} $VEIN_REPOS > "$VEIN_OUT/ratchet.json"
        else
          "$VEIN_BIN" --json --save-baseline "$VEIN_BASELINE" %{scan_flags} $VEIN_REPOS > "$VEIN_OUT/ratchet.json"
        fi
        printf 'ratchet=%s\n' "$VEIN_OUT/ratchet.json"
      "%,
      shell_config emit_cairn 1800 m%"
        set -eu
        "$VEIN_BIN" --emit-cairn "$VEIN_OUT/cairn" --max-cairn-proposals 5 %{scan_flags} $VEIN_REPOS > /dev/null
        printf 'cairn=%s\n' "$VEIN_OUT/cairn"
      "%,
      shell_config emit_mneme 1800 m%"
        set -eu
        "$VEIN_BIN" --emit-mneme "$VEIN_OUT/mneme-command.json" --base-rev "$VEIN_BASE_REV" --idempotency-key "$VEIN_IDEMPOTENCY_KEY" %{scan_flags} $VEIN_REPOS > /dev/null
        printf 'mneme=%s\n' "$VEIN_OUT/mneme-command.json"
      "%,
    ],
  }
) | Workflow
