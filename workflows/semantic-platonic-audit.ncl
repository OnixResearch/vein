# Semantic Platonic Audit: index fleet code into Mneme -> scan structural seams & type shapes
# with Vein -> ingest strictly proposed seams/shapes into Mneme -> extract Platonic Forms,
# Proof Transfer Gaps, Bug Contagion Sparks, and Theory<->Code Resonance.
#
# Validate:  lattice import --check workflows/semantic-platonic-audit.ncl
# Import:    lattice import workflows/semantic-platonic-audit.ncl
# Run:       lattice run semantic-platonic-audit --allow-local-effects \
#              --env VEIN_REPOS="$HOME/git/OnixResearch/vein $HOME/git/OnixResearch/mneme $HOME/git/OnixResearch/kiln" \
#              --env MNEME_VAULT="$HOME/.local/share/mneme" \
#              --env MNEME_SCOPE="project:code"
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

let audit_env = [
  { key = "VEIN_BIN", value = "vein" },
  { key = "MNEME_BIN", value = "mneme" },
  { key = "VEIN_REPOS", value = "." },
  { key = "VEIN_OUT", value = "target/platonic-audit" },
  { key = "MNEME_VAULT", value = "" },
  { key = "MNEME_SCOPE", value = "project:code" },
  { key = "MNEME_DOC_SCOPES", value = "project:*,user:*" },
  { key = "MNEME_ATLAS", value = "" },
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

let index_repos = 1 in
let scan_vein = 2 in
let import_clones = 3 in
let platonic_sparks = 4 in
(
  {
    meta = {
      name = "semantic-platonic-audit",
      description = "Index fleet repositories into Mneme, extract cross-repo structural seams and isomorphic type shapes with Vein, ingest proposed semantics, and compute Platonic Forms and epistemic sparks.",
      created = "2026-12-10T00:00:00Z",
      modified = "2026-12-10T00:00:00Z",
    },
    nodes = [
      shell_node index_repos "index-repos",
      shell_node scan_vein "scan-vein",
      shell_node import_clones "import-clones",
      shell_node platonic_sparks "platonic-sparks",
    ],
    edges = [
      chain index_repos scan_vein,
      chain scan_vein import_clones,
      chain import_clones platonic_sparks,
    ],
    configs = [
      shell_config index_repos 1800 m%"
        set -eu
        test -n "$MNEME_VAULT" || { echo "MNEME_VAULT must be set" >&2; exit 2; }
        mkdir -p "$VEIN_OUT"
        for repo in $VEIN_REPOS; do
          "$MNEME_BIN" code index "$MNEME_VAULT" "$repo" --scope "$MNEME_SCOPE" --doc-scopes "$MNEME_DOC_SCOPES" > /dev/null
        done
        printf 'indexed=%s\n' "$MNEME_VAULT"
      "%,
      shell_config scan_vein 1800 m%"
        set -eu
        mkdir -p "$VEIN_OUT"
        "$VEIN_BIN" --blocks --lang all --explain-diffs --json $VEIN_REPOS > "$VEIN_OUT/vein-report.json"
        printf 'vein=%s\n' "$VEIN_OUT/vein-report.json"
      "%,
      shell_config import_clones 1800 m%"
        set -eu
        test -n "$MNEME_VAULT" || { echo "MNEME_VAULT must be set" >&2; exit 2; }
        "$MNEME_BIN" code import-clones "$MNEME_VAULT" "$VEIN_OUT/vein-report.json" --scope "$MNEME_SCOPE" > "$VEIN_OUT/import-clones.json"
        printf 'imported=%s\n' "$VEIN_OUT/import-clones.json"
      "%,
      shell_config platonic_sparks 600 m%"
        set -eu
        test -n "$MNEME_VAULT" || { echo "MNEME_VAULT must be set" >&2; exit 2; }
        if [ -n "$MNEME_ATLAS" ]; then
          "$MNEME_BIN" explore platonic "$MNEME_VAULT" --scope "$MNEME_SCOPE" --atlas "$MNEME_ATLAS" --json > "$VEIN_OUT/platonic-sparks.json"
        else
          "$MNEME_BIN" explore platonic "$MNEME_VAULT" --scope "$MNEME_SCOPE" --json > "$VEIN_OUT/platonic-sparks.json"
        fi
        printf 'sparks=%s\n' "$VEIN_OUT/platonic-sparks.json"
      "%,
    ],
  }
) | Workflow
