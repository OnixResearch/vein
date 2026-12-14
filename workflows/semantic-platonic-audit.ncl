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
let Port = (import "./shared.ncl").Port in
let Node = (import "./shared.ncl").Node in
let Edge = (import "./shared.ncl").Edge in
let EnvVar = (import "./shared.ncl").EnvVar in
let SecretEnvVar = (import "./shared.ncl").SecretEnvVar in
let NodeConfig = (import "./shared.ncl").NodeConfig in
let Meta = (import "./shared.ncl").Meta in
let Workflow = (import "./shared.ncl").Workflow in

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

let shell_node = (import "./shared.ncl").shell_node
in
let chain = (import "./shared.ncl").chain in
let shell_config = (import "./shared.ncl").shell_config_with audit_env true in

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
