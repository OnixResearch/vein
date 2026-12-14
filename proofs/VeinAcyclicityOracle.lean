import VeinAcyclicity

/-!
# Executable Lean 4 Refinement Oracle for `VeinAcyclicity.wouldCreateCycle`

Reads cycle-guard queries from stdin (one query per non-empty line):

    <bound> <from> <to> [u0,v0;u1,v1;...]

where the optional edge list may be omitted or `-` for an empty graph.
For each query line, evaluates the formally verified `VeinAcyclicity.wouldCreateCycle`
directly in Lean 4 and prints `true` or `false` on stdout.
-/

namespace VeinAcyclicityOracle

private def trimStr (s : String) : String :=
  s.trimAscii.toString

private def parseNat (s : String) : Except String Nat :=
  match (trimStr s).toNat? with
  | some n => .ok n
  | none => .error s!"invalid natural number: '{s}'"

private def parseEdge (s : String) : Except String (Nat × Nat) :=
  match s.splitOn "," with
  | [uStr, vStr] => do
    let u ← parseNat uStr
    let v ← parseNat vStr
    return (u, v)
  | _ => .error s!"invalid edge '{s}', expected 'u,v'"

private def parseEdges (s : String) : Except String (List (Nat × Nat)) :=
  let trimmed := trimStr s
  if trimmed.isEmpty || trimmed == "-" then
    .ok []
  else
    (trimmed.splitOn ";").mapM parseEdge

private def evalQuery (line : String) : Except String Bool := do
  let parts := ((trimStr line).splitOn " ").filter (fun s => !s.isEmpty)
  match parts with
  | [boundStr, fromStr, toStr] =>
    let bound ← parseNat boundStr
    let fromNode ← parseNat fromStr
    let toNode ← parseNat toStr
    return VeinAcyclicity.wouldCreateCycle [] bound fromNode toNode
  | [boundStr, fromStr, toStr, edgesStr] =>
    let bound ← parseNat boundStr
    let fromNode ← parseNat fromStr
    let toNode ← parseNat toStr
    let edges ← parseEdges edgesStr
    return VeinAcyclicity.wouldCreateCycle edges bound fromNode toNode
  | _ =>
    .error s!"invalid query line: '{line}'"

end VeinAcyclicityOracle

def main : IO Unit := do
  let stdin ← IO.getStdin
  let content ← stdin.readToEnd
  for line in content.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty then
      match VeinAcyclicityOracle.evalQuery trimmed with
      | .ok res => IO.println (if res then "true" else "false")
      | .error msg => throw (IO.userError msg)
