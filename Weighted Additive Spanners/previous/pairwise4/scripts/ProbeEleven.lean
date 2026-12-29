import AllFour.Json
open Lean WA.Exec WA.Exec.Four WA.Exec.Four.CLI

/-- Small diagnostic isolated from the all-pairs driver. Each query supplies
a degree, omission cap, source and destination. -/
def probe (s : String) : Except String Json := do
  let input ← Json.parse s
  let n ← input.getObjValAs? Nat "n"
  let edges ← input.getObjValAs? (List (List Nat)) "edges"
  let queries ← input.getObjValAs? (List (List Nat)) "queries"
  let L ← edges.mapM (row n)
  if h : Valid L then
    let N := network L h
    let answers ← queries.mapM fun q => do
      let [d,k,u,v] := q | throw "query length"
      let x ← vertex n u
      let y ← vertex n v
      match limited N (initial N d) k x y with
      | none => pure Json.null
      | some r => pure (ticket L ((x,y),r))
    return toJson answers
  else throw "invalid input graph"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let s ← input.getLine
    if s.isEmpty then break
    match probe s with
    | .ok value => IO.println value.compress
    | .error msg => throw (IO.userError msg)
