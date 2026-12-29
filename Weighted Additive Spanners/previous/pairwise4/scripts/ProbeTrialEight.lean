import AllFour.Json
import PairFour.Output
open Lean WA.Exec WA.Exec.Demand WA.Exec.Four.CLI

/-- Elementary outcomes of the actual trial. Trees unite over singletons,
and links unite over ordered pairs. Return every retained support. -/
def probe (s : String) : Except String Json := do
  let input ← Json.parse s
  let n ← input.getObjValAs? Nat "n"
  let edges ← input.getObjValAs? (List (List Nat)) "edges"
  let L ← edges.mapM (row n)
  if h : Valid L then
    let N := network L h
    let x ← vertex n 0
    let y ← vertex n 5
    let P := ({(x,y),(y,x)} : Finset (Fin n × Fin n))
    let q := seventh P.card
    let vs := vertices (Fin n)
    let outcome := fun R => toJson ((retain L (trial N P q R)).map edge)
    return Json.mkObj [("q",toJson q), ("empty",outcome (∅,∅)),
      ("trees",toJson (vs.map fun x => outcome ({x},∅))),
      ("single",toJson (vs.map fun x => outcome (∅,{x}))),
      ("double",toJson (vs.flatMap fun x => (vs.filter (fun y => x < y)).map fun y =>
        outcome (∅,{x,y})))]
  else throw "invalid graph"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let s ← input.getLine
    if s.isEmpty then break
    match probe s with
    | .ok value => IO.println value.compress
    | .error msg => throw (IO.userError msg)
