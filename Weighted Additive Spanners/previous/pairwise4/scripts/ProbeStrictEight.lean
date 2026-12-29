import AllFour.Json
import PairFour.Output
open Lean WA.Exec WA.Exec.Demand WA.Exec.Four.CLI

/-- Evaluate one empty proposal on the full demand set. Report its actual
edges and the direct payment by the distinguished demand. -/
def probe (s : String) : Except String Json := do
  let input ← Json.parse s
  let n ← input.getObjValAs? Nat "n"
  let edges ← input.getObjValAs? (List (List Nat)) "edges"
  let pairs ← input.getObjValAs? (List (List Nat)) "pairs"
  let L ← edges.mapM (row n)
  let ps ← pairs.mapM fun xs => do
    let [u,v] := xs | throw "invalid pair"
    return (← vertex n u, ← vertex n v)
  let P := ps.toFinset
  if h : Valid L then
    let N := network L h
    let x ← vertex n 0
    let y ← vertex n 10
    let q := seventh P.card
    let H := trial N P q (∅,∅)
    let F := initial N (q^2)
    let some r := Pair.route N F x y | throw "unreachable"
    let render := fun A => toJson ((retain L A).map edge)
    return Json.mkObj [("q",toJson q),("p",toJson P.card),("trial",render H),
      ("initial",render F),("demand",ticket L ((x,y),r)),
      ("paid",render (order N q (x,y)).edges)]
  else throw "invalid graph"

def main : IO Unit := do
  let input ← IO.getStdin
  match probe (← input.getLine) with
  | .ok value => IO.println value.compress
  | .error msg => throw (IO.userError msg)
