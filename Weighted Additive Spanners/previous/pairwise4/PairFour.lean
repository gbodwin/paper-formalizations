import PairFour.Output
import AllFour.Json
open Lean WA.Exec WA.Exec.Demand
open WA.Exec.Four.CLI (vertex row edge proposal)
namespace WA.Exec.Demand.CLI
variable {n : ℕ}

def demand (n : ℕ) : List ℕ → Except String (Fin n × Fin n)
  | [x,y] => do return (← vertex n x,← vertex n y)
  | _ => .error "a demand must be [source,target]"

def ticket (N : Network (Fin n)) (q : ℕ) (L : List (Row (Fin n))) (t : (Fin n × Fin n) × WA.Exec.Pair.Trail (Fin n)) : Json :=
  Json.mkObj [("pair",toJson [t.1.1.val,t.1.2.val]),
    ("cost",Json.arr #[toJson t.2.cost.num,toJson t.2.cost.den]),
    ("paid",toJson ((retain L (order N q t.1).edges).map edge)),
    ("missing",toJson t.2.count),("path",toJson ((retain L t.2.edges).map edge))]

def logEntry (q : ℕ) (N : Network (Fin n)) (L : List (Row (Fin n))) (R : Proposal (Fin n)) : Json :=
  let F := initial N (q^2)
  let showSet := fun (S : Finset (Fin n)) => toJson (((vertices (Fin n)).filter (· ∈ S)).map Fin.val)
  Json.mkObj [("trees",showSet R.1),("roots",showSet R.2),
    ("forest",toJson ((retain L (Two.forest N R.1)).map edge)),
    ("purchases",toJson ((Four.receipts N F (n/q^4) R.2).map (Four.CLI.ticket L)))]

def report (N : Network (Fin n)) (L : List (Row (Fin n))) (s : Stage (Fin n)) : Json :=
  let q := seventh s.pending.card
  let showPairs := fun (P : Finset (Fin n × Fin n)) =>
    toJson (((demands Finset.univ).filter fun p => p ∈ P).map fun p => [p.1.val,p.2.val])
  Json.mkObj [("q",toJson q),("allowance",toJson (n/q^5)),("cap",toJson (n/q^4)),
    ("initial",toJson ((retain L (initial N (q^2))).map edge)),
    ("pending",showPairs s.pending),("remaining",showPairs s.rest),
    ("used",toJson s.result.used),("edges",toJson ((retain L s.result.graph).map edge)),
    ("selected",toJson (s.result.selected.map (logEntry q N L))),
    ("purchases",toJson ((receipts N s.pending).map (ticket N q L)))]

def request (s : String) : Except String Json := do
  let input ← Json.parse s
  let n ← input.getObjValAs? Nat "n"
  let edges ← input.getObjValAs? (List (List Nat)) "edges"
  let pairs ← input.getObjValAs? (List (List Nat)) "pairs"
  let tape ← input.getObjValAs? (List (List (List (List (List Nat))))) "tape"
  let L ← edges.mapM (row n)
  let P ← pairs.mapM (demand n)
  let C ← tape.mapM fun bs => bs.mapM fun b => b.mapM (proposal n)
  let some out := Demand.run L P.toFinset C | throw "duplicate unordered edge or loop"
  if h : Valid L then
    return Json.mkObj [("theorem",toJson (8:ℕ)),("edges",toJson (out.edges.map edge)),
      ("rounds",toJson (out.rounds.map (report (network L h) L)))]
  else throw "invalid input graph"

end WA.Exec.Demand.CLI

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let s ← stream.getLine
    if s.isEmpty then break
    match WA.Exec.Demand.CLI.request s with
    | .ok value => IO.println value.compress
    | .error msg => IO.println (Json.mkObj [("error",toJson msg)]).compress
