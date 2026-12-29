import PairEight.Output
import Lean.Data.Json

open Lean WA.Exec WA.Exec.Nine
namespace WA.Exec.Nine.CLI
variable {n : ℕ}

def vertex (n i : ℕ) : Except String (Fin n) :=
  if h : i < n then .ok ⟨i,h⟩ else .error "vertex outside the input range"

def row (n : ℕ) : List ℕ → Except String (Row (Fin n))
  | [x,y,p,q] => do
    if p = 0 ∨ q = 0 then throw "weight numerator and denominator must be positive"
    return ⟨← vertex n x,← vertex n y,(p:ℚ)/q⟩
  | _ => .error "an edge must be [u,v,numerator,denominator]"

def rootsOf (n : ℕ) (xs : List ℕ) : Except String (Finset (Fin n)) := do
  return (← xs.mapM (vertex n)).toFinset

def edge (e : Row (Fin n)) : Json :=
  Json.arr #[toJson e.src.val,toJson e.dst.val,toJson e.weight.num,toJson e.weight.den]

def demand (n : ℕ) : List ℕ → Except String (Fin n × Fin n)
  | [x,y] => do return (← vertex n x,← vertex n y)
  | _ => .error "a demand must be [source,target]"

def ticket (N : Network (Fin n)) (q : ℕ) (L : List (Row (Fin n))) (t : (Fin n × Fin n) × WA.Exec.Pair.Trail (Fin n)) : Json :=
  Json.mkObj [("pair",toJson [t.1.1.val,t.1.2.val]),
    ("cost",Json.arr #[toJson t.2.cost.num,toJson t.2.cost.den]),
    ("paid",toJson ((retain L (order N q t.1).edges).map edge)),
    ("missing",toJson t.2.count),("path",toJson ((retain L t.2.edges).map edge))]

def core (N : Network (Fin n)) (L : List (Row (Fin n))) (R : Finset (Fin n)) : Json :=
  let a := WA.Exec.solve N R
  let log := a.purchases.map fun t => Json.mkObj [
    ("pair",toJson [t.source.val,t.target.val]),
    ("cost",Json.arr #[toJson t.route.cost.num,toJson t.route.cost.den]),
    ("path",toJson ((retain L t.route.edges).map edge))]
  Json.mkObj [("roots",toJson (((vertices (Fin n)).filter (· ∈ R)).map Fin.val)),
    ("edges",toJson ((retain L a.graph).map edge)),("log",toJson log)]

def report (N : Network (Fin n)) (L : List (Row (Fin n))) (s : Stage (Fin n)) : Json :=
  let q := fourth s.pending.card
  let showPairs := fun (P : Finset (Fin n × Fin n)) =>
    toJson (((demands Finset.univ).filter fun p => p ∈ P).map fun p => [p.1.val,p.2.val])
  Json.mkObj [("q",toJson q),("allowance",toJson (n/q^3)),
    ("pending",showPairs s.pending),("remaining",showPairs s.rest),
    ("used",toJson s.result.used),("edges",toJson ((retain L s.result.graph).map edge)),
    ("cores",toJson (s.result.selected.map (core N L))),
    ("purchases",toJson ((receipts N s.pending).map (ticket N q L)))]

def request (s : String) : Except String Json := do
  let input ← Json.parse s
  let n ← input.getObjValAs? Nat "n"
  let edges ← input.getObjValAs? (List (List Nat)) "edges"
  let pairs ← input.getObjValAs? (List (List Nat)) "pairs"
  let tape ← input.getObjValAs? (List (List (List (List Nat)))) "tape"
  let L ← edges.mapM (row n)
  let P ← pairs.mapM (demand n)
  let C ← tape.mapM fun bs => bs.mapM fun b => b.mapM (rootsOf n)
  let some out := Nine.run L P.toFinset C | throw "duplicate unordered edge or loop"
  if h : Valid L then
    return Json.mkObj [("theorem",toJson (9:ℕ)),("edges",toJson (out.edges.map edge)),
      ("rounds",toJson (out.rounds.map (report (network L h) L)))]
  else throw "invalid input graph"

end WA.Exec.Nine.CLI

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let s ← stream.getLine
    if s.isEmpty then break
    match WA.Exec.Nine.CLI.request s with
    | .ok value => IO.println value.compress
    | .error msg => IO.println (Json.mkObj [("error",toJson msg)]).compress
