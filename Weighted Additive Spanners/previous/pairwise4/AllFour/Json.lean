import AllFour.Output
import Lean.Data.Json

open Lean WA.Exec WA.Exec.Four
namespace WA.Exec.Four.CLI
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

def ticket (L : List (Row (Fin n))) (t : (Fin n × Fin n) × WA.Exec.Pair.Trail (Fin n)) : Json :=
  Json.mkObj [("pair",toJson [t.1.1.val,t.1.2.val]),
    ("cost",Json.arr #[toJson t.2.cost.num,toJson t.2.cost.den]),
    ("missing",toJson t.2.count),("path",toJson ((retain L t.2.edges).map edge))]

def logEntry (N : Network (Fin n)) (L : List (Row (Fin n))) (R : Proposal (Fin n)) : Json :=
  let q := fifth n
  let F := initial N (q^2)
  let showSet := fun (S : Finset (Fin n)) => toJson (((vertices (Fin n)).filter (· ∈ S)).map Fin.val)
  Json.mkObj [("trees",showSet R.1),("roots",showSet R.2),
    ("forest",toJson ((retain L (Two.forest N R.1)).map edge)),
    ("purchases",toJson ((receipts N F (n/q^4) R.2).map (ticket L)))]

def report (N : Network (Fin n)) (L : List (Row (Fin n))) (s : Stage (Fin n)) : Json :=
  let showPairs := fun (P : Finset (Fin n × Fin n)) =>
    toJson (((demands Finset.univ).filter fun p => p ∈ P).map fun p => [p.1.val,p.2.val])
  Json.mkObj [("pending",showPairs s.pending),("remaining",showPairs s.rest),
    ("used",toJson s.result.used),("edges",toJson ((retain L s.result.graph).map edge)),
    ("selected",toJson (s.result.selected.map (logEntry N L)))]

def proposal (n : ℕ) : List (List ℕ) → Except String (Proposal (Fin n))
  | [a,b] => do return (← rootsOf n a, ← rootsOf n b)
  | _ => .error "a proposal must be [tree roots, constrained roots]"

def request (s : String) : Except String Json := do
  let input ← Json.parse s
  let n ← input.getObjValAs? Nat "n"
  let edges ← input.getObjValAs? (List (List Nat)) "edges"
  let tape ← input.getObjValAs? (List (List (List (List (List Nat))))) "tape"
  let L ← edges.mapM (row n)
  let C ← tape.mapM fun bs => bs.mapM fun b => b.mapM (proposal n)
  let some out := Four.run L C | throw "duplicate unordered edge or loop"
  if h : Valid L then
    let N := network L h
    let q := fifth n
    return Json.mkObj [("theorem",toJson (11:ℕ)),("edges",toJson (out.edges.map edge)),
      ("q",toJson q),("cap",toJson (n/q^4)),("initial",toJson ((retain L (initial N (q^2))).map edge)),
      ("rounds",toJson (out.rounds.map (report N L)))]
  else throw "invalid input graph"

end WA.Exec.Four.CLI
