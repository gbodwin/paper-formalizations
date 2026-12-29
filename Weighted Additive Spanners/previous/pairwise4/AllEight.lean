import AllEight.Output
import Lean.Data.Json

open Lean WA.Exec WA.Exec.Eight
namespace WA.Exec.Eight.CLI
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

def receipt (L : List (Row (Fin n))) (r : Receipt (Fin n)) : Json :=
  Json.mkObj [("source",toJson r.source.val),("target",toJson r.target.val),
    ("cost",Json.arr #[toJson r.route.cost.num,toJson r.route.cost.den]),
    ("support",toJson ((retain L r.route.edges).map edge))]

def request (s : String) : Except String Json := do
  let input ← Json.parse s
  let n ← input.getObjValAs? Nat "n"
  let name ← input.getObjValAs? String "policy"
  let p ← match name with
    | "strict" => pure Policy.strict
    | "reference" => pure Policy.reference
    | _ => throw "policy must be strict or reference"
  let edges ← input.getObjValAs? (List (List Nat)) "edges"
  let sets ← input.getObjValAs? (List (List Nat)) "tape"
  let L ← edges.mapM (row n)
  let rs ← sets.mapM (rootsOf n)
  let some out := Eight.run p L rs | throw "duplicate unordered edge or loop"
  return Json.mkObj [("theorem",toJson (12:ℕ)),("cap",toJson (limit p (Fin n))),
    ("centers",toJson ((out.centers.sort (· ≤ ·)).map Fin.val)),
    ("policy",toJson name),("core",toJson (out.core.map edge)),
    ("log",toJson (out.log.map (receipt L))),
    ("edges",toJson (out.edges.map edge))]

end WA.Exec.Eight.CLI

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let s ← stream.getLine
    if s.isEmpty then break
    match WA.Exec.Eight.CLI.request s with
    | .ok value => IO.println value.compress
    | .error msg => IO.println (Json.mkObj [("error",toJson msg)]).compress
