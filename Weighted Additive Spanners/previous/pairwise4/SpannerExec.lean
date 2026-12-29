import SpannerExec.Readback
import Lean.Data.Json

open Lean WA.Exec

namespace WA.Exec.CLI
variable {n : ℕ}

def vertex (n i : ℕ) : Except String (Fin n) :=
  if h : i < n then .ok ⟨i,h⟩ else .error "vertex outside the input range"

def row (n : ℕ) : List ℕ → Except String (Row (Fin n))
  | [x,y,p,q] => do
      if p = 0 ∨ q = 0 then throw "weight numerator and denominator must be positive"
      return ⟨← vertex n x,← vertex n y,(p:ℚ)/q⟩
  | _ => .error "an edge must be [u,v,numerator,denominator]"

def rat (p : ℚ) := Json.arr #[toJson p.num,toJson p.den]

def edge (e : Row (Fin n)) : Json :=
  Json.arr #[toJson e.src.val,toJson e.dst.val,toJson e.weight.num,toJson e.weight.den]

def route (L : List (Row (Fin n))) (r : Receipt (Fin n)) : Json :=
  Json.mkObj [("source",toJson r.source.val),("target",toJson r.target.val),
    ("cost",rat r.route.cost),("support",toJson ((retain L r.route.edges).map edge))]

def distance (N : Network (Fin n)) (x y : Fin n) : Json :=
  match shortest N N.E x y with
  | none => .null
  | some p => rat p.cost

def report (L : List (Row (Fin n))) (S : Finset (Fin n)) : Except String Json := do
  let some out := run L S | throw "duplicate unordered edge or loop"
  if h : Valid L then
    if d : Valid out.edges then
      let N := network L h
      let M := network out.edges d
      let pairs := (demands S).map fun (x,y) =>
        Json.arr #[toJson x.val,toJson y.val,distance N x y,distance M x y]
      return Json.mkObj [("theorem",toJson (6:ℕ)),("degree",toJson (degree S.card)),
        ("peak",rat N.peak),("edges",toJson (out.edges.map edge)),
        ("initial",toJson ((retain L (initial N (degree S.card))).map edge)),
        ("log",toJson (out.log.map (route L))),("distances",toJson pairs)]
    else throw "invalid returned graph"
  else throw "invalid input graph"

def requestJSON (s : String) : Except String Json := do
  let input ← Json.parse s
  let n ← input.getObjValAs? Nat "n"
  let sources ← input.getObjValAs? (List Nat) "sources"
  let edges ← input.getObjValAs? (List (List Nat)) "edges"
  let S ← sources.mapM (vertex n)
  let L ← edges.mapM (row n)
  report L S.toFinset

end WA.Exec.CLI

/-- One graph per input line. Errors are isolated to that line. -/
def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let s ← stream.getLine
    if s.isEmpty then break
    match WA.Exec.CLI.requestJSON s with
    | .ok value => IO.println value.compress
    | .error msg => IO.println (Json.mkObj [("error",toJson msg)]).compress
