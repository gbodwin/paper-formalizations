import Charges

namespace EqualDemo
open Balanced Certified Notes Finset
variable {n : ℕ}

def mask (s : Finset (V n)) : ℕ := ∑ x ∈ s, 2^x.val

def encode (P : Parts (V n)) : String :=
  String.intercalate "," (((P.image mask).sort (· ≤ ·)).map toString)

def report (P : Parts (V n)) (d : ℕ) (mode : String) (j m : ℕ) :=
  let packets := stream d P
  let out := decode d packets
  let direct := assemble d P
  let ok := decide (direct.full = out.full ∧ direct.exceptional = out.exceptional)
  String.intercalate " " [mode,toString n,toString m,toString j,toString d,
    toString out.full.card,toString (mask out.exceptional),toString (charges d P),
    toString (storage packets),toString (payloads packets),toString ok,
    "[" ++ encode P ++ "]","[" ++ encode out.full ++ "]"]

def labels (xs : Array ℕ) : Parts (V xs.size) :=
  let f := fun x : V xs.size => xs[x.val]
  (univ.image f).image fun j => univ.filter fun x => f x = j

def graphCase (E : EdgeList n) (a b : ℕ) : String :=
  let e : ℚ := (a:ℚ)/b
  let t := parent E e
  let mode := if 1 ≤ tolerance e then "zero" else
    if (keys E).card ≤ (scale e)^2 then "rows" else "search"
  report t.classes (width n (scale e) t.classes.card) mode t.j (scale e)

def parse (s : String) : Option String := do
  let tag::args := s.splitOn " " | none
  let ns ← args.mapM String.toNat?
  match tag,ns with
  | "G",[n,a,b,g] =>
    guard (n > 0 && a > 0 && b > 0)
    let E : EdgeList n := univ.filter fun p => g.testBit (p.1.val*n + p.2.val)
    return graphCase E a b
  | "D",d::xs =>
    guard (d > 0)
    return report (labels xs.toArray) d "fixed" 0 0
  | "M",m::xs =>
    guard (m > 0 && xs.length > 0)
    let P := labels xs.toArray
    return report P (width xs.length m P.card) "scaled" 0 m
  | _,_ => none
end EqualDemo

def main (args : List String) : IO Unit := do
  for s in args do
    match EqualDemo.parse s with
    | some line => IO.println line
    | none => throw (IO.userError "Use G n epsNum epsDen adjacencyMask, D d labels..., or M m labels...")
