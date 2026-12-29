import Dense
import Arithmetic
import Objective

/-! Batch demonstration. Each argument encodes a finite adjacency mask and a query. -/
namespace GraphDemo
open Certified Sketch Notes Finset

def makeEdges (n a : ℕ) : EdgeList n :=
  univ.filter fun p => a.testBit (p.1.val*n + p.2.val)
def subset (n mask : ℕ) : Finset (V n) := univ.filter fun i => mask.testBit i.val

def encode {n : ℕ} (P : Parts (V n)) :=
  (List.finRange n).map fun i =>
    toString (∑ U ∈ P, if i ∈ U then (∑ j ∈ U, 2^j.val : ℕ) else 0)

def showCase (n mask num den a b : ℕ) :=
  let E := makeEdges n mask
  let e := (num:ℚ)/den
  let A := matrix E
  let t := traceSolve A e (fun _ => 1)
  let P := cells t.2
  let S := subset n a
  let T := subset n b
  let B := t.1.sketch
  let entries := (List.finRange n).flatMap fun i => (List.finRange n).map fun j => toString (B i j)
  let head := [toString t.1.index, toString t.1.tests,toString (edges E S T),
    toString (predict P B S T),toString (Heights.solveBits A e (fun _ => 1)),
    toString (Arithmetic.searchCost n n 1)]
  String.intercalate " " (head ++ encode P ++ entries ++
    encode (denseGraph E e) ++ encode (denseGraph E (e^2)))

def parse (s : String) : Option String := do
  let [n,m,a,b,x,y] ← (s.splitOn " ").mapM String.toNat? | none
  guard (a > 0 && b > 0)
  return showCase n m a b x y
end GraphDemo

def main (args : List String) : IO Unit := do
  for s in args do
    match GraphDemo.parse s with
    | some line => IO.println line
    | none => throw (IO.userError "Expected n adjacencyMask epsNumerator epsDenominator S T")
