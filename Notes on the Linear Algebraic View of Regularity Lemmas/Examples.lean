import Driver

/-! Batch adapter. Each line contains m n ε_num ε_den k next denominator entries...
The schedule is k at budget zero and next at all positive budgets. -/
namespace Examples
open Sketch Notes

def runCase (m n : ℕ) (e : ℚ) (k next : ℕ) (den : ℕ) (xs : Array ℤ) : String :=
  let A : Q m n := Matrix.of fun i j => (xs[i.val*n + j.val]?.getD 0 : ℚ) / den
  let f := fun j : ℕ => if j = 0 then k else next
  let t := solve A e f
  let j := steps f t.index
  let p := (oracle (A-t.sketch) (f j)).1
  let vals := (List.finRange m).flatMap fun i =>
    (List.finRange n).map fun l => toString (t.sketch i l)
  String.intercalate " " ([toString t.index,toString j,toString t.tests,toString (dot p p)] ++ vals)

def parse (s : String) : Option String := do
  let ms::ns::a::b::ks::ls::d::xs := s.splitOn " " | none
  let m ← ms.toNat?
  let n ← ns.toNat?
  let num ← a.toNat?
  let den ← b.toNat?
  let k ← ks.toNat?
  let l ← ls.toNat?
  let scale ← d.toNat?
  let entries ← xs.mapM String.toInt?
  guard (num > 0 && den > 0 && scale > 0 && entries.length == m*n)
  return runCase m n ((num : ℚ) / den) k l scale entries.toArray
end Examples

def main (args : List String) : IO Unit := do
  for s in args do
    match Examples.parse s with
    | some line => IO.println line
    | none => throw (IO.userError "Expected m n εNum εDen firstK laterK entryDen then m*n integer numerators")
