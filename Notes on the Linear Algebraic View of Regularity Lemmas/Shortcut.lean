import Driver

/-! Two-dimensional interpreter check for the claimed one-to-k shortcut. -/
open Sketch Notes

def main : IO Unit := do
  let A : Q 2 2 := Matrix.of fun i j => if i = j then (if i.val = 0 then -2 else 2) else -1
  let a := oracle A 1
  let b := oracle A 2
  let t := solve A (19/20) (fun _ => 2)
  let r := (oracle (A-t.sketch) 2).1
  IO.println s!"scores {dot A A} {a.2} {dot a.1 a.1} {b.2} {dot b.1 b.1}"
  IO.println s!"solve {t.index} {t.tests} {dot r r}"
