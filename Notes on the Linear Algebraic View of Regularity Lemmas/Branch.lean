import TheoremEleven

/-! Test only. Never run the enormous eligible case through the search. -/
open Balanced Certified Notes Sketch Finset

def complete (n : ℕ) : EdgeList n := univ.filter (fun p => p.1 ≠ p.2)

def dispatchCheck (n : ℕ) (e : ℚ) : IO Unit := do
  let E := complete n
  let m := scale e
  let δ := tolerance e
  let b := demand m 0
  let p := (keys E).card
  let route := if 1 ≤ δ then "zero" else if p ≤ m^2 then "rows" else "search"
  IO.println s!"route {n} {e} {δ} {m} {p} {b} {price n n b} {route}"

def direct (n : ℕ) (e : ℚ) : IO Unit := do
  let E := complete n
  let t := searched E e
  let z := finish e t
  let A := matrix E
  let D := A - t.B
  let b := demand (scale e) 0
  IO.println s!"direct {n} {e} {b} {price n n b} {t.j} {dot A A} {dot D D} {t.classes.card} {z.size} {z.full.card} {z.exceptional.card}"

def main (args : List String) : IO Unit := do
  match args with
  | ["guard"] => do
      dispatchCheck 9 (7/4)
      dispatchCheck 10 (7/4)
      dispatchCheck 10 2
  | ["tiny"] => direct 1 (5/2)
  | ["updates"] => do
      let A := matrix (complete 2)
      let t := traceSolve A (1/2) (fun _ => 1)
      let D := A - t.1.sketch
      IO.println s!"trace {t.1.index} {t.1.tests} {t.2.length} {dot D D} {(cells t.2).card}"
  | _ => throw (IO.userError "Choose guard, tiny or updates")
