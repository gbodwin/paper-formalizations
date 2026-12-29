import AllEight.Output
open WA.Exec WA.Exec.Eight Finset

/-- Exercise a single proposal. Do not evaluate the fallback on a dense clique. -/
def probe (n : ℕ) (p : Policy) (expected : Bool) : IO Unit := do
  let E := (univ : Finset (Fin n)).biUnion fun x =>
    (univ.filter fun y => x < y).image fun y => s(x,y)
  let N : Network (Fin n) := ⟨E,fun _ => 1,by intros; decide⟩
  let result := attempt p N [∅]
  if result.isSome != expected || E.card != n*(n-1)/2 then
    throw (IO.userError "unexpected clique outcome")
  if let some o := result then
    if o.graph != E then throw (IO.userError "incorrect accepted graph")
  IO.println s!"n={n} edges={E.card} cap={limit p (Fin n)} accepted={result.isSome}"

def main : IO Unit := do
  probe 91 .strict true
  probe 92 .strict false
  probe 92 .reference true
