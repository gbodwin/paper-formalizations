import Charges

/-! Runtime harness for a supplied parent example. No additional proof declarations. -/
open Balanced

def main : IO Unit := do
  let s := scale (1/10) + 1
  let n := s+s
  let d := width n (scale (1/10)) 2
  let xs := List.finRange n
  for l in [xs.take s,xs.drop s] do
    let (p,c) := slice d (s/d) l
    let first := p.chunks.headD []
    let sizes := p.chunks.all fun b => b.length == d
    let recovers := p.chunks.flatten ++ p.rest == l
    IO.println s!"{n} {d} {p.chunks.length} {c} {sizes} {recovers} {first.map Fin.val} {p.rest.map Fin.val}"
