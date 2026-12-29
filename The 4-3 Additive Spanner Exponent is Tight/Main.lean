import Obstacle
open Obstacle

private def row (tag : String) (fields : List Nat) : IO Unit :=
  IO.println (String.intercalate " " (tag :: fields.map toString))

private def produce (d k m : Nat) (h : 0 < k) (ids : List Nat) (edges : Bool) : IO Unit := do
  let mask := byNumber d k m ids
  let g := generate d k m h mask
  row "G" (header d k m)
  for a in g.rows do row "A" (arcRow a)
  for q in g.queries do row "Q" (queryRow q)
  if edges then
    for z in explicit d k m h mask do row "E" (edgeRow z)

def main (args : List String) : IO UInt32 := do
  let edges := args.head? == some "--edges"
  let args := if edges then args.drop 1 else args
  let some (d::k::m::ids) := args.mapM String.toNat? |
    IO.eprintln "usage: [--edges] d k m [disabled-id ...]" *> pure 2
  if h : 0 < k then
    if ids.any (· ≥ (pCount d k m)^2) then
      IO.eprintln "disabled ID out of range"
      return 2
    produce d k m h ids edges
    return 0
  IO.eprintln "k must be positive"
  return 2
