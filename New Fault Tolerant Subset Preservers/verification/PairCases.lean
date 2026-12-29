import SubsetFT.SinglePair
open SubsetFT SubsetFT.Rect SubsetFT.Sharp
def slots : Edges 4 := [(0,1),(1,2),(2,0),(0,2),(1,3),(2,3),(3,1),(1,1)]
def bits (m : Nat) : Matrix 4 :=
  fun u v => (List.range 8).any fun i => m.testBit i && slots[i]? == some (u,v)
def main : IO Unit := do
  for m in List.range 256 do
    for (s,t) in ([(0,3),(3,0),(1,1)] : Edges 4) do
      let d := selectPair (bits m) s t
      IO.println s!"{m}|{s}|{t}|{d}"
