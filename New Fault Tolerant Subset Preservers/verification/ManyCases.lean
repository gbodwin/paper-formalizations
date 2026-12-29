import SubsetFT.MultiTarget
open SubsetFT SubsetFT.Rect SubsetFT.Multi
def slots : Edges 4 := [(0,1),(1,2),(2,0),(0,2),(1,3),(2,3),(3,1),(1,1)]
def bits (m : Nat) : Matrix 4 :=
  fun u v => (List.range 8).any fun i => m.testBit i && slots[i]? == some (u,v)
def main : IO Unit := do
  for m in List.range 256 do
    for (s,S) in ([(0,[1,2,3]),(3,[0,3]),(1,[])] : List (Fin 4 × List (Fin 4))) do
      let d := selectMany (bits m) s S
      IO.println s!"{m}|{s}|{S}|{d}"
