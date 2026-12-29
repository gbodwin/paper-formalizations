import SubsetFT.ArcSearch
open SubsetFT SubsetFT.Rect SubsetFT.Directed
def ring : Edges 4 := [(0,1),(1,2),(2,0),(1,3),(2,3),(0,3)]
def graph4 (mask : Nat) : Matrix 4 :=
  fun u v => (List.range 6).any fun i => mask.testBit i && ring[i]? == some (u,v)
def weights4 (profile : Nat) : Cost 4 Nat := fun u v =>
  if v = 3 then (if u = 0 then 9 else if u = 1 then 5 else 1)
  else if profile = 0 then 0 else if profile = 1 then 1 else 1 + u.val
def main : IO Unit := do
  for profile in List.range 3 do
    for mask in List.range 64 do
      let g := graph4 mask
      for s in [0,2] do
        let d := selectFT g (weights4 profile) s [0,1,2,3]
        IO.println s!"{profile}|{mask}|{s}|{d}"
