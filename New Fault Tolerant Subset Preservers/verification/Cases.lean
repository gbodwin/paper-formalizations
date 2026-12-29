import SubsetFT
open SubsetFT SubsetFT.Rect
def arcs : List (Fin 4 × Fin 4) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def scenario (mask : Nat) (dir : Bool) : Matrix 4 :=
  fun u v => (List.range 6).any fun i =>
    mask.testBit i && (arcs[i]? == some (u,v) || (!dir && arcs[i]? == some (v,u)))
def queries4 : List (Hit.V 4 × Hit.V 4) := [([0],[3]),([0,1],[1,2,3]),([3], [0,2]),([], [1])]
def main : IO Unit := do
  for dir in [true,false] do
    for mask in List.range 64 do
      for (s,t) in queries4 do
        let g := scenario mask dir
        let d := output dir g s t
        let h := result dir g s t
        let actual := (cross (List.finRange 4) (List.finRange 4)).filter fun p => h p.1 p.2
        IO.println s!"{dir}|{mask}|{s}|{t}|{d}|{actual}"
