prelude
import Budget56
open Pure56 Fabric JointCover
def tiny : Tune 4 1 1 64 100000 :=
  ⟨4,1,0,2,12,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
def sample : List (Fin 4 × Fin 4) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
#eval splitGraph tiny []
#eval splitGraph tiny [(0,1),(1,2),(2,0)]
#eval splitGraph tiny [(0,1),(1,2),(2,3)]
#eval splitGraph tiny sample
#eval launch sample (by decide) (show 0<32 by decide) (show 1≤5 by decide) (show 1≤1 by decide)
#eval (List.range 64).map fun n =>
  let g := (sample.zipIdx.filter fun e => n.testBit e.2).map Prod.fst
  let z := splitGraph tiny g
  (z.1.length,z.2.length)
def larger : Tune 16 1 1 128 100000 :=
  ⟨16,1,0,4,16,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
def clique := (List.finRange 16).flatMap fun x => ((List.finRange 16).filter (x < ·)).map (Prod.mk x)
#eval let z := splitGraph larger clique; (z.1.length,z.2.length)
