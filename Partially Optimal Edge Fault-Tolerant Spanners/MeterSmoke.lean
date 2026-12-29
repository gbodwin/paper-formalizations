import PartialEFT
open PartialEFT Meter Finset

def weights (i : ℕ) (e : Fin 5) : ℕ :=
  match i with
  | 0 => 1
  | 1 => 0
  | 2 => ([3,0,1,1,2] : List ℕ).get e
  | 3 => ([0,4,0,0,3] : List ℕ).get e
  | 4 => 5-e.val
  | _ => ([2,8,5,3,0] : List ℕ).get e

def reference {V E : Type} [LinearOrder V] [Fintype V] [LinearOrder E]
    (G : Graph V E) (k f : ℕ) (L : List E) :=
  (G.run (2*k-1) f L.toFinset).1.sort (· ≤ ·)

def trial (mask k f i : ℕ) :=
  let A : List (Fin 4) := [2,3,1,2,0]
  let L := ([4,1,2,0,3,4,2] : List (Fin 5)).filter (fun e => mask.testBit e.val)
  let w := weights i
  let z := weighted demo w A L k f
  letI := natOrder w
  let ref := reference demo k f L
  (mask,k,f,i,z.1.map Fin.val,ref.map Fin.val,z.2)

#eval do
  for mask in [:32] do
    for k in [1,2,3,1000000] do
      for f in [0,1,2,5,1000000] do
        for i in [:6] do
          IO.println (repr (trial mask k f i))
