import PartialEFT
open PartialEFT Finset
def sample (mask : ℕ) := (univ : Finset (Fin 5)).filter (fun e => mask.testBit e.val)
def execute (mask k f : ℕ) :=
  let z := demo.run (2*k-1) f (sample mask)
  (mask,k,f,(z.1.sort (· ≤ ·)).map Fin.val,z.2,demo.visits (2*k-1) f (sample mask))
#eval do
  for mask in [:32] do
    for k in [1,2,3,10] do
      for f in [0,1,2,5,100] do
        IO.println (repr (execute mask k f))
