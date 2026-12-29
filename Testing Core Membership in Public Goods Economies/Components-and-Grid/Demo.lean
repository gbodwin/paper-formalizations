import PublicGoods.NoCondition
set_option autoImplicit false
open PublicGoods.Grid

/-- Integer comparison for the companion family, with ε=1/m. -/
def compareGrid (b m k : ℕ) (noisy : Bool) : Probe Bool := fun d i =>
  decide (2*m*(2*(k-d i)) > 2*m*(b*(k-d (!i))) + if noisy then (2+b)*k else 0)

def main : IO Unit := do
  for b in [1,2,4] do
    for m in List.range' 2 11 do
      for noisy in [false,true] do
        let k := if noisy then 2*m else m
        let (rounds,witness) := decideGap (compareGrid b m k noisy) k
        let x := witness.getD (fun _ => 0)
        IO.println s!"{b} {m} {noisy} {rounds} {x false} {x true} {witness.isSome}"
