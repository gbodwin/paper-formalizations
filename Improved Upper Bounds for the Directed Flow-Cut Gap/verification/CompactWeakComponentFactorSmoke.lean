import DirectedFlowCutGap.CompactWeakComponentFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private def adjacency : Adjacency 7 :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    decide ((s.val < 3 ∧ (s.val+1)%3 = t.val) ∨ (3 ≤ s.val ∧ s.val < 5 ∧ s.val+1 = t.val))

private def weight (denom : Nat) (positive : denom ≠ 0) : Weights 7 :=
  let half : BinaryRational.Fraction := ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
  let cycle : BinaryRational.Fraction :=
    ⟨(1 : Nat).bits,denom.bits,by rw [BinaryArithmetic.value_bits]; exact Nat.pos_of_ne_zero positive⟩
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if adjacency[s.val][t.val] then if s.val < 3 then cycle else half else BinaryRational.zero

def main : IO Unit := do
  let empty : Adjacency 0 := #v[]
  unless CompactWeakComponentFactor.evaluate empty #v[] == 0 do
    throw (IO.userError "the empty graph should have factor zero")
  for (denom, expected) in [(2,2),(3,1)] do
    if positive : denom ≠ 0 then
      let w := weight denom positive
      unless CompactWeakComponentFactor.evaluate adjacency w == expected &&
          WeakComponentExactFactor.leastByComponent adjacency w == expected do
        throw (IO.userError "compact and isolated-padded component factors must agree")
  IO.println "PASS compact component spaces preserve exact factors with isolated vertices and on the empty graph"
  let joined : Adjacency 5 := Vector.ofFn fun s => Vector.ofFn fun t =>
    decide (s.val < 3 ∧ t.val = s.val+1)
  let half : BinaryRational.Fraction := ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
  let joinedWeights : Weights 5 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if joined[s.val][t.val] && s.val != 1 then half else BinaryRational.zero
  unless CompactWeakComponentFactor.evaluate joined joinedWeights == 1 do
    throw (IO.userError "component compaction lost a zero-weight connector on a demand path")
  IO.println "PASS compact component spaces preserve the threshold demand through a zero-weight connector"
