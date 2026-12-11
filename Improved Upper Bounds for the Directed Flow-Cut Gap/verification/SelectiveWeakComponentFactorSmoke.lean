import DirectedFlowCutGap.SelectiveWeakComponentFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open SelectiveWeakComponentFactor (evaluate)

private def adjacency : Adjacency 6 :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    decide ((s.val < 3 ∧ (s.val+1)%3 = t.val) ∨ (3 ≤ s.val ∧ s.val+1 = t.val))

private def weight (k : Nat) (positive : k ≠ 0) : Weights 6 :=
  let half : BinaryRational.Fraction := ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
  let cycle : BinaryRational.Fraction := ⟨(1 : Nat).bits,k.bits,by rw [BinaryArithmetic.value_bits]; exact Nat.pos_of_ne_zero positive⟩
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if adjacency[s.val][t.val] then if s.val < 3 then cycle else half else BinaryRational.zero

def main : IO Unit := do
  let two := evaluate adjacency (weight 2 (by decide))
  unless two.factor == 2 && two.searchedBlocks == 1 && !two.globalEmptyQuery do
    throw (IO.userError "the positive wide-block result must dominate the small component")
  IO.println "PASS the mixed odd-cycle instance returns factor two with one wide-block search and no global query"
  let one := evaluate adjacency (weight 3 (by decide))
  unless one.factor == 1 && one.searchedBlocks == 1 && one.globalEmptyQuery do
    throw (IO.userError "a zero wide-block result must query the original demand graph once")
  IO.println "PASS the mixed instance with a zero wide factor detects the small component's demand in one global query"
