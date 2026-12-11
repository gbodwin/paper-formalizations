import DirectedFlowCutGap.MachineShiftedPrefixBucket
import DirectedFlowCutGap.WeightedCycleThresholdCut

/-! Emit the arcs whose retained prefix buckets increase. The addressed
word calls operate on the same bucket words used by the output mask. -/
namespace DirectedFlowCutGap.MachineCycleCutEmission

open scoped BigOperators
open BinaryArithmetic (Bits value)
open BinaryDivision (Division)
open UniformCycleEdgeFactor (indexedArc)
open MachineNaturalCompare (runWords runWords_spec wordBudget wordBudget_mono)
open MachineShiftedPrefixBucket (bucket bucket_value bucket_width bucket_paid)

private def buckets {n : ℕ} (period shift : Bits) (stored : Vector Division (n+1)) : Vector (Bits × ℕ) (n+1) :=
  Vector.ofFn fun i =>
    let position := stored.get i
    bucket period shift position.quotient position.remainder

private def markers {n : ℕ} (shifted : Vector (Bits × ℕ) (n+1)) : Vector (Bool × ℕ) n :=
  Vector.ofFn fun i => runWords (shifted.get i.succ).1 (shifted.get i.castSucc).1

def emit {n : ℕ} [NeZero n] (period shift : Bits) (stored : Vector Division (n+1)) : Finset (Fin n × Fin n) × ℕ :=
  let shifted := buckets period shift stored
  let edges := markers shifted
  let cut := (Finset.univ.filter fun i => !(edges.get i).1).map (indexedArc n)
  (cut,(∑ i : Fin (n+1), (shifted.get i).2)+(∑ i : Fin n, (edges.get i).2)+n+1)

theorem emit_value {n : ℕ} [NeZero n] (period shift : Bits) (stored : Vector Division (n+1))
    (positive : 0 < value period) (inside : value shift < value period) (weights : Fin n → ℕ)
    (quotients : ∀ i, value (stored.get i).quotient = WeightedCycleThresholdCut.mass weights i.val/value period)
    (remainders : ∀ i, value (stored.get i).remainder = WeightedCycleThresholdCut.mass weights i.val%value period) :
    (emit period shift stored).1 = WeightedCycleThresholdCut.cut weights (value period) (value shift) := by
  have lane (i : Fin (n+1)) : value ((buckets period shift stored).get i).1 =
      (WeightedCycleThresholdCut.mass weights i.val+value shift)/value period := by
    simp only [buckets,Vector.get_ofFn,bucket_value,quotients,remainders]
    rw [Nat.add_div positive,Nat.div_eq_of_lt inside,Nat.mod_eq_of_lt inside]
    simp only [Nat.add_zero]
  unfold emit WeightedCycleThresholdCut.cut
  apply congrArg (Finset.map (indexedArc n))
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,markers,Vector.get_ofFn]
  have comparison : (runWords ((buckets period shift stored).get i.succ).1
      ((buckets period shift stored).get i.castSucc).1).1 = true ↔
      value ((buckets period shift stored).get i.succ).1 ≤ value ((buckets period shift stored).get i.castSucc).1 := by
    rw [(runWords_spec _ _).1]
    exact (BinaryArithmetic.lessEqual_spec _ _).1
  have negated (flag : Bool) : (!flag) = true ↔ ¬ flag = true := by cases flag <;> decide
  rw [negated,comparison,lane,lane]
  exact not_le

def budget (n width : ℕ) : ℕ :=
  (n+1)*MachineShiftedPrefixBucket.budget width+n*wordBudget (2*(width+1))+n+1

theorem emit_paid {n width : ℕ} [NeZero n] (period shift : Bits) (stored : Vector Division (n+1))
    (positive : 1 ≤ width) (periodFits : period.length ≤ width) (shiftFits : shift.length ≤ width)
    (quotients : ∀ i, (stored.get i).quotient.length ≤ width) (remainders : ∀ i, (stored.get i).remainder.length ≤ width) :
    (emit period shift stored).2 ≤ budget n width := by
  let shifted := buckets period shift stored
  have eachWidth (i : Fin (n+1)) : ((shifted.get i).1).length ≤ width+1 := by
    simp only [shifted,buckets,Vector.get_ofFn]
    exact bucket_width _ _ _ _ positive (quotients i)
  have eachBucket (i : Fin (n+1)) : (shifted.get i).2 ≤ MachineShiftedPrefixBucket.budget width := by
    simp only [shifted,buckets,Vector.get_ofFn]
    exact bucket_paid _ _ _ _ periodFits shiftFits (quotients i) (remainders i)
  have eachCompare (i : Fin n) : ((markers shifted).get i).2 ≤ wordBudget (2*(width+1)) := by
    simp only [markers,Vector.get_ofFn]
    exact (runWords_spec _ _).2.trans
      (wordBudget_mono (by have left := eachWidth i.succ; have right := eachWidth i.castSucc; omega))
  have sumBuckets : (∑ i : Fin (n+1), (shifted.get i).2) ≤ (n+1)*MachineShiftedPrefixBucket.budget width := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n+1)))) => eachBucket i)
  have sumCompares : (∑ i : Fin n, ((markers shifted).get i).2) ≤ n*wordBudget (2*(width+1)) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => eachCompare i)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add sumBuckets sumCompares) n) 1

end DirectedFlowCutGap.MachineCycleCutEmission
