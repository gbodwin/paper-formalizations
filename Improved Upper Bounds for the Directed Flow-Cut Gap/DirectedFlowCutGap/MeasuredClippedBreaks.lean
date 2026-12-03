import DirectedFlowCutGap.PotentialBandBreaks
import DirectedFlowCutGap.BinaryNaturalView
import DirectedFlowCutGap.BinaryDivision
import Batteries.Data.Vector.Lemmas

open scoped BigOperators

/-! A clipped coordinate contributes a breakpoint only in the interior.
Generate those representatives with binary subtraction and a range check. -/
namespace DirectedFlowCutGap.MeasuredClippedBreaks

open BinaryArithmetic (Bits value value_lt lessEqual lessEqual_spec)
open BinaryNaturalView (encode encode_value encode_bits encode_paid decode decode_value decode_paid)
open BinaryDivision (sub sub_spec)

def point (period : Bits) (coordinate : Nat) : Option Nat × Nat :=
  let raw := encode coordinate
  let aboveZero := lessEqual [true] raw.1
  let atEnd := lessEqual period raw.1
  if aboveZero.1 && !atEnd.1 then
    let moved := sub period raw.1
    let number := decode moved.1
    (some number.1,raw.2+aboveZero.2+atEnd.2+moved.2+number.2+8)
  else (none,raw.2+aboveZero.2+atEnd.2+4)

theorem point_value (period : Bits) (coordinate : Nat) (clipped : coordinate ≤ value period) :
    (point period coordinate).1 =
      let cutover := PotentialBandCut.breakpoint (value period) coordinate
      if cutover < value period then some cutover else none := by
  have positive : (lessEqual [true] (encode coordinate).1).1 = true ↔ 0 < coordinate := by
    rw [(lessEqual_spec _ _).1,encode_value]
    change 1 ≤ coordinate ↔ 0 < coordinate
    omega
  have atEnd : (lessEqual period (encode coordinate).1).1 = true ↔ value period ≤ coordinate := by
    rw [(lessEqual_spec _ _).1,encode_value]
  have gate :
      ((lessEqual [true] (encode coordinate).1).1 && !(lessEqual period (encode coordinate).1).1) = true ↔
        0 < coordinate ∧ coordinate < value period := by
    rw [Bool.and_eq_true,positive]
    rw [Bool.not_eq_true']
    rw [← Bool.not_eq_true,atEnd,not_le]
  unfold point
  dsimp only
  by_cases p : 0 < coordinate ∧ coordinate < value period
  · rw [ite_eq_left (gate.mpr p),decode_value,(sub_spec _ _).1,encode_value]
    unfold PotentialBandCut.breakpoint
    rw [Nat.mod_eq_of_lt p.2,ite_eq_left (by omega)]
  · rw [ite_eq_right (fun h => p (gate.mp h))]
    have endpoint : coordinate = 0 ∨ coordinate = value period := by omega
    rcases endpoint with rfl | atBoundary
    · simp [PotentialBandCut.breakpoint]
    · simp [PotentialBandCut.breakpoint,atBoundary]

def budget (width : Nat) : Nat :=
  32*(width+1)^2+256*(width+2)+42*(width+2)+8

theorem point_paid {period : Bits} {coordinate width : Nat}
    (periodWidth : period.length ≤ width) (clipped : coordinate ≤ value period) :
    (point period coordinate).2 ≤ budget width := by
  let raw := encode coordinate
  let moved := sub period raw.1
  have periodSize := (Nat.size_le.mpr (value_lt period)).trans periodWidth
  have coordSize := (Nat.size_le_size clipped).trans periodSize
  have rawFit : raw.1.length ≤ width := by
    simpa only [raw,encode_bits,Nat.size_eq_bits_len] using coordSize
  have firstFee := (encode_paid coordinate).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right coordSize 1) 2))
  have aboveFee := (lessEqual_spec [true] raw.1).2.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (max_le (show [true].length ≤ width+1 by simp)
      (rawFit.trans (Nat.le_succ _))) 1))
  have endFee := (lessEqual_spec period raw.1).2.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (max_le periodWidth rawFit) 1))
  have movedFit : moved.1.length ≤ width := by
    rw [(sub_spec period raw.1).2.1]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans periodSize
  have movedFee := (sub_spec period raw.1).2.2
  have outputFee := (decode_paid moved.1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right movedFit 1) 2))
  change raw.2 ≤ _ at firstFee
  change moved.2 ≤ _ at movedFee
  change (encode coordinate).1.length ≤ width at rawFit
  dsimp only [raw,moved] at firstFee aboveFee endFee movedFee outputFee
  unfold point budget
  dsimp only
  split <;> dsimp only <;> omega

private theorem point_some_iff (period : Bits) (coordinate r : Nat) (clipped : coordinate ≤ value period) :
    (point period coordinate).1 = some r ↔
      PotentialBandCut.breakpoint (value period) coordinate = r ∧ r < value period := by
  rw [point_value period coordinate clipped]
  dsimp only
  split
  · rename_i below
    simp only [Option.some.injEq]
    exact ⟨fun eq => ⟨eq,eq ▸ below⟩,And.left⟩
  · rename_i miss
    simp only [reduceCtorEq,false_iff]
    rintro ⟨same,inside⟩
    exact miss (same.symm ▸ inside)

/-- Produce a list of actual representatives with the same support as the
legacy family. A repeated breakpoint remains one entry per coordinate. -/
def points {k : Nat} (period : Bits) (coordinates : Fin k → Nat) : List Nat × Nat :=
  let calls := Vector.ofFn fun i => point period (coordinates i)
  (0::(List.finRange k).filterMap (fun i => (calls.get i).1),
    (∑ i : Fin k,(calls.get i).2)+k+4)

theorem points_value {k : Nat} (period : Bits) (coordinates : Fin k → Nat)
    (clipped : ∀ i, coordinates i ≤ value period) :
    (points period coordinates).1.toFinset = PotentialBandCut.breaks coordinates (value period) := by
  ext r
  simp only [points,List.mem_toFinset,List.mem_cons,List.mem_filterMap,Finset.mem_insert,
    PotentialBandCut.breaks,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,
    Function.comp_def,List.mem_finRange,Vector.get_ofFn,point_some_iff _ _ _ (clipped _)]
  tauto

theorem points_length {k : Nat} (period : Bits) (coordinates : Fin k → Nat) :
    (points period coordinates).1.length ≤ k+1 := by
  apply Nat.add_le_add_right _ 1
  exact (List.length_filterMap_le _ _).trans_eq List.length_finRange

theorem points_paid {k width : Nat} (period : Bits) (coordinates : Fin k → Nat)
    (periodWidth : period.length ≤ width) (clipped : ∀ i, coordinates i ≤ value period) :
    (points period coordinates).2 ≤ k*budget width+k+4 := by
  have all : (∑ i : Fin k,(point period (coordinates i)).2) ≤ k*budget width :=
    (Finset.sum_le_sum fun i _ => point_paid periodWidth (clipped i)).trans_eq (by simp)
  simpa only [points,Vector.get_ofFn] using Nat.add_le_add_right (Nat.add_le_add_right all k) 4

end DirectedFlowCutGap.MeasuredClippedBreaks
