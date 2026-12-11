import DirectedFlowCutGap.MachineRationalCyclePacking
import DirectedFlowCutGap.MeasuredRationalCycleFamily

/-! Feed the addressed rational pack directly to the addressed cycle family. -/
namespace DirectedFlowCutGap.AddressedRationalCycleFamily

open scoped NNReal NNRat
open BinaryArithmetic (value)
open BinaryRational (Fraction)
open MachineRationalCyclePacking (PackedWords pack pack_value)
open UniformCycleEdgeFactor (arc cycle)

private theorem packed {n : ℕ} (input : Vector Fraction n) {ready : PackedWords n}
    (found : (pack input).1 = some ready) :
    RationalCycleIntegerPacking.pack input = some ready.decode := by
  simpa only [found,Option.map_some] using (pack_value input).symm

private theorem positive_period {n : ℕ} [NeZero n] (input : Vector Fraction n) {ready : PackedWords n}
    (found : (pack input).1 = some ready) : 0 < value ready.denominator :=
  (RationalCycleIntegerPacking.pack_sound input (packed input found)).2.1

def family {n : ℕ} [NeZero n] (input : Vector Fraction n) : List (Finset (Fin n × Fin n)) × ℕ :=
  let integers := pack input
  match found : integers.1 with
  | none => ([∅],integers.2+1)
  | some ready =>
      let rendered := MeasuredWeightedCycleFamily.family ready.numerators ready.denominator (positive_period input found)
      (rendered.1,integers.2+rendered.2+1)

theorem family_value {n : ℕ} [NeZero n] (input : Vector Fraction n) :
    (family input).1 = (MeasuredRationalCycleFamily.family input).1 := by
  unfold family MeasuredRationalCycleFamily.family
  dsimp only
  split
  · rename_i absent
    have none : RationalCycleIntegerPacking.pack input = none := by
      simpa only [absent,Option.map_none] using (pack_value input).symm
    split <;> simp_all only [Option.some_ne_none]
  · rename_i ready found
    have some := packed input found
    split
    · simp_all only [reduceCtorEq]
    · rename_i reference refFound
      obtain rfl : reference = ready.decode := Option.some.inj (refFound.symm.trans some)
      rw [MeasuredWeightedCycleFamily.family_value,MeasuredRationalCycleFamily.fromPacked_value]
      rfl

theorem family_sound {n : ℕ} [NeZero n] (input : Vector Fraction n) :
    (0 < (family input).1.length ∧ (family input).1.length ≤ 2*(n+1)) ∧
    (∀ X ∈ (family input).1, X ⊆ graphEdges (cycle n) ∧
      IsIntegralEdgeCut (cycle n) X (edgeThresholdDemands (cycle n)
        (RationalWeightedCycleFamily.originalWeight (RationalCycleIntegerPacking.weights input)))) ∧
    ∀ i, (((family input).1.countP fun X => decide (arc i ∈ X)) : ℝ≥0)/(family input).1.length ≤
      4*(RationalCycleIntegerPacking.weights input i : ℝ≥0) := by
  rw [family_value]
  exact MeasuredRationalCycleFamily.family_sound input

def budget (count width : ℕ) : ℕ :=
  MachineRationalCyclePacking.budget count width+
    MeasuredWeightedCycleFamily.budget count (MachineRationalCyclePacking.packedWidth count width)+1

/-- Bounds the recorded word operations starting from decoded rational fields. -/
theorem family_paid {n width : ℕ} [NeZero n] (input : Vector Fraction n)
    (fits : ∀ i, (input.get i).num.length ≤ width ∧ (input.get i).den.length ≤ width) :
    (family input).2 ≤ budget n width := by
  obtain ⟨packPaid,outputFits⟩ := MachineRationalCyclePacking.pack_bounds input fits
  unfold family
  dsimp only
  split
  · unfold budget
    omega
  · rename_i ready found
    obtain ⟨periodFits,inputsFit⟩ := outputFits ready found
    have wordsFit (word : BinaryArithmetic.Bits) (seen : word ∈ ready.numerators.toList) :
        word.length ≤ MachineRationalCyclePacking.packedWidth n width := by
      obtain ⟨i,inside,rfl⟩ := Vector.getElem_of_mem (Vector.mem_toList_iff.mp seen)
      exact inputsFit ⟨i,inside⟩
    have rendered := MeasuredWeightedCycleFamily.family_paid ready.numerators ready.denominator
      (positive_period input found) periodFits wordsFit
    exact Nat.add_le_add_right (Nat.add_le_add packPaid rendered) 1

end DirectedFlowCutGap.AddressedRationalCycleFamily
