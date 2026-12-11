import DirectedFlowCutGap.RationalCycleIntegerPacking
import DirectedFlowCutGap.MeasuredWeightedCycleFamily

/-! Use the compact integer pack and the measured cycle constructor.
The recorded ledger starts at encoding the packed integer fields. -/
namespace DirectedFlowCutGap.MeasuredRationalCycleFamily

open scoped NNReal NNRat BigOperators
open BinaryArithmetic (Bits value)
open BinaryRational (Fraction)
open RationalCycleIntegerPacking (Packed pack weights pack_sound)
open UniformCycleEdgeFactor (cycle arc)
open WeightedCycleThresholdCut (scaledWeight shortFamily)

private theorem encoded_value (k : ℕ) : value (DirectNaturalView.encode k).1 = k := by
  rw [DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]

private theorem encoded_fit {k width : ℕ} (fits : k.size ≤ width) : (DirectNaturalView.encode k).1.length ≤ width := by
  simpa only [DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using fits

private theorem encoded_paid {k width : ℕ} (fits : k.size ≤ width) : (DirectNaturalView.encode k).2 ≤ 16*(width+1)^2 := by
  rw [DirectNaturalView.encode_eq]
  exact (BinaryNaturalView.encode_paid k).trans (by gcongr)

def fromPacked {n : ℕ} [NeZero n] (ready : Packed n) (positive : 0 < ready.denominator) : List (Finset (Fin n × Fin n)) × ℕ :=
  let period := DirectNaturalView.encode ready.denominator
  let words : Vector (Bits × ℕ) n := Vector.ofFn fun i => DirectNaturalView.encode (ready.numerator i)
  let printed := MeasuredWeightedCycleFamily.family (words.map Prod.fst) period.1 (by rw [encoded_value]; exact positive)
  (printed.1,period.2+(∑ i : Fin n, (words.get i).2)+printed.2+n+2)

theorem fromPacked_value {n : ℕ} [NeZero n] (ready : Packed n) (positive : 0 < ready.denominator) :
    (fromPacked ready positive).1 = shortFamily ready.numerator ready.denominator := by
  unfold fromPacked
  dsimp only
  rw [MeasuredWeightedCycleFamily.family_value,encoded_value]
  congr 1
  funext i
  simp only [Vector.get_map,Vector.get_ofFn,encoded_value]

def packedBudget (count width : ℕ) : ℕ :=
  16*(width+1)^2+count*(16*(width+1)^2)+MeasuredWeightedCycleFamily.budget count width+count+2

theorem fromPacked_paid {n width : ℕ} [NeZero n] (ready : Packed n) (positive : 0 < ready.denominator)
    (periodFits : ready.denominator.size ≤ width) (inputsFit : ∀ i, (ready.numerator i).size ≤ width) :
    (fromPacked ready positive).2 ≤ packedBudget n width := by
  let enc : Vector (Bits × ℕ) n := Vector.ofFn fun i => DirectNaturalView.encode (ready.numerator i)
  have encode : (∑ i : Fin n, (enc.get i).2) ≤ n*(16*(width+1)^2) := by
    calc
      _ ≤ ∑ _i : Fin n, 16*(width+1)^2 := Finset.sum_le_sum fun i _ => by
        simp only [enc,Vector.get_ofFn]
        exact encoded_paid (inputsFit i)
      _ = _ := by simp
  have wordsFit (word : Bits) (seen : word ∈ (enc.map Prod.fst).toList) : word.length ≤ width := by
    simp only [enc,Vector.toList_map,Vector.toList_ofFn,List.map_ofFn,List.mem_ofFn] at seen
    obtain ⟨i,rfl⟩ := seen
    exact encoded_fit (inputsFit i)
  unfold fromPacked packedBudget
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (encoded_paid periodFits) encode)
    (MeasuredWeightedCycleFamily.family_paid _ _ _ (encoded_fit periodFits) wordsFit)) n) 2

def family {n : ℕ} [NeZero n] (input : Vector Fraction n) : List (Finset (Fin n × Fin n)) × ℕ :=
  match found : pack input with
  | none => ([∅],1)
  | some ready => fromPacked ready (pack_sound input found).2.1

theorem family_sound {n : ℕ} [NeZero n] (input : Vector Fraction n) :
    (0 < (family input).1.length ∧ (family input).1.length ≤ 2*(n+1)) ∧
    (∀ X ∈ (family input).1, X ⊆ graphEdges (cycle n) ∧
      IsIntegralEdgeCut (cycle n) X (edgeThresholdDemands (cycle n) (RationalWeightedCycleFamily.originalWeight (weights input)))) ∧
    ∀ i, (((family input).1.countP fun X => decide (arc i ∈ X)) : ℝ≥0)/(family input).1.length ≤
      4*(weights input i : ℝ≥0) := by
  unfold family
  split
  · rename_i absent
    have small := (RationalCycleIntegerPacking.pack_none input).mp absent
    have same : RationalWeightedCycleFamily.family (weights input) = [∅] := by
      unfold RationalWeightedCycleFamily.family
      simp only [ite_eq_left small]
    refine ⟨?_,?_,?_⟩
    · rw [← same]
      exact RationalWeightedCycleFamily.family_horizon _
    · rw [← same]
      exact fun _ included => RationalWeightedCycleFamily.family_valid _ included
    · intro i
      simp
  · rename_i ready found
    have ⟨large,positive,aligned,scaleEq⟩ := pack_sound input found
    have ⟨low,high⟩ := RationalWeightedCycleFamily.scale_bounds (weights input) large
    have scaled (e : Fin n × Fin n) : scaledWeight ready.numerator ready.denominator e =
        (RationalWeightedCycleFamily.scale (weights input) : ℝ≥0)*weights input e.1 := by
      have lifted := congrArg (fun q : ℚ≥0 => (q : ℝ≥0)) (scaleEq e.1)
      simpa only [scaledWeight,NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_mul] using lifted
    have comparison (e : Fin n × Fin n) : RationalWeightedCycleFamily.originalWeight (weights input) e ≤
        scaledWeight ready.numerator ready.denominator e := by
      rw [scaled]
      exact le_mul_of_one_le_left' (by exact_mod_cast low)
    rw [fromPacked_value]
    refine ⟨WeightedCycleThresholdCut.short_horizon _ positive,?_,?_⟩
    · intro X included
      obtain ⟨actual,valid⟩ := WeightedCycleThresholdCut.short_valid _ positive aligned included
      refine ⟨actual,fun s t demand p => valid s t ((coe_le_edgeDistance_iff _ _ s t 1).mpr ?_) p⟩
      intro q
      have original := (coe_le_edgeDistance_iff _ _ s t 1).mp demand q
      exact original.trans (Finset.sum_le_sum fun e _ => comparison e)
    · intro i
      have margin := WeightedCycleThresholdCut.short_marginal _ positive aligned i
      dsimp only at margin
      rw [scaled] at margin
      simp only [arc] at margin
      have cap : (RationalWeightedCycleFamily.scale (weights input) : ℝ≥0) ≤ 2 := by exact_mod_cast high
      refine margin.trans ?_
      calc
        _ ≤ 2*(2*(weights input i : ℝ≥0)) := by gcongr
        _ = _ := by ring

end DirectedFlowCutGap.MeasuredRationalCycleFamily
