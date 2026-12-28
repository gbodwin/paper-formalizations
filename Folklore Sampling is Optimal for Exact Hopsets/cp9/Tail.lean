import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace BH.Source
open Real

theorem exp_margin (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    1-a ≤ exp (-(a+a^2/4)) := by
  let b := -(a/2+a^2/8)
  have eq : -(a+a^2/4) = b+b := by unfold b; ring
  rw [eq,Real.exp_add]
  have h : 0 ≤ b+1 := by unfold b; nlinarith
  apply le_trans _ (mul_self_le_mul_self h (Real.add_one_le_exp b))
  unfold b
  linarith only [mul_nonneg ha (sq_nonneg a),sq_nonneg (a^2)]

theorem tail (a n : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hn : 3 ≤ n) :
    (1-a)^⌊8*log n/a⌋₊ ≤ 1/n^8 := by
  let m := ⌊8*log n/a⌋₊
  have hn' : 0 < n := by linarith
  have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr hn')
  rw [Real.log_inv] at hx
  have hlog : 5 ≤ 8*log n := by
    have hi : n⁻¹ ≤ 1/3 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hn
    linarith
  have hf : 8*log n < ((m:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hm : 4 ≤ (m:ℝ)*a := by linarith
  apply (pow_le_pow_left₀ (sub_nonneg.mpr ha') (exp_margin a ha.le ha') m).trans
  rw [← Real.exp_nat_mul,one_div,← Real.exp_log (pow_pos hn' 8),← Real.exp_neg,
    Real.log_pow,Real.exp_le_exp]
  norm_num
  linarith only [hf,mul_le_mul_of_nonneg_right hm ha.le]

/-- X counts vertices, so X > z requires floor(z) successful continuations.
The sharpened exponential estimate absorbs this floor without changing 8. -/
theorem overlap_tail (a n : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hn : 3 ≤ n)
    (prob : ℕ → ℝ) (h₀ : prob 0 ≤ 1) (cond : ∀ i, prob (i+1) ≤ (1-a)*prob i) :
    prob ⌊8*log n/a⌋₊ ≤ 1/n^8 := by
  have aux (m : ℕ) : prob m ≤ (1-a)^m := by
    induction m with
    | zero => simpa using h₀
    | succ m ih =>
      rw [pow_succ']
      exact (cond m).trans (mul_le_mul_of_nonneg_left ih (by linarith))
  exact (aux _).trans (tail a n ha ha' hn)


open MeasureTheory Finset

def meet {Ω : Type} (S : Ω → Finset ℕ) (i m : ℕ) : Set Ω :=
  {ω | i ∈ S ω ∧ (∀ j ∈ S ω, i ≤ j) ∧ i+m ∈ S ω}

/-- Hazard bound for intersections. The fresh-step premise is in terms of
measures, so it also applies to null prefixes without conditional division. -/
theorem contiguous_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : ℕ) (S : Ω → Finset ℕ) (a n : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hn : 3 ≤ n)
    (bounded : ∀ ω, S ω ⊆ range L)
    (contig : ∀ ω i j k, i ∈ S ω → k ∈ S ω → i ≤ j → j ≤ k → j ∈ S ω)
    (hm : ∀ i m, MeasurableSet (meet S i m))
    (fresh : ∀ i m, i+m+1 < L →
        μ.real (meet S i m ∩ {ω | i+m+1 ∈ S ω}) ≤ (1-a)*μ.real (meet S i m)) :
    μ.real {ω | 8*log n/a < ((S ω).card:ℝ)} ≤ 1/n^8 := by
  let prob (m : ℕ) := ∑ i ∈ range L, μ.real (meet S i m)
  have total (m) : μ.real (⋃ i ∈ range L, meet S i m) = prob m := by
    apply measureReal_biUnion_finset _ (fun i _ => hm i m)
    rw [Set.pairwiseDisjoint_iff]
    rintro i _ j _ ⟨ω,hi,hj⟩
    exact le_antisymm (hi.2.1 j hj.1) (hj.2.1 i hi.1)
  have h₀ : prob 0 ≤ 1 := by rw [← total]; exact measureReal_le_one
  have cond (m : ℕ) : prob (m+1) ≤ (1-a)*prob m := by
    unfold prob
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hi : i+m+1 < L
    · apply le_trans (measureReal_mono _) (fresh i m hi)
      rintro ω ⟨h₁,h₂,h₃⟩
      exact ⟨⟨h₁,h₂,contig ω i (i+m) (i+(m+1)) h₁ h₃ (by omega) (by omega)⟩,h₃⟩
    · have eq : meet S i (m+1) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro ω h
        exact hi (mem_range.mp (bounded ω h.2.2))
      rw [eq,measureReal_empty]
      exact mul_nonneg (by linarith) measureReal_nonneg
  apply le_trans _ (overlap_tail a n ha ha' hn prob h₀ cond)
  rw [← total]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ω hw
  let z := ⌊8*log n/a⌋₊
  have ht : z < (S ω).card :=
    (Nat.floor_lt (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) ha.le)).mpr hw
  have ne := card_pos.mp (Nat.zero_le z |>.trans_lt ht)
  let i := (S ω).min' ne
  let k := (S ω).max' ne
  have hi : i ∈ S ω := min'_mem _ _
  have hk : k ∈ S ω := max'_mem _ _
  have lo : ∀ j ∈ S ω, i ≤ j := fun j hj => min'_le _ _ hj
  have size : (S ω).card ≤ (Icc i k).card :=
    card_le_card (fun j hj => mem_Icc.mpr ⟨lo j hj,le_max' _ _ hj⟩)
  rw [Nat.card_Icc] at size
  exact Set.mem_iUnion₂.mpr ⟨i,bounded ω hi,hi,lo,contig ω i (i+z) k hi hk (by omega) (by omega)⟩
end BH.Source
#print axioms BH.Source.contiguous_tail
#print axioms BH.Source.overlap_tail
