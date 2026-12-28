import Projection
import Intersections
namespace BH.Source
open Finset MeasureTheory

open Classical in
/-- For actual successors use this when all candidate edges fit.
Otherwise the event counts separation of proposals or termination. -/
theorem split_or_stop {V : Type} (j k q : ℕ) (hj : j < k) (hk : k < q)
    (next : ℕ → Bool → Option V)
    (distinct : ∀ i < q-1, ∀ x, next i true = some x → next i false ≠ some x) :
    let S := (range (q-1)).filter fun i => ∀ x, next i (decide (i < j)) = some x →
        next i (decide (i < k)) ≠ some x
    (k-j:ℝ)/q ≤ (S.card:ℝ)/(q-1) := by
  classical
  dsimp only
  apply le_trans (lemma10 j k q hj hk).2
  have hq : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi,ne⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  intro x h₁ h₂
  have di := distinct i (mem_range.mp hi) x
  cases a : decide (i < j) <;> cases b : decide (i < k) <;> simp only [a,b] at ne h₁ h₂ <;> grind

/-- First take the overlap estimate on the unconditioned experiment.
Intersect the simultaneous event with survival only at the end. -/
theorem simultaneous {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : Set Ω) (mass : 1/2 ≤ μ.real good)
    (bad : I → Set Ω) (T : Finset I) (n : ℕ) (hn : 3 ≤ n) (ht : T.card ≤ n^4)
    (tail : ∀ i ∈ T, μ.real (bad i) ≤ 1/(n:ℝ)^8) :
    ∃ ω ∈ good, ∀ i ∈ T, ω ∉ bad i := by
  by_contra! h
  have sub : good ⊆ ⋃ i ∈ T, bad i := by
    intro ω hw
    obtain ⟨i,hi,b⟩ := h ω hw
    exact Set.mem_iUnion₂.mpr ⟨i,hi,b⟩
  have ub := ((measureReal_mono sub (measure_ne_top μ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans (sum_le_sum tail)
  rw [sum_const,nsmul_eq_mul] at ub
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have high : (2:ℝ) < (n:ℝ)^4 := by linarith [pow_le_pow_left₀ (by norm_num) hn' 4]
  have pos : (0:ℝ) < n := by linarith
  have c : (T.card:ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast ht
  have small : (T.card:ℝ) * (1/(n:ℝ)^8) < 1/2 := by
    rw [←mul_div_assoc,mul_one]
    apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith only [c,mul_lt_mul_of_pos_right high (pow_pos pos 4)]
  exact (not_lt_of_ge mass) (ub.trans_lt small)
end BH.Source
#print axioms BH.Source.split_or_stop
#print axioms BH.Source.simultaneous
