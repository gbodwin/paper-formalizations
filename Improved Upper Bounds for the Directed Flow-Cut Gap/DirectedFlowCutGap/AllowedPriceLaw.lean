import DirectedFlowCutGap.BinaryJointDraw

/-! A short-list search can also compete against the full priced-cut
condition with a hard lower cutoff, without a short uniform witness. -/
namespace DirectedFlowCutGap.AllowedPriceLaw

open scoped BigOperators NNRat
open ShortListPlay (Allowed prices)
variable {E : Type} [Fintype E]

def Feasible (P : Finset E → Prop) (x : E → ℚ≥0) (T : ℕ) : Prop :=
  ∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
    ∃ X, Allowed P x T X ∧ (∑ e ∈ X, c e) ≤ mwPotential (fun e => (x e : ℝ)) c

theorem mono {P : Finset E → Prop} {x y : E → ℚ≥0} {T : ℕ}
    (h : Feasible P x T) (le : ∀ e, x e ≤ y e) : Feasible P y T := by
  intro c hc
  obtain ⟨X,⟨ok,fit⟩,cheap⟩ := h c hc
  exact ⟨X,⟨ok,fun e he => (fit e he).trans (le e)⟩,cheap.trans
    (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (NNRat.cast_le.mpr (le e)) (hc e))⟩

theorem capped {P : Finset E → Prop} {x : E → ℚ≥0} {T : ℕ}
    (h : Feasible P x T) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ X, Allowed P x T X ∧ (∑ e ∈ X, c e) ≤ mwPotential (fun e => (prices x T e : ℝ)) c := by
  let low (e : E) := if x e ≤ 1 then c e else 0
  let high (e : E) := if x e ≤ 1 then 0 else c e
  have nn (e : E) : 0 ≤ low e := by unfold low; split <;> simp [hc]
  have large (e : E) : 0 ≤ high e := by unfold high; split <;> simp [hc]
  obtain ⟨X,ok,fee⟩ := h low nn
  refine ⟨X,ok,?_⟩
  calc
    _ = (∑ e ∈ X, low e) + ∑ e ∈ X, high e := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by by_cases a : x e ≤ 1 <;> simp [low,high,a]
    _ ≤ mwPotential (fun e => (x e : ℝ)) low + ∑ e, high e :=
      add_le_add fee (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => large e))
    _ ≤ _ := by
      rw [mwPotential,← Finset.sum_add_distrib,mwPotential]
      refine Finset.sum_le_sum fun e _ => ?_
      have cost := mul_le_mul_of_nonneg_left
        (NNRat.cast_le (K := ℝ) |>.mpr (show min 1 (x e) ≤ prices x T e from le_max_right ..)) (hc e)
      by_cases a : x e ≤ 1
      · simpa only [low,high,a,ite_true,add_zero,min_eq_right a] using cost
      · simpa only [low,high,a,ite_false,zero_mul,zero_add,min_eq_left (le_of_not_ge a),
          NNRat.cast_one,mul_one] using cost

end DirectedFlowCutGap.AllowedPriceLaw
