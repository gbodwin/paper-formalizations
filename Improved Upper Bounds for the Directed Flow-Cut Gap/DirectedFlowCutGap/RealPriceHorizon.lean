import DirectedFlowCutGap.RealCutPriceLaw

/-! From an all-price condition at denominator k to a uniform family
at denominator ceil(k log(k m)) + 1 for m coordinates. -/
namespace DirectedFlowCutGap.RealPriceHorizon
open RealCutPriceLaw (Feasible kept bounds truncate)
open WeakDecomposition (family_of_positive_floor)
variable {E : Type} [Fintype E]

noncomputable def length (k m : ℕ) :=
  ⌈(k : ℝ) * Real.log ((m : ℝ)*k)⌉₊ + 1

theorem enough {u : E → ℝ} {k : ℕ} (hu : ∀ e, 0 ≤ u e) (hk : 0 < k)
    (hm : 0 < Fintype.card E) :
    Real.log ((∑ e, max (k : ℝ)⁻¹ (kept u k e)) / (k : ℝ)⁻¹) ≤
      (k : ℝ)⁻¹ * (length k (Fintype.card E) : ℝ) := by
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have one : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  let S := ∑ e, max (k : ℝ)⁻¹ (kept u k e)
  have total : S ≤ (Fintype.card E : ℝ) := calc
    _ ≤ ∑ _e : E, (1 : ℝ) :=
      Finset.sum_le_sum fun e _ => max_le one (bounds hk hu e).2.2.1
    _ = _ := by simp
  have nonempty : (Finset.univ : Finset E).Nonempty := Finset.univ_nonempty_iff.mpr
    (Fintype.card_pos_iff.mp hm)
  have pos : 0 < S := Finset.sum_pos (fun _ _ => (inv_pos.mpr hp).trans_le (le_max_left ..)) nonempty
  rw [div_inv_eq_mul]
  refine (Real.log_le_log (mul_pos pos hp)
    (mul_le_mul_of_nonneg_right total hp.le)).trans ?_
  rw [← div_eq_inv_mul,le_div_iff₀ hp,mul_comm]
  unfold length
  rw [Nat.cast_add,Nat.cast_one]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

variable [DecidableEq E]
theorem sufficient {P : Finset E → Prop} {u : E → ℝ} {k : ℕ}
    (hu : ∀ e, 0 ≤ u e) (hk : 0 < k) (hm : 0 < Fintype.card E)
    (ok : Feasible P u k) :
    let T := length k (Fintype.card E)
    ∃ X : Fin T → Finset E, (∀ i, P (X i)) ∧
      (∀ i e, e ∈ X i → (k : ℝ)⁻¹ ≤ u e) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 4*u e := by
  have pos : 0 < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hk)
  obtain ⟨X,valid,supported,law⟩ := family_of_positive_floor (kept u k) 1
    (k : ℝ)⁻¹ (k : ℝ)⁻¹ P (fun e => (bounds hk hu e).1) zero_lt_one pos pos
    (fun e => (bounds hk hu e).2.2.2) (by rw [mul_one])
    (fun c hc => by simpa only [one_mul] using truncate ok c hc)
    _ (Nat.zero_lt_succ _) (enough hu hk hm)
  refine ⟨X,valid,fun i e member => ((bounds hk hu e).2.2.2 (supported i e member)).trans
    (bounds hk hu e).2.1,fun e => (law e).trans ?_⟩
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (bounds hk hu e).2.1 (by norm_num)

end DirectedFlowCutGap.RealPriceHorizon
