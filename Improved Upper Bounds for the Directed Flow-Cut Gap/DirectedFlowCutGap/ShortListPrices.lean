import DirectedFlowCutGap.AutomaticDiscountFamily

/-! Compare a priced-cut algorithm against a short uniform list.
A nonzero coordinate of that list occurs with probability at least
the reciprocal of its length. -/
namespace DirectedFlowCutGap.ShortListPrices

open scoped BigOperators NNRat
variable {E : Type} [DecidableEq E]

noncomputable def freq (R : List (Finset E)) (e : E) : ℝ :=
  (R.countP (fun X => decide (e ∈ X)) : ℝ)/(R.length : ℝ)

structure Witness (P : Finset E → Prop) (x : E → ℚ≥0) (T : ℕ) (R : List (Finset E)) : Prop where
  pos : 0 < R.length
  short : R.length ≤ T
  valid : ∀ X ∈ R, P X
  bound : ∀ e, freq R e ≤ (x e : ℝ)

theorem freq_le_one {R : List (Finset E)} (pos : 0 < R.length) (e : E) :
    freq R e ≤ 1 := by
  rw [freq,div_le_iff₀ (Nat.cast_pos.mpr pos),one_mul]
  exact_mod_cast List.countP_le_length

theorem must_fit {P : Finset E → Prop} {x : E → ℚ≥0} {T : ℕ} {R : List (Finset E)}
    (h : Witness P x T R) {X : Finset E} (listed : X ∈ R) {e : E} (used : e ∈ X) :
    (T : ℚ≥0)⁻¹ ≤ x e := by
  have count : 0 < R.countP (fun Y => decide (e ∈ Y)) := by
    exact List.countP_pos_iff.mpr ⟨X,listed,decide_eq_true used⟩
  have hp : 0 < (R.length : ℝ) := Nat.cast_pos.mpr h.pos
  apply (NNRat.cast_le (K := ℝ)).mp
  rw [NNRat.cast_inv,NNRat.cast_natCast]
  apply le_trans (inv_anti₀ hp (Nat.cast_le.mpr h.short))
  refine le_trans ?_ (h.bound e)
  rw [freq,← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast count) hp.le

variable [Fintype E]

theorem total_price (R : List (Finset E)) (c : E → ℝ) :
    (R.map fun X => ∑ e ∈ X, c e).sum =
      ∑ e, c e * (R.countP (fun X => decide (e ∈ X)) : ℝ) := by
  induction R with
  | nil => simp
  | cons X R ih =>
    have cost : (∑ e ∈ X, c e) = ∑ e : E, if e ∈ X then c e else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [List.map_cons,List.sum_cons,ih,cost,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ X <;> simp [he,add_comm,mul_add]

omit [Fintype E] [DecidableEq E] in
private theorem all_expensive (R : List (Finset E)) (c : E → ℝ) (B : ℝ)
    (pos : 0 < R.length) (pricey : ∀ X ∈ R, B < ∑ e ∈ X, c e) :
    B * R.length < (R.map fun X => ∑ e ∈ X,c e).sum := by
  induction R with
  | nil => simp at pos
  | cons X R ih =>
    have fst := pricey X List.mem_cons_self
    cases R with
    | nil => simpa using fst
    | cons Y S =>
      have tail := ih (by simp) (fun Z mem => pricey Z (List.mem_cons_of_mem _ mem))
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm,
        List.map_cons,List.sum_cons]
      exact add_lt_add fst tail

theorem affordable {R : List (Finset E)} (pos : 0 < R.length) (u c : E → ℝ)
    (nonneg : ∀ e, 0 ≤ c e) (fits : ∀ e, freq R e ≤ u e) :
    ∃ X ∈ R, (∑ e ∈ X, c e) ≤ mwPotential u c := by
  by_contra! pricey
  have debt := all_expensive R c _ pos pricey
  rw [total_price,mwPotential,Finset.sum_mul] at debt
  apply debt.not_ge
  refine Finset.sum_le_sum fun e _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (Nat.cast_pos.mpr pos)).mp (fits e)) (nonneg e)

end DirectedFlowCutGap.ShortListPrices
