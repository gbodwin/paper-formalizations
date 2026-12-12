import DirectedFlowCutGap.AllowedPriceLaw

/-! The rational price recurrence works with the real price condition. -/
namespace DirectedFlowCutGap.AllowedPricePlay
open scoped NNRat
open ShortListPlay (prices play rounds length Allowed)
open ShortListPrices (freq)
open RationalWeakFamily (edgeRounds_pos edge_floor_horizon_le)
open AllowedPriceLaw (Feasible capped)
variable {E : Type} [Fintype E] [DecidableEq E]

theorem play_spec {P : Finset E → Prop} {x : E → ℚ≥0} {T : ℕ}
    (ht : 0 < T) (h : Feasible P x T) (card : Fintype.card E ≤ T*T)
    (pick : (E → ℚ≥0) → Finset E)
    (best : ∀ c Y, Allowed P x T Y →
      Allowed P x T (pick c) ∧ (∑ e ∈ pick c, c e) ≤ ∑ e ∈ Y, c e) :
    let L := play x T pick
    (∀ X ∈ L, Allowed P x T X) ∧ ∀ e, freq L e ≤ 4*(x e : ℝ) := by
  let u := prices x T
  let W := (T : ℚ≥0)*T
  have hp : 0 < (T : ℚ≥0) := Nat.cast_pos.mpr ht
  have mass : (∑ e, min 1 (x e)) ≤ 2*W := by
    calc
      _ ≤ ∑ _ : E, (1 : ℚ≥0) := Finset.sum_le_sum fun e _ => min_le_left ..
      _ = (Fintype.card E : ℚ≥0) := by simp
      _ ≤ W := by unfold W; exact_mod_cast card
      _ ≤ 2*W := by rw [two_mul]; exact le_add_of_nonneg_right zero_le
  have rational (c : E → ℚ≥0) :
      Allowed P x T (pick c) ∧ (∑ e ∈ pick c,c e) ≤ 1 * ∑ e,c e*u e := by
    obtain ⟨Y,legal,fee⟩ := capped h (fun e => (c e : ℝ)) (fun _ => NNRat.cast_nonneg _)
    obtain ⟨ok,lower⟩ := best c Y legal
    refine ⟨ok,lower.trans ?_⟩
    rw [one_mul,← NNRat.cast_le (K:=ℝ)]
    simpa only [NNRat.cast_sum,NNRat.cast_mul,mwPotential,u] using fee
  have real (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
      ∃ X, Allowed P x T X ∧ (∑ e ∈ X,c e) ≤ ((1 : ℚ≥0) : ℝ) *
        mwPotential (fun e => (u e : ℝ)) c := by
    simpa only [NNRat.cast_one,one_mul,u] using capped h c hc
  have scale (e : E) : (2*(T : ℚ≥0))⁻¹ ≤ u e * 1 := by
    rw [mul_one]
    exact (inv_anti₀ hp (by rw [two_mul]; exact le_add_of_nonneg_right zero_le :
      (T : ℚ≥0) ≤ 2*T)).trans (le_max_left ..)
  obtain ⟨valid,bound⟩ := RationalWeakFamily.run_spec u 1 ((2*(T : ℚ≥0))⁻¹) (Allowed P x T)
    pick (fun _ => (inv_pos.mpr hp).trans_le (le_max_left ..)) zero_lt_one (by positivity)
    scale rational real (rounds T) (edge_floor_horizon_le ht card _ W mass)
  refine ⟨valid,fun e => ?_⟩
  by_cases fits : (T : ℚ≥0)⁻¹ ≤ x e
  · have below : u e ≤ x e := max_le fits (min_le_right ..)
    rw [freq,length]
    have b := (div_le_iff₀ (Nat.cast_pos.mpr (edgeRounds_pos T W) : 0 < (rounds T : ℝ))).mpr (bound e)
    rw [NNRat.cast_one,mul_one] at b
    exact b.trans (mul_le_mul_of_nonneg_left (NNRat.cast_le.mpr below) (by norm_num))
  · have absent : (play x T pick).countP (fun X => decide (e ∈ X)) = 0 := by
      apply List.countP_eq_zero.mpr
      exact fun X listed present => fits ((valid X listed).2 e (of_decide_eq_true present))
    rw [freq,absent,Nat.cast_zero,zero_div]
    positivity

end DirectedFlowCutGap.AllowedPricePlay
