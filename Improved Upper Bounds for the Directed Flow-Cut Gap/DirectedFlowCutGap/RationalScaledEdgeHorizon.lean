import DirectedFlowCutGap.RationalWeakHorizon

/-! The rational edge recurrence can choose a floor and horizon from an
upper bound on the size of the ground set. -/
namespace DirectedFlowCutGap.RationalWeakFamily

open scoped BigOperators NNRat

theorem edge_floor_horizon_le {E : Type} [Fintype E] {n : ℕ} (hn : 0 < n)
    (card : Fintype.card E ≤ n * n) (w : E → ℚ≥0) (W : ℚ≥0)
    (hw : (∑ e, w e) ≤ 2 * W) (e : E) :
    let floor := fun i => max ((n : ℚ≥0)⁻¹) (w i)
    let η := (2 * (n : ℚ≥0))⁻¹
    Real.log ((∑ a, (floor a : ℝ)) / (floor e : ℝ)) ≤ (η : ℝ) * (edgeRounds n W : ℝ) := by
  let N := (n : ℝ)
  let δ := N⁻¹
  let u := fun e => max δ (w e : ℝ)
  have hN : 0 < N := by
    change 0 < (n : ℝ)
    exact_mod_cast hn
  have hδ : 0 < δ := inv_pos.mpr hN
  have hu (a : E) : δ ≤ u a := le_max_left _ _
  have weightSum : (∑ e, (w e : ℝ)) ≤ 2 * (W : ℝ) := by
    simpa only [NNRat.cast_sum, NNRat.cast_mul, NNRat.cast_ofNat] using
      (NNRat.cast_le (K := ℝ)).2 hw
  have count : (Fintype.card E : ℝ) ≤ N * N := by
    dsimp [N]
    exact_mod_cast card
  have floorSum : (Fintype.card E : ℝ) * δ ≤ N := by
    refine (mul_le_mul_of_nonneg_right count hδ.le).trans_eq ?_
    dsimp [δ]
    field_simp
  have sumBound : (∑ a, u a) ≤ 2 * (W : ℝ) + N := by
    calc
      _ ≤ ∑ a, ((w a : ℝ) + δ) := by
        refine Finset.sum_le_sum fun a _ => max_le ?_ ?_
        · exact le_add_of_nonneg_left (NNRat.cast_nonneg (w a))
        · exact le_add_of_nonneg_right hδ.le
      _ = (∑ a, (w a : ℝ)) + (Fintype.card E : ℝ) * δ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := add_le_add weightSum floorSum
  have massPos : 0 < ∑ a, u a := hδ.trans_le ((hu e).trans
    (Finset.single_le_sum (fun a _ => hδ.le.trans (hu a)) (Finset.mem_univ e)))
  have ratio : (∑ a, u a) / u e ≤ (edgeMagnitude n W : ℝ) := by
    calc
      _ ≤ (∑ a, u a) / δ := div_le_div_of_nonneg_left massPos.le hδ (hu e)
      _ ≤ (2 * (W : ℝ) + N) / δ := div_le_div_of_nonneg_right sumBound hδ.le
      _ = (edgeMagnitude n W : ℝ) := by
        simp only [edgeMagnitude, NNRat.cast_mul, NNRat.cast_add, NNRat.cast_ofNat,
          NNRat.cast_natCast, δ, div_inv_eq_mul]
        change (2 * (W : ℝ) + N) * N = N * (2 * (W : ℝ) + N)
        exact mul_comm _ _
  have logged := (Real.log_le_log (div_pos massPos (hδ.trans_le (hu e))) ratio).trans (edgeRounds_log hn W)
  simpa only [NNRat.cast_inv, NNRat.cast_mul, NNRat.cast_max, NNRat.cast_natCast, NNRat.cast_ofNat,
    N, δ, u] using logged

theorem runEdge_of_card_le {E : Type} [Fintype E] [DecidableEq E] {n : ℕ} (hn : 0 < n)
    (card : Fintype.card E ≤ n * n) (W α : ℚ≥0) (w : E → ℚ≥0) (P : Finset E → Prop)
    (oracle : (E → ℚ≥0) → Finset E) (hα : 1 ≤ α) (hw : (∑ e, w e) ≤ 2 * W)
    (hfloor : ∀ e, 0 < w e → (n : ℚ≥0)⁻¹ ≤ w e)
    (hOracle : ∀ c : E → ℚ≥0, P (oracle c) ∧ (∑ e ∈ oracle c, c e) ≤ α * ∑ e, c e * w e)
    (hReal : ∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
      ∃ X : Finset E, P X ∧ (∑ e ∈ X, c e) ≤ (α : ℝ) * mwPotential (fun e => (w e : ℝ)) c) :
    let result := runEdge n W α w oracle
    (∀ X ∈ result.cuts, P X ∧ ∀ e ∈ X, 0 < w e) ∧
      (∀ e, (result.cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (edgeRounds n W : ℝ) ≤
        4 * (w e : ℝ) * α) := by
  have hq : 0 < (n : ℚ≥0) := by exact_mod_cast hn
  have hscale : (2 * (n : ℚ≥0))⁻¹ ≤ (n : ℚ≥0)⁻¹ * α := by
    have hn2 : (n : ℚ≥0) ≤ 2 * (n : ℚ≥0) := by
      rw [two_mul]
      exact le_add_of_nonneg_right zero_le
    exact (inv_anti₀ hq hn2).trans (le_mul_of_one_le_right zero_le hα)
  obtain ⟨hc, ht⟩ := runFloored_spec w α _ _ P oracle (zero_lt_one.trans_le hα) (by positivity)
    (inv_pos.mpr hq) hscale hfloor hOracle hReal (edgeRounds n W) (edge_floor_horizon_le hn card w W hw)
  exact ⟨hc, fun e => (div_le_iff₀ (Nat.cast_pos.mpr (edgeRounds_pos n W))).mpr (ht e)⟩

end DirectedFlowCutGap.RationalWeakFamily
