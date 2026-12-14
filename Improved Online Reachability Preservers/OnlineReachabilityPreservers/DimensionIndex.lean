import OnlineReachabilityPreservers.DimensionRate

/-! One constant works at every dimension, every cutoff from four,
and both endpoints of the interval n ≤ p ≤ n². -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Box
open Real
local notation "Before" => SourceAudit.BeforeIn
variable {n p k h : ℕ}

noncomputable def price (n p h : ℕ) :=
  exp (overhead (log n) (log p) - gain (log n) (log p) h)

theorem logs (hn : 0 < n) (lo : n ≤ p) (hi : p ≤ n^2) :
    log n ≤ log p ∧ log p ≤ 2*log n := by
  have pos : 0 < p := hn.trans_le lo
  refine ⟨log_le_log (by positivity) (by exact_mod_cast lo),?_⟩
  have b := log_le_log (by positivity : 0 < (p:ℝ)) (show (p:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hi)
  simpa only [log_pow,Nat.cast_ofNat] using b

theorem unit (hn : 0 < n) (lo : n ≤ p) (hi : p ≤ n^2) (h : ℕ) :
    1 ≤ price n p h := by
  obtain ⟨xy,gap⟩ := logs hn lo hi
  exact one_le_exp_iff.mpr (sub_nonneg.mpr (gain_le xy gap h))

/-- This part even compares with an indexed maximum with no limit on the
size of a forbidden full bridge (take j = p). -/
theorem indexed :
    ∃ C ≥ (1:ℝ), ∀ {n p k j B : ℕ}, 0 < n → n ≤ p → p ≤ n^2 → 4 ≤ k →
      FullMaximum n p j B → ∀ rows : Family n p, (∀ i, (rows i).Nodup) →
      HalfBridgeFree (Before rows) k →
      ∀ h : ℕ, 0 < h → (mass rows:ℝ) ≤ C*price n p h*(B:ℝ) := by
  obtain ⟨i,al,au,bl,bu⟩ := Band.iteration
  obtain ⟨K,hK,est⟩ := theorem38_list_iteration.{0} i
  refine ⟨8*K,by linarith,?_⟩
  intro n p k j B hn lo hi four full rows ss ok h pos
  have hp := hn.trans_le lo
  have bn : 0 < B := hp.trans_le ((le_max_right ..).trans (full.dense hn hp))
  obtain ⟨xy,gap⟩ := logs hn lo hi
  have a := est (Fin n) p rows ss (fun d hd => ok (hd.trans four))
  rw [Fintype.card_fin,← Nat.cast_sum] at a
  have b := online (by positivity) (by positivity) al au bl bu xy gap
  have c : exp (log p + overhead (log n) (log p)) ≤ price n p h * (8*(B:ℝ)) := by
    unfold price
    rw [← exp_log (by positivity : 0 < 8*(B:ℝ)),← exp_add,exp_le_exp]
    linarith only [log_bound hn hp full pos]
  exact a.trans ((mul_le_mul_of_nonneg_left (b.trans c) (zero_le_one.trans hK)).trans_eq (by ring))

end OnlineReachabilityPreservers.Comparison.Box
