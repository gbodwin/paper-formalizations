import OnlineReachabilityPreservers.ZoneGlintLimits

/-! Turn any logarithmic certificate at a fixed iteration into an unconditional bound for the printed benchmark. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
variable {i : ℕ}

theorem online_bound (hn : 0 < n) (hp : 0 < p) (r : ℝ) :
    onlineRate (3/4) r n p ≤ exp (online r (log n) (log p)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  unfold onlineRate online
  refine max_le ((log_le_iff_le_exp np).mp (le_max_of_le_left (le_max_left ..)))
    (max_le ?_ (max_le ?_ ((log_le_iff_le_exp pp).mp (le_max_of_le_left (le_max_right ..)))))
  · rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
      log_rpow np,log_rpow pp]
    exact le_max_of_le_right (le_max_of_le_left (by norm_num))
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_rpow np,log_rpow pp]
  exact le_max_of_le_right (le_max_right ..)

theorem transfer (f : ℝ → ℝ → ℝ) (A : ℝ) (pos : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ f x y)
    (cert : ∀ n p : ℕ, 0 < n → 0 < p → (∃ rows : Family n p, LiteralHalf 4 rows) →
      ∀ z, Above (log n) (log p) z → online (onlineSecondExponent (i+1)) (log n) (log p) ≤
        f (log n) (log p) + z + A) :
    ∃ C ≥ (1:ℝ), ∀ {n p : ℕ}, 0 < n → 0 < p →
      (∃ rows : Family n p, LiteralHalf 4 rows) →
      ∃ H T, HalfMaximum n p 4 H ∧ Witness n p 4 T ∧ T ≤ H ∧
        (H:ℝ) ≤ C * exp (f (log n) (log p)) * (T:ℝ) := by
  obtain ⟨K,hK,est⟩ := Late.lists.{0} i
  let D := max 1 (K * 7077888 * exp A)
  have one : 1 ≤ D := le_max_left ..
  refine ⟨D*9414,by linarith,?_⟩
  intro n p hn hp feas
  obtain ⟨H,half,_,_⟩ := half_exists hp feas
  obtain ⟨B,full,_,_⟩ := full_exists hn hp 4
  obtain ⟨T,w,under,keep⟩ := Band.clean hn hp (by decide : 4 ≤ 4) half full
  refine ⟨H,T,half,w,under.trans (min_le_left ..),?_⟩
  let e := exp (f (log n) (log p))
  have e1 : 1 ≤ e := one_le_exp_iff.mpr
    (pos _ _ (log_nonneg (by exact_mod_cast hn)) (log_nonneg (by exact_mod_cast hp)))
  have de := one_le_mul_of_one_le_of_one_le one e1
  have le : (H:ℝ) ≤ D * e * (min H B:ℕ) := by
    rw [Nat.cast_min,mul_min_of_nonneg _ _ (zero_le_one.trans de)]
    refine le_min (le_mul_of_one_le_left (Nat.cast_nonneg _) de) ?_
    obtain ⟨rows,ok,rfl⟩ := half.1
    have input := est (Fin n) p rows (fun i => (ok.2.1 i).2) ok.2.2
    rw [Fintype.card_fin,← Nat.cast_sum] at input
    have bp : 0 < (B:ℝ) := by exact_mod_cast (hn.trans_le ((le_max_left ..).trans (full.dense hn hp)))
    have u := (online_bound hn hp _).trans (exp_le_exp.mpr (cert n p hn hp feas _ (above hn hp full)))
    rw [exp_add,exp_add,exp_log (by positivity)] at u
    apply input.trans
    apply (mul_le_mul_of_nonneg_left u (zero_le_one.trans hK)).trans
    calc
      _ = (K * 7077888 * exp A) * e * (B:ℝ) := by unfold e;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans e1)) bp.le
  have m : ((min H B:ℕ):ℝ) ≤ 9414*(T:ℝ) := by exact_mod_cast keep
  exact le.trans ((mul_le_mul_of_nonneg_left m (zero_le_one.trans de)).trans_eq
    (by unfold e;ring))

end
end OnlineReachabilityPreservers.FourFrontier
