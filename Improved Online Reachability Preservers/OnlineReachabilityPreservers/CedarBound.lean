import OnlineReachabilityPreservers.CedarPrice

/-! A single full-four witness for the old loss and the smaller new powers in Lemma 39. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cedar
open Finset
local notation "Before" => SourceAudit.BeforeIn
open Comparison Real
noncomputable section

def cost (n p : ℕ) : ℝ :=
  min (Aspect.loss 4 n p) (max 1 (exp (price (log n) (log p))))

variable {n p B : ℕ}

theorem ranges (hn : 0 < n) (hp : 0 < p) :
    1 ≤ cost n p ∧ cost n p ≤ Aspect.loss 4 n p ∧
    (p ≤ n → cost n p ≤ (n:ℝ)^(402/4375:ℝ)) ∧
    (n ≤ p → cost n p ≤ (p:ℝ)^(2983/28000:ℝ)) := by
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have b : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have u := zero_lt_one.trans_le a
  have v := zero_lt_one.trans_le b
  refine ⟨le_min (Aspect.loss_one hn hp (by decide)) (le_max_left ..),min_le_left ..,?_,?_⟩
  · intro e
    apply min_le_of_right_le
    apply max_le (one_le_rpow a (by norm_num))
    rw [rpow_def_of_pos u,mul_comm,exp_le_exp]
    exact left (log_nonneg b) (log_le_log v (Nat.cast_le.mpr e))
  intro e
  apply min_le_of_right_le
  apply max_le (one_le_rpow b (by norm_num))
  rw [rpow_def_of_pos v,mul_comm,exp_le_exp]
  exact right (log_nonneg a) (log_le_log u (Nat.cast_le.mpr e))

theorem rate {b : ℝ} (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p 4 B)
    (lo : 14017/20000 ≤ b) (hi : b ≤ 1) :
    onlineRate (3/4) b n p ≤ exp (price (log n) (log p)) * (7077888*(B:ℝ)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have bp : 0 < (B:ℝ) := by exact_mod_cast (hn.trans_le ((le_max_left ..).trans (full.dense hn hp)))
  have ub : onlineRate (3/4) b n p ≤ exp (upper (log n) (log p)) := by
    unfold onlineRate upper
    refine max_le ((log_le_iff_le_exp np).mp (le_max_of_le_left (le_max_left ..)))
      (max_le ?_ (max_le ?_ ((log_le_iff_le_exp pp).mp (le_max_of_le_left (le_max_right ..)))))
    · rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
        log_rpow np,log_rpow pp]
      apply le_max_of_le_right
      apply le_max_of_le_left
      linarith
    rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
      log_rpow np,log_rpow pp]
    rcases le_total (log p) (2*log n) with d|d
    · apply le_max_of_le_right
      apply le_max_of_le_right
      linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr d)]
    apply le_max_of_le_left
    apply le_max_of_le_right
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr d)]
  apply ub.trans
  rw [← log_le_log_iff (by positivity) (by positivity),log_exp,
    log_mul (exp_pos _).ne' (by positivity),log_exp,price]
  linarith only [estimate hn hp full]

theorem indexed :
    ∃ C ≥ (1:ℝ), ∀ {n p B : ℕ}, 0 < n → 0 < p → FullMaximum n p 4 B →
      ∀ rows : Family n p, (∀ i, (rows i).Nodup) → HalfBridgeFree (Before rows) 4 →
        (mass rows:ℝ) ≤ C*cost n p*(B:ℝ) := by
  obtain ⟨i,_,_,bl,_⟩ := Band.iteration
  obtain ⟨α,⟨ha,hz⟩,_⟩ := theorem38_root
  obtain ⟨mono,up,_,_,_⟩ := theorem38_exponent_limits ha hz
  obtain ⟨K,hK,online⟩ := Late.lists.{0} i
  obtain ⟨D,hD,prior⟩ := Aspect.combined
  let C := max D (7077888*K)
  have cd : D ≤ C := le_max_left ..
  have ck : 7077888*K ≤ C := le_max_right ..
  have c1 := hD.trans cd
  refine ⟨C,c1,?_⟩
  intro n p B hn hp full rows ss ok
  have cb := zero_le_one.trans c1
  have bn : 0 ≤ (B:ℝ) := Nat.cast_nonneg _
  rw [cost,mul_min_of_nonneg _ _ cb,min_mul_of_nonneg _ _ bn]
  refine le_min ((prior hn hp (by decide : 4 ≤ 4) (fun _ => rfl) full rows ss ok).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cd
      (zero_le_one.trans (Aspect.loss_one hn hp (by decide)))) bn)) ?_
  have step := rate hn hp full (bl.trans (mono (Nat.lt_succ_self i)).le)
    (((up (i+1)).2.trans ha.2).le.trans (by norm_num))
  have input := online (Fin n) p rows ss ok
  rw [Fintype.card_fin,← Nat.cast_sum] at input
  apply input.trans
  apply (mul_le_mul_of_nonneg_left step (zero_le_one.trans hK)).trans
  calc
    _ = (7077888*K)*exp (price (log n) (log p))*(B:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul ck (le_max_right ..) (exp_pos _).le cb) bn

theorem printed :
    ∃ C ≥ (1:ℝ), ∀ {n p : ℕ}, 0 < n → 0 < p →
      (∃ rows : Family n p, LiteralHalf 4 rows) →
      ∃ H T, HalfMaximum n p 4 H ∧ Witness n p 4 T ∧ T ≤ H ∧
        (H:ℝ) ≤ C*cost n p*(T:ℝ) := by
  obtain ⟨K,hK,est⟩ := indexed
  refine ⟨K*9414,by linarith,?_⟩
  intro n p hn hp feasible
  obtain ⟨H,half,_,_⟩ := half_exists hp feasible
  obtain ⟨B,full,_,_⟩ := full_exists hn hp 4
  obtain ⟨T,w,under,keep⟩ := Band.clean hn hp (by decide : 4 ≤ 4) half full
  refine ⟨H,T,half,w,under.trans (min_le_left ..),?_⟩
  have one := one_le_mul_of_one_le_of_one_le hK (ranges hn hp).1
  have pos := zero_le_one.trans one
  have cmp : (H:ℝ) ≤ K*cost n p*(min H B:ℕ) := by
    rw [Nat.cast_min,mul_min_of_nonneg _ _ pos]
    obtain ⟨rows,ok,rfl⟩ := half.1
    exact le_min (le_mul_of_one_le_left (Nat.cast_nonneg _) one)
      (est hn hp full rows (fun i => (ok.2.1 i).2) ok.2.2)
  have le : ((min H B:ℕ):ℝ) ≤ 9414*(T:ℝ) := by exact_mod_cast keep
  exact cmp.trans ((mul_le_mul_of_nonneg_left le pos).trans_eq (by ring))

end

end OnlineReachabilityPreservers.Cedar
