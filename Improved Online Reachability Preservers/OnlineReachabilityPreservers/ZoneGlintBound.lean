import OnlineReachabilityPreservers.ZoneGlintRate

/-! One cleaned family meets the earlier estimates and all the mixed powers at once. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}

theorem indexed :
    ∃ C ≥ (1:ℝ), ∀ {n p B : ℕ}, 0 < n → 0 < p → FullMaximum n p 4 B →
      ∀ rows : Family n p, (∀ i, (rows i).Nodup) → HalfBridgeFree (Before rows) 4 →
        (mass rows:ℝ) ≤ C*cost n p*(B:ℝ) := by
  obtain ⟨i,_,_,bl,_⟩ := Band.iteration
  obtain ⟨α,⟨ha,hz⟩,_⟩ := theorem38_root
  obtain ⟨mono,up,_,_,_⟩ := theorem38_exponent_limits ha hz
  obtain ⟨K,hK,online⟩ := Late.lists.{0} i
  obtain ⟨D,hD,prior⟩ := Elm.indexed
  let C := max D (7077888*K)
  have cd : D ≤ C := le_max_left ..
  have ck : 7077888*K ≤ C := le_max_right ..
  have c1 := hD.trans cd
  refine ⟨C,c1,?_⟩
  intro n p B hn hp full rows ss ok
  have cb := zero_le_one.trans c1
  have bn : 0 ≤ (B:ℝ) := Nat.cast_nonneg _
  rw [cost,mul_min_of_nonneg _ _ cb,min_mul_of_nonneg _ _ bn]
  refine le_min ((prior hn hp full rows ss ok).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cd
      (zero_le_one.trans ((Elm.ranges hn hp).1))) bn)) ?_
  have step := rate hn hp full (bl.trans (mono (Nat.lt_succ_self i)).le)
    (((up (i+1)).2.trans ha.2).le.trans (by norm_num))
  have input := online (Fin n) p rows ss ok
  rw [Fintype.card_fin,← Nat.cast_sum] at input
  apply input.trans
  apply (mul_le_mul_of_nonneg_left step (zero_le_one.trans hK)).trans
  calc
    _ = (7077888*K)*exp (charge (log n) (log p))*(B:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ck (exp_pos _).le) bn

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
  have one := one_le_mul_of_one_le_of_one_le hK (unit hn hp)
  have pos := zero_le_one.trans one
  have cmp : (H:ℝ) ≤ K*cost n p*(min H B:ℕ) := by
    rw [Nat.cast_min,mul_min_of_nonneg _ _ pos]
    obtain ⟨rows,ok,rfl⟩ := half.1
    exact le_min (le_mul_of_one_le_left (Nat.cast_nonneg _) one)
      (est hn hp full rows (fun i => (ok.2.1 i).2) ok.2.2)
  have le : ((min H B:ℕ):ℝ) ≤ 9414*(T:ℝ) := by exact_mod_cast keep
  exact cmp.trans ((mul_le_mul_of_nonneg_left le pos).trans_eq (by ring))

end
end OnlineReachabilityPreservers.FourFrontier
