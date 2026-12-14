import OnlineReachabilityPreservers.DimensionOptimum

/-! The comparison takes the better of the earlier bound and the
optimized box estimate. It holds on the entire positive quadrant. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Box
open Real
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ}

noncomputable def loss (k n p : ℕ) :=
  if n ≤ p ∧ p ≤ n^2 then min (Band.loss k n p) (optimum n p)
  else Band.loss k n p

theorem loss_one (hn : 0 < n) (hp : 0 < p) (four : 4 ≤ k) :
    1 ≤ loss k n p := by
  unfold loss
  split
  · rename_i hit
    exact le_min (Band.unit hn hp four) (optimal hn hit.1 hit.2).1
  exact Band.unit hn hp four

theorem combined :
    ∃ C ≥ (1:ℝ), ∀ {n p k j B : ℕ}, 0 < n → 0 < p → 4 ≤ k → (k ≤ 5 → j = k) →
      FullMaximum n p j B → ∀ rows : Family n p, (∀ i, (rows i).Nodup) →
      HalfBridgeFree (Before rows) k → (mass rows:ℝ) ≤ C*loss k n p*(B:ℝ) := by
  obtain ⟨K,hK,prior⟩ := Band.indexed
  obtain ⟨D,hD,new⟩ := indexed
  let C := max K (max D 3)
  have kc : K ≤ C := le_max_left ..
  have dc : D ≤ C := (le_max_left ..).trans (le_max_right ..)
  have tc : 3 ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,hK.trans kc,?_⟩
  intro n p k j B hn hp four same full rows ss ok
  have bp : 0 ≤ (B:ℝ) := Nat.cast_nonneg _
  have old : (mass rows:ℝ) ≤ C*Band.loss k n p*B :=
    (prior hn hp four same full rows ss ok).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kc
        (zero_le_one.trans (Band.unit hn hp four))) bp)
  unfold loss
  split
  · rename_i good
    rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ C),min_mul_of_nonneg _ _ bp]
    refine le_min old ?_
    rcases good.2.lt_or_eq with lt|eq
    · rw [optimum,ite_eq_right lt.ne]
      exact (new hn good.1 lt.le four full rows ss ok _ (choose hn good.1 lt).1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dc
          (zero_le_one.trans (unit hn good.1 lt.le _))) bp)
    rw [optimum,ite_eq_left eq,mul_one]
    have many : 2*(n*n-n) ≤ (3:ℕ)*(3-1)*p := by rw [eq,pow_two]; omega
    have h := halfBridgeFree_mass_le_of_unbalanced_budgets rows ss ok
      (by omega) hn hp (by decide : 3 ≤ 3) (Or.inl many)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right tc bp)
    unfold mass
    exact_mod_cast h.trans (Nat.mul_le_mul_left _ (full.dense hn hp))
  exact old

end OnlineReachabilityPreservers.Comparison.Box
