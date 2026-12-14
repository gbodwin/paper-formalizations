import OnlineReachabilityPreservers.ZAspectRate
import OnlineReachabilityPreservers.ZAspectExtrema
import OnlineReachabilityPreservers.DimensionOutput

/-! One bound retains the optimized dimension in the path-heavy
range and improves the pure path exponent on the whole quadrant. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Aspect
open Real
variable {k n p : ℕ}

noncomputable def loss (k n p : ℕ) : ℝ :=
  if p < n then min (Box.loss k n p) (exp (profile k (log n) (log p)))
  else Box.loss k n p

theorem loss_one (hn : 0 < n) (hp : 0 < p) (four : 4 ≤ k) :
    1 ≤ loss k n p := by
  have h := Box.loss_one hn hp four
  unfold loss
  split
  · exact le_min h (one_le_exp (le_max_left ..))
  exact h

theorem previous : loss k n p ≤ Box.loss k n p := by
  unfold loss
  split
  · exact min_le_left ..
  exact le_rfl

theorem small (hp : 0 < p) (lt : p < n) (four : 4 ≤ k) :
    loss k n p ≤ min ((n:ℝ)^vertex k) ((p:ℝ)^path k) ∧
      loss k n p ≤ exp (max 0 ((2*log p-log n)/4)) := by
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have pp := zero_lt_one.trans_le p1
  have le : (p:ℝ) ≤ n := by exact_mod_cast lt.le
  have h := log_le_log pp le
  have upper : loss k n p ≤ exp (profile k (log n) (log p)) := by
    rw [loss,ite_eq_left lt]
    exact min_le_right ..
  have cap := bounds four (log_nonneg p1) h
  refine ⟨upper.trans (le_min ?_ ?_),upper.trans (exp_le_exp.mpr (shoulder h))⟩
  · rw [rpow_def_of_pos (pp.trans_le le),mul_comm]
    exact exp_le_exp.mpr (cap.trans (min_le_left ..))
  rw [rpow_def_of_pos pp,mul_comm]
  exact exp_le_exp.mpr (cap.trans (min_le_right ..))

theorem global_path (hp : 0 < p) (four : 4 ≤ k) : loss k n p ≤ (p:ℝ)^path k := by
  rcases lt_or_ge p n with lt|ge
  · exact (small hp lt four).1.trans (min_le_right ..)
  have prev : Box.loss k n p ≤ Band.loss k n p := by
    unfold Box.loss
    split
    · exact min_le_left ..
    exact le_rfl
  apply (previous.trans prev).trans
  unfold Band.loss Band.factor
  rw [max_eq_right (Nat.cast_le.mpr ge)]
  exact (min_le_right ..).trans ((min_le_left ..).trans
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (powers four).1))

theorem combined :
    ∃ C ≥ (1:ℝ), ∀ {n p k j B : ℕ}, 0 < n → 0 < p → 4 ≤ k → (k ≤ 5 → j = k) →
      FullMaximum n p j B → ∀ rows : Family n p, (∀ i, (rows i).Nodup) →
      HalfBridgeFree (SourceAudit.BeforeIn rows) k → (mass rows:ℝ) ≤ C*loss k n p*(B:ℝ) := by
  obtain ⟨K,hK,prior⟩ := Box.combined
  obtain ⟨D,_,new⟩ := vertex_heavy
  let C := max K D
  have kc : K ≤ C := le_max_left ..
  have dc : D ≤ C := le_max_right ..
  have hc := hK.trans kc
  refine ⟨C,hc,?_⟩
  intro n p k j B hn hp four same full rows ss ok
  have bp : 0 ≤ (B:ℝ) := Nat.cast_nonneg _
  have old := (prior hn hp four same full rows ss ok).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kc
        (zero_le_one.trans (Box.loss_one hn hp four))) bp)
  unfold loss
  split
  · rename_i lt
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans hc),min_mul_of_nonneg _ _ bp]
    exact le_min old ((new hp lt four same full rows ss (fun _ h => ok (h.trans four))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dc (exp_pos _).le) bp))
  exact old

end OnlineReachabilityPreservers.Comparison.Aspect
