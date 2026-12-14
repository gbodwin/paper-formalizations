import OnlineReachabilityPreservers.ZAspectIndex

/-! Compare an input excluding half bridges only through four
with a full maximum excluding bridges of *every* size. The
dimension-two lower bound on the other side of the diagonal
meets the vertex-heavy estimate there. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Aspect
open Real

theorem dimension_two {n p : ℕ} (hn : 0 < n) (lo : n ≤ p) (hi : p ≤ n^2) :
    Box.price n p 2 ≤ (p:ℝ)^(7949/60000:ℝ) := by
  have hp : 0 < p := hn.trans_le lo
  rw [Box.price,rpow_def_of_pos (by positivity),exp_le_exp]
  unfold Box.overhead Box.gain
  push_cast
  linarith only [(Box.logs hn lo hi).1]

theorem unrestricted :
    ∃ C ≥ (1:ℝ), ∀ {n p j B : ℕ}, 0 < n → 0 < p →
      FullMaximum n p j B → ∀ rows : Family n p, (∀ i, (rows i).Nodup) →
      HalfBridgeFree (SourceAudit.BeforeIn rows) 4 →
      (mass rows:ℝ) ≤ C*(p:ℝ)^(7949/60000:ℝ)*(B:ℝ) := by
  obtain ⟨D,_,vert⟩ := vertex_heavy
  obtain ⟨K,_,box⟩ := Box.indexed
  let C := max D (max K 3)
  have dc : D ≤ C := le_max_left ..
  have kc : K ≤ C := (le_max_left ..).trans (le_max_right ..)
  have tc : 3 ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,by linarith,?_⟩
  intro n p j B hn hp full rows ss ok
  have bp : 0 ≤ (B:ℝ) := Nat.cast_nonneg _
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have cp : 0 ≤ C := by linarith
  rcases lt_or_ge p n with lt|lo
  · have pp := zero_lt_one.trans_le p1
    have h := bounds (by decide : 4 ≤ 6) (log_nonneg p1)
      (log_le_log pp (show (p:ℝ) ≤ n by exact_mod_cast lt.le))
    apply (vert hp lt (by decide : 4 ≤ 6) (by omega) full rows ss ok).trans
    refine mul_le_mul_of_nonneg_right (mul_le_mul dc ?_ (exp_pos _).le cp) bp
    rw [rpow_def_of_pos pp,mul_comm,exp_le_exp]
    exact h.trans (min_le_right ..)
  by_cases hi : p ≤ n^2
  · apply (box hn lo hi le_rfl full rows ss ok 2 (by decide)).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul kc (dimension_two hn lo hi) (exp_pos _).le cp) bp
  have many : 2*(n*n-n) ≤ (3:ℕ)*(3-1)*p := by rw [pow_two] at hi; omega
  have h := halfBridgeFree_mass_le_of_unbalanced_budgets rows ss ok
    (by decide) hn hp (by decide : 3 ≤ 3) (Or.inl many)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (tc.trans (le_mul_of_one_le_right cp (one_le_rpow p1 (by norm_num : (0:ℝ) ≤ 7949/60000)))) bp)
  unfold mass
  exact_mod_cast h.trans (Nat.mul_le_mul_left _ (full.dense hn hp))

end OnlineReachabilityPreservers.Comparison.Aspect
