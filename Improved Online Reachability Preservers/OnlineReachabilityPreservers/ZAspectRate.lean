import OnlineReachabilityPreservers.ZAspectProfile
import OnlineReachabilityPreservers.LateIteration
import OnlineReachabilityPreservers.WindowScaleBound

/-! Use the restricted charge on the ordered input, before any
comparison to full systems. No limit in the implied constant. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Aspect
open Real
variable {k : ℕ} {n p z b : ℝ}

theorem rate (hp : 1 ≤ p) (le : p ≤ n) (bl : 14017/20000 ≤ b)
    (nz : n ≤ z) (lattice : n^(2/3:ℝ)*p^(1/2:ℝ) ≤ z) (field : n^(Band.slope k)*p ≤ z) :
    onlineRate (3/4) b n p ≤ exp (profile k (log n) (log p))*z := by
  have pp := zero_lt_one.trans_le hp
  have np := pp.trans_le le
  have zp := np.trans_le nz
  have a := log_le_log (by positivity) lattice
  have d := log_le_log (by positivity) field
  rw [log_mul (by positivity) (by positivity),log_rpow np,log_rpow pp] at a
  rw [log_mul (by positivity) pp.ne',log_rpow np] at d
  have lower := max_le (log_le_log np nz) (max_le a d)
  have h : max (3/4*log n+1/2*log p) (5983/10000*log n+14017/20000*log p)
      ≤ log (exp (profile k (log n) (log p))*z) := by
    rw [log_mul (exp_pos _).ne' zp.ne',log_exp]
    exact (sub_le_iff_le_add.mp (le_max_right ..)).trans (add_le_add_right lower _)
  have base := nz.trans (le_mul_of_one_le_left zp.le
    (one_le_exp (show 0 ≤ profile k (log n) (log p) from le_max_left ..)))
  refine max_le base (max_le ?_ (max_le ?_ (le.trans base)))
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_rpow np,log_rpow pp]
    linarith only [(le_max_left ..).trans h]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_rpow np,log_rpow pp]
  have aux : 0 ≤ 2*log n-log p := by linarith [log_le_log pp le,log_nonneg hp]
  linarith only [(le_max_right ..).trans h,mul_nonneg (sub_nonneg.mpr bl) aux]

/-- The cutoff in the lower construction is independent of the
half input. Only half-freeness through four is used here. -/
theorem vertex_heavy :
    ∃ C ≥ (1:ℝ), ∀ {n p k j B : ℕ}, 0 < p → p < n → 4 ≤ k → (k ≤ 5 → j = k) →
      FullMaximum n p j B → ∀ rows : Family n p, (∀ i, (rows i).Nodup) →
      HalfBridgeFree (SourceAudit.BeforeIn rows) 4 →
      (mass rows:ℝ) ≤ C*exp (profile k (log n) (log p))*(B:ℝ) := by
  obtain ⟨i,_,_,bl,_⟩ := Band.iteration
  obtain ⟨α,⟨ha,hz⟩,_⟩ := theorem38_root
  have mono := (theorem38_exponent_limits ha hz).1
  obtain ⟨K,hK,online⟩ := Late.lists.{0} i
  refine ⟨7077888*K, by linarith,?_⟩
  intro n p k j B hp lt four same full rows ss ok
  have cap : p ≤ n^2 := lt.le.trans (Nat.le_self_pow (by decide) n)
  obtain ⟨a,d⟩ := Band.lower (by omega) hp cap four same full
  have le : (p:ℝ) ≤ n := by exact_mod_cast lt.le
  rw [max_eq_left le,min_eq_right le] at a d
  have nz : (n:ℝ) ≤ 7077888*(B:ℝ) := by
    have t : (n:ℝ) ≤ B := by exact_mod_cast (le_max_left ..).trans (full.dense (by omega) hp)
    linarith
  have est := rate (by exact_mod_cast hp) le (bl.trans (mono (Nat.lt_succ_self i)).le) nz a d
  have input := online (Fin n) p rows ss ok
  rw [Fintype.card_fin,← Nat.cast_sum] at input
  exact input.trans ((mul_le_mul_of_nonneg_left est (by linarith : 0 ≤ K)).trans_eq (by ring))

end OnlineReachabilityPreservers.Comparison.Aspect
