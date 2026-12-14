import OnlineReachabilityPreservers.DimensionIndex

/-! The dimension-free estimate and the sharp choice for these box
powers. On p = n² the linear benchmark takes over. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Box
open Real
variable {n p : ℕ}

noncomputable def dimension (n p : ℕ) :=
  ⌊2*log p / (2*log n-log p)⌋₊

noncomputable def optimum (n p : ℕ) :=
  if p = n^2 then (1:ℝ) else price n p (dimension n p)

noncomputable def smooth (n p : ℕ) :=
  exp (overhead (log n) (log p) - curve (log n) (log p))

theorem choose (hn : 0 < n) (lo : n ≤ p) (hi : p < n^2) :
    Peak (log n) (log p) (dimension n p) := by
  have hp := hn.trans_le lo
  have b := log_lt_log (by positivity : 0 < (p:ℝ)) (show (p:ℝ) < (n:ℝ)^2 by exact_mod_cast hi)
  rw [log_pow,Nat.cast_ofNat] at b
  exact pick (logs hn lo hi.le).1 b

theorem optimal (hn : 0 < n) (lo : n ≤ p) (hi : p ≤ n^2) :
    1 ≤ optimum n p ∧ optimum n p ≤ smooth n p ∧ ∀ j, optimum n p ≤ price n p j := by
  obtain ⟨xy,gap⟩ := logs hn lo hi
  rcases hi.lt_or_eq with lt|eq
  · have opt := choose hn lo lt
    have strict : log p < 2*log n := by
      have hp := hn.trans_le lo
      have b := log_lt_log (by positivity : 0 < (p:ℝ)) (show (p:ℝ) < (n:ℝ)^2 by exact_mod_cast lt)
      rwa [log_pow,Nat.cast_ofNat] at b
    rw [optimum,ite_eq_right lt.ne]
    refine ⟨unit hn lo lt.le _,?_,fun j => ?_⟩
    · exact exp_le_exp.mpr (sub_le_sub_left (opt.sharp xy strict).1 _)
    exact exp_le_exp.mpr (sub_le_sub_left (opt.best strict j) _)
  have flat : 2*log n - log p = 0 := by
    rw [eq,Nat.cast_pow,log_pow,Nat.cast_ofNat,sub_self]
  rw [optimum,ite_eq_left eq]
  exact ⟨le_rfl,by simp [smooth,curve,overhead,flat],unit hn lo eq.le⟩

end OnlineReachabilityPreservers.Comparison.Box
