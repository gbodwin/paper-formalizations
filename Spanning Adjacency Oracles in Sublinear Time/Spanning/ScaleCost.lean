import Spanning.IdealMachine

/-! Size of the explicit resource budgets for the single-oracle machine.
These are counts of elementary visit categories. They do not assert that
the Lean evaluator implements arrays or random draws in unit time. -/
namespace Spanning.Sampling.Machine
open State
variable {n L R : ℕ}

def verticesTried (n L R : ℕ) := 8*(drawsBound n L R (L*99) + L*99)

theorem tried_le (hn : 1 ≤ n) (lp : 1 ≤ L) (rp : 1 ≤ R) :
    verticesTried n L R ≤ 7920*n*L^2*R := by
  have a : drawsBound n L R (L*99) ≤ 891*n*L^2*R := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n
      (show 2*L+1 ≤ 3*L by omega)))
    exact le_of_eq (by ring)
  have b : L*99 ≤ 99*n*L^2*R := by
    calc
      L*99 = 1*L*1*1*99 := by ring
      _ ≤ n*L*L*R*99 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hn) lp) rp)
      _ = _ := by ring
  exact (Nat.mul_le_mul_left 8 (Nat.add_le_add a b)).trans (le_of_eq (by ring))

theorem updates_le (hn : 2 ≤ n) :
    let L := Nat.clog 2 n
    changesBound n L ≤ 18*n*L := by
  intro L
  have lp : 1 ≤ L := Nat.clog_pos (by decide) hn
  have hl : L ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (Nat.lt_two_pow_self).le
  have h : (n+L)*(height n+1) ≤ (2*n)*(3*L) :=
    Nat.mul_le_mul (by omega) (by change L+L+1 ≤ 3*L; omega)
  unfold changesBound
  apply le_trans (Nat.add_le_add_left (Nat.add_le_add_left h _) _)
  have c := Nat.mul_le_mul_left n lp
  nlinarith

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {ε : K}

theorem factor_bound (ep : 0 < ε) (es : ε < 1) (lp : 0 < L) :
    (factor ε L : K) * ε ≤ 2*L := by
  have a := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg L) ep.le)
  have b := mul_le_mul_of_nonneg_right a.le ep.le
  rw [add_mul,div_mul_cancel₀ _ ep.ne',one_mul] at b
  have h : (1:K) ≤ L := by exact_mod_cast lp
  unfold factor
  linarith

theorem trial_budget (hn : 1 ≤ n) (ep : 0 < ε) (es : ε < 1) (lp : 0 < L) :
    (verticesTried n L (factor ε L) : K) * ε ≤ 15840*n*(L:K)^3 := by
  have rp : 0 < factor ε L := Nat.ceil_pos.mpr (div_pos (by exact_mod_cast lp) ep)
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tried_le hn lp rp)) ep.le)
  rw [Nat.cast_mul,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (factor_bound ep es lp) (Nat.cast_nonneg _))
  push_cast
  exact le_of_eq (by ring)

end Spanning.Sampling.Machine
