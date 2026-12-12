import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Convert the bound on vertex/row pairs into a fifth-power density scale. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Fork

def factor (n p M A : ℕ) := (A*2*(2*A)^3)*(n^3*p^3/M^5+1)

theorem factor_two {n p M A : ℕ} (ha : 0 < A) : 2 ≤ factor n p M A := by
  unfold factor
  apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact (show 2 ≤ A*2 by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem twice {M a : ℕ} (pos : 0 < a) (le : a ≤ M) : M ≤ 2*a*(M/a) := by
  have first := Nat.lt_mul_div_succ M pos
  rw [Nat.mul_add,Nat.mul_one] at first
  have second := Nat.mul_le_mul_left a (Nat.div_pos le pos)
  rw [Nat.mul_one] at second
  rw [Nat.mul_assoc]
  omega

theorem scale {n p M A N : ℕ} (hn : 0<n) (hp : 0<p) (ha : 0<A)
    (dense : A*n ≤ M) (long : A*p ≤ M)
    (bound : N * (factor n p M A * (M/p)) * (M/(A*n)) * (M/(A*p)) * (M/(A*n)) ≤ n*p) :
    A*N ≤ M := by
  let W := factor n p M A * (M/p)
  let D := M/(A*n)
  let L := M/(A*p)
  have high : p ≤ M := (Nat.le_mul_of_pos_left p ha).trans long
  have pos := hp.trans_le high
  have a := twice hp high
  have b := twice (by positivity) dense
  have c := twice (by positivity) long
  have key : A*(n*p) ≤ M*W*D*L*D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2*p^2 by positivity)
    calc
      _ = A*(n^3*p^3) := by ring
      _ ≤ A*(M^5*(n^3*p^3/M^5+1)) :=
        Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ _ (Nat.pow_pos pos)).le
      _ = A*(M*M*M*M*M)*(n^3*p^3/M^5+1) := by ring
      _ ≤ A*(M*(2*p*(M/p))*(2*(A*n)*D)*(2*(A*p)*L)*(2*(A*n)*D))*(n^3*p^3/M^5+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b) c) b))
      _ = _ := by unfold W factor; ring
  have prod : 0 < W*D*L*D :=
    Nat.pos_of_mul_pos_right (show 0 < W*D*L*D*M by
      rw [show W*D*L*D*M = M*W*D*L*D by ring]
      exact lt_of_lt_of_le (by positivity) key)
  apply Nat.le_of_mul_le_mul_right _ prod
  calc
    _ = A*(N*W*D*L*D) := by ring
    _ ≤ A*(n*p) := Nat.mul_le_mul_left _ bound
    _ ≤ M*W*D*L*D := key
    _ = _ := by ring

end OnlineReachabilityPreservers.Detour.Fork
