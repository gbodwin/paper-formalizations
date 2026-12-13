import OnlineReachabilityPreservers.NarrowBudgetClean
import OnlineReachabilityPreservers.ReturnConcentration

/-! A single choice of width covers two different fourth-power tests.
The narrow test uses the cube of the occupied path count. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tail
open NarrowBudget
variable {n p h u v M H R : ℕ}

def scale (h : ℕ) :=
  16*(price (h+4)*72)^4 + 40960000*(h-1) + 1

def Fits (n p M R : ℕ) :=
  n^2*p^3 ≤ R^3*M^4 ∨ n^3*p^2 ≤ R^2*M^4

theorem concentrated_test (test : Fits n p M R) (pos : 0 < R)
    (nu : u ≤ n) (pv : v ≤ p) (tiny : scale h*R*v ≤ p) (share : M < 2*H) :
    (price (h+4)*72)^4*(u^2*v^3) < H^4 ∨ 160000*(h-1)*u^3*v^2 ≤ H^4 := by
  have pp : 0 < scale h := Nat.succ_pos _
  rcases test with low|high
  · left
    have base : 16*(price (h+4)*72)^4 ≤ scale h := by unfold scale; omega
    have inc : 16*(price (h+4)*72)^4 ≤ (scale h)^3 :=
      base.trans (Nat.le_self_pow (by decide) _)
    have shrink : (scale h*R)^3 * (u^2*v^3) ≤ n^2*p^3 := by
      rw [mul_left_comm,← mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left nu _) (Nat.pow_le_pow_left tiny _)
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 16*R^3)).mp
    calc
      _ = 16*(price (h+4)*72)^4*(R^3*(u^2*v^3)) := by ring
      _ ≤ (scale h)^3*(R^3*(u^2*v^3)) := Nat.mul_le_mul_right _ inc
      _ = (scale h*R)^3*(u^2*v^3) := by ring
      _ ≤ n^2*p^3 := shrink
      _ ≤ R^3*M^4 := low
      _ < R^3*(2*H)^4 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left share (by decide)) (by positivity)
      _ = _ := by ring
  right
  refine Detour.Interior.density_restrict (M:=M) nu pv (Or.inl tiny) (by omega) ?_ (by positivity)
  have inc : 40960000*(h-1) ≤ scale h^2 :=
    (show 40960000*(h-1) ≤ scale h by unfold scale; omega).trans
      (Nat.le_self_pow (by decide) _)
  calc
    _ = 40960000*(h-1)*(n^3*p^2) := by ring
    _ ≤ scale h^2*(R^2*M^4) := Nat.mul_le_mul inc high
    _ = _ := by ring

end OnlineReachabilityPreservers.Tail
