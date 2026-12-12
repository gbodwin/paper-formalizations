import OnlineReachabilityPreservers.DiamondWide

/-! A fourth-power density scale for long returns. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour

def diamondFactor (n p M : ℕ) := (20000*2*40000^2)*(n^3*p^2/M^4+1)

theorem diamondFactor_pos (n p M : ℕ) : 0 < diamondFactor n p M := by
  unfold diamondFactor
  positivity

private theorem twice {M a : ℕ} (pos : 0 < a) (le : a ≤ M) : M ≤ 2*a*(M/a) := by
  have first := Nat.lt_mul_div_succ M pos
  rw [Nat.mul_add,Nat.mul_one] at first
  have second := Nat.mul_le_mul_left a (Nat.div_pos le pos)
  rw [Nat.mul_one] at second
  rw [Nat.mul_assoc]
  omega

theorem diamond_scale {n p M N : ℕ} (hn : 0<n) (hp : 0<p)
    (dense : 20000*n ≤ M) (long : 20000*p ≤ M)
    (bound : N * (diamondFactor n p M * (M/p)) * (M/(20000*n)) * (M/(20000*p)) ≤ n*n) :
    20000*N ≤ M := by
  let W := diamondFactor n p M * (M/p)
  let D := M/(20000*n)
  let L := M/(20000*p)
  have pos : 0 < M := by omega
  have a := twice hp (show p ≤ M by omega)
  have b := twice (by positivity) dense
  have c := twice (by positivity) long
  have key : 20000*(n*n) ≤ M*W*D*L := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n*p^2 by positivity)
    calc
      _ = 20000*(n^3*p^2) := by ring
      _ ≤ 20000*(M^4*(n^3*p^2/M^4+1)) :=
        Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ _ (Nat.pow_pos pos)).le
      _ = 20000*(M*M*M*M)*(n^3*p^2/M^4+1) := by ring
      _ ≤ 20000*(M*(2*p*(M/p))*(2*(20000*n)*D)*(2*(20000*p)*L))*(n^3*p^2/M^4+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b) c))
      _ = _ := by unfold W diamondFactor; ring
  have prod : 0 < W*D*L :=
    Nat.pos_of_mul_pos_right (show 0 < W*D*L*M by
      rw [show W*D*L*M = M*W*D*L by ring]
      exact lt_of_lt_of_le (by positivity) key)
  apply Nat.le_of_mul_le_mul_right _ prod
  calc
    _ = 20000*(N*W*D*L) := by ring
    _ ≤ 20000*(n*n) := Nat.mul_le_mul_left _ bound
    _ ≤ M*W*D*L := key
    _ = _ := by ring

end OnlineReachabilityPreservers.Detour
