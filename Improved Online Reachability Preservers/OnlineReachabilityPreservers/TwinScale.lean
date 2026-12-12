import OnlineReachabilityPreservers.ForkScale

/-! The integer floors cost at most a factor two in each of four choices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Twin

theorem full_charge {n p M h B : ℕ} (hn : 0 < n) (hp : 0 < p)
    (dense : 100*n ≤ M) (long : 100*p ≤ M)
    (volume : 100 * (23*h^2) * 200^4 * n^3 * p^3 ≤ M^5)
    (counted : B * (M/(100*p)) * (M/(100*n)) * (M/(100*p)) * (M/(100*n))
      ≤ (23*h^2)*(n*p)) : 100*B ≤ M := by
  let D := M/(100*n)
  let L := M/(100*p)
  have d : M ≤ 2*(100*n)*D := Fork.twice (by omega) dense
  have l : M ≤ 2*(100*p)*L := Fork.twice (by omega) long
  have pos : 0 < M := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M^4 by positivity)
  calc
    _ ≤ 100*B*((2*(100*n)*D)^2*(2*(100*p)*L)^2) := by
      rw [show M^4 = M^2*M^2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left d 2) (Nat.pow_le_pow_left l 2))
    _ = 100*200^4*n^2*p^2*(B*L*D*L*D) := by ring
    _ ≤ 100*200^4*n^2*p^2*((23*h^2)*(n*p)) := Nat.mul_le_mul_left _ counted
    _ = 100 * (23*h^2) * 200^4 * n^3 * p^3 := by ring
    _ ≤ M^5 := volume
    _ = _ := by ring

end OnlineReachabilityPreservers.Detour.Twin
