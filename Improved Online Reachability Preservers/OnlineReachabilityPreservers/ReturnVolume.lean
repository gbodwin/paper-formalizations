import OnlineReachabilityPreservers.ReturnPrice

/-! A simpler sufficient test retaining only integer powers. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
variable {n p M h T W F R : ℕ}

theorem affordable_of_power (hn : 0 < n) (hp : 0 < p) (dense : 80*n ≤ M)
    (long : 8*p ≤ M)
    (bound : 160000*(h-1)*W*n^2*p^2 + 16*F*M^3 ≤ M^4*T) :
    Affordable n p M h W F T := by
  let D := M/(20*n)
  let L := M/(8*p)
  have d : M ≤ 25*n*D := by
    have k : 4 ≤ D := (Nat.le_div_iff_mul_le (by omega : 0 < 20*n)).mpr (by omega)
    have pay := Nat.mul_le_mul_left (5*n) k
    have raw : M < 20*n*(D+1) := Nat.lt_mul_div_succ _ (by omega)
    rw [show 25*n*D = 20*n*D + 5*n*D by ring]
    rw [mul_add,mul_one] at raw
    omega
  have l : M ≤ 16*p*L := by
    simpa only [← mul_assoc,show 2*8 = 16 by decide] using Fork.twice (by omega : 0 < 8*p) long
  have pos : 0 < M := by omega
  have cube : M^3 ≤ 10000*n^2*p*(D*L*D) := by
    rw [show M^3 = M*M*M by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul d l) d).trans_eq (by ring)
  change 16*(W*((h-1)*p) + F*(D*L*D)) ≤ M*(T*(D*L*D))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M^3 by positivity)
  calc
    _ = 16*(W*((h-1)*p))*M^3 + 16*F*(D*L*D)*M^3 := by ring
    _ ≤ 16*(W*((h-1)*p))*(10000*n^2*p*(D*L*D)) + 16*F*(D*L*D)*M^3 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ cube) le_rfl
    _ = (160000*(h-1)*W*n^2*p^2 + 16*F*M^3)*(D*L*D) := by ring
    _ ≤ (M^4*T)*(D*L*D) := Nat.mul_le_mul_right _ bound
    _ = _ := by ring

theorem test_of_power (hn : 0 < n) (hp : 0 < p) (dense : 80*n ≤ M)
    (long : 8*p ≤ M)
    (bound : 160000*(h-1)*(n + R*(T-1)^2)*n^2*p^2 + 32*R*(h+1)*T*M^3 ≤ M^4*T) :
    Test n p M h T R := by
  apply affordable_of_power hn hp dense long
  exact le_trans (le_of_eq (by ring)) bound

end OnlineReachabilityPreservers.Detour.Interior
