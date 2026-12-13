import OnlineReachabilityPreservers.WideGrowth

/-! Positive lower density of complete dyadic path intervals.
The vertex budget can be prescribed, and the same intervals
work for every vertex budget up to 33/32 times as large. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Wide
open Finset
variable {n p k r H g : ℕ}

theorem combine (hn : 0 < n) (hp : 0 < p)
    (low : (n^4*p^3)^2 ≤ 8^12*H^12)
    (high : H^7 ≤ 1024*n^2*(r*n)^4*2^(6*g)*p^2) :
    p^9 ≤ 2^186*n^8*r^24*2^(36*g) := by
  have seed : n^4*p^3 ≤ 8^6*H^6 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    exact low.trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^28*p^12 by positivity)
  calc
    _ = (n^4*p^3)^7 := by ring
    _ ≤ (8^6*H^6)^7 := Nat.pow_le_pow_left seed _
    _ = 8^42*(H^7)^6 := by ring
    _ ≤ 8^42*(1024*n^2*(r*n)^4*2^(6*g)*p^2)^6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)
    _ = _ := by rw [show 36*g = 6*g*6 by ring,pow_mul 2 (6*g)];ring

theorem count (three : 3 ≤ k) (hp : 0 < p) (fit : 4*p ≤ n) (hr : 64 ≤ r) :
    p^9 ≤ 2^186*n^8*r^24*2^(36*(scales n (4*p) k (r*n)).card) := by
  by_cases big : 2^46*n^3*r^9 ≤ p^4
  · obtain ⟨rows,ss,ok,rich,score⟩ :=
      fixed_vertex_seed hp (by omega) (show 40 ≤ r by omega) big k
    exact combine (by omega) hp score (growth three hp fit (Nat.mul_le_mul_right n hr)
      rows ss ok rich)
  have hn : 0 < n := by omega
  calc
    _ = (p^4)^2*p := by ring
    _ ≤ (2^46*n^3*r^9)^2*n := Nat.mul_le_mul (Nat.pow_le_pow_left (le_of_not_ge big) _) (by omega)
    _ = 2^92*n^7*r^18 := by ring
    _ ≤ 2^186*n^8*r^24 := Nat.mul_le_mul
      (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hn (by decide)))
      (Nat.pow_le_pow_right (by omega) (by decide))
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)

/-- Every marked interval includes both endpoints, and every exact
pair in its rectangle admits a distinct witness at its own original averages. -/
theorem many (three : 3 ≤ k) (hn : 4 ≤ n) (hr : 64 ≤ r) :
    n ≤ 2^213*r^24*2^(36*(scales n n k (r*n)).card) := by
  have bound := count three (show 0 < n/4 by omega) (show 4*(n/4) ≤ n by omega) hr
  have sub := card_le_card (monotone (n:=n) (k:=k) (X:=r*n) (show 4*(n/4) ≤ n by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^8 by positivity)
  calc
    _ = n^9 := by ring
    _ ≤ (8*(n/4))^9 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 8^9*(2^186*n^8*r^24*2^(36*(scales n (4*(n/4)) k (r*n)).card)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ bound
    _ ≤ 8^9*(2^186*n^8*r^24*2^(36*(scales n n k (r*n)).card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 36 sub)))
    _ = _ := by ring

end OnlineReachabilityPreservers.Wide
