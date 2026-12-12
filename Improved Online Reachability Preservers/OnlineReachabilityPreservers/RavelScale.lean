import OnlineReachabilityPreservers.RavelMatching

/-! Moving to the shorter mean after a deletion. Within one residue
class different new blocks must have come from different old blocks. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
variable {n L W C : ℕ} {small large : List (Fin n)}

theorem ratio {M K p : ℕ} (hp : 0 < p) (long : p ≤ K) (keep : M ≤ C*K) :
    M/p ≤ 2*C*(K/p) := by
  have one := Nat.div_pos long hp
  have bound : K ≤ 2*(K/p)*p := by
    have b := Nat.lt_mul_div_succ K hp
    have t := Nat.mul_le_mul_left p (show K/p + 1 ≤ 2*(K/p) by omega)
    rw [mul_comm p (2*(K/p))] at t
    omega
  apply Nat.le_of_mul_le_mul_right _ hp
  have le := (Nat.div_mul_le_self M p).trans (keep.trans (Nat.mul_le_mul_left C bound))
  convert le using 1
  ring

private theorem gap (pos : 0 < L) (wide : 0 < W) (scale : L ≤ 2*C*W)
    (sub : small.Sublist large) (nd : large.Nodup)
    {a b} (ha : a ∈ small) (hb : b ∈ small) (same : large.idxOf a/L = large.idxOf b/L) :
    small.idxOf a/W ≤ small.idxOf b/W + 4*C := by
  have h := Nat.mul_le_mul_left L (near pos sub nd ha hb same)
  have i := Nat.lt_mul_div_succ (small.idxOf a) pos
  have j := Nat.mul_div_le (small.idxOf b) L
  rw [Nat.mul_add,Nat.mul_one] at h i
  have g : small.idxOf a ≤ small.idxOf b + 4*C*W := by
    rw [show 4*C*W = 2*(2*C*W) by ring]
    omega
  exact (Nat.div_le_div_right g).trans_eq (Nat.add_mul_div_right _ _ wide)

private theorem congruent {a b d : ℕ} (ab : a < b+d) (ba : b < a+d) (r : a%d = b%d) :
    a = b := by
  have u := Nat.mod_add_div a d
  have v := Nat.mod_add_div b d
  rcases lt_trichotomy (a/d) (b/d) with l|e|g
  · have t := Nat.mul_le_mul_left d (show a/d+1 ≤ b/d from l)
    rw [Nat.mul_add,Nat.mul_one] at t
    omega
  · rw [e] at u
    omega
  have t := Nat.mul_le_mul_left d (show b/d+1 ≤ a/d from g)
  rw [Nat.mul_add,Nat.mul_one] at t
  omega

theorem residue (pos : 0 < L) (wide : 0 < W) (scale : L ≤ 2*C*W)
    (sub : small.Sublist large) (nd : large.Nodup)
    {a b} (ha : a ∈ small) (hb : b ∈ small) (same : large.idxOf a/L = large.idxOf b/L)
    (modulo : (small.idxOf a/W)%(4*C+1) = (small.idxOf b/W)%(4*C+1)) :
    small.idxOf a/W = small.idxOf b/W := by
  have ab := gap pos wide scale sub nd ha hb same
  have ba := gap pos wide scale sub nd hb ha same.symm
  exact congruent (by omega) (by omega) modulo

end OnlineReachabilityPreservers.Ravel
