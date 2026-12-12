import OnlineReachabilityPreservers.WeavePower
import OnlineReachabilityPreservers.HermitianThreeRows

/-! Use both orientations of the Hermitian incidence construction
on rectangles, at a field order just above the eighth root. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Weave
open Finset
variable {n p M : ℕ}

private theorem stripe_ceiling {q b m : ℕ} (pb : 0 < b) (pq : 0 < q)
    (cap : q^10 ≤ (256*(q^7/b+1))*m) : q^10 ≤ 512*m ∨ q^3*b ≤ 512*m := by
  by_cases small : q^7 ≤ b
  · left
    have d : q^7/b ≤ 1 := (Nat.div_le_div_right small).trans_eq (Nat.div_self pb)
    exact cap.trans (Nat.mul_le_mul_right _ (by omega))
  right
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q^7 by positivity)
  calc
    _ = q^10*b := by ring
    _ ≤ (256*(q^7/b+1))*m*b := Nat.mul_le_mul_right _ cap
    _ = 256*((q^7/b+1)*b)*m := by ring
    _ ≤ 256*(2*q^7)*m := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self (q^7) b
      omega
    _ = _ := by ring

theorem hermitian (hn : 0 < n) (hp : 0 < p)
    (top : Ceiling n p M) :
    (max n p)^10 ≤ (512*M)^8 ∨ (max n p)^3*(min n p)^8 ≤ (512*M)^8 := by
  obtain ⟨q,prime,lo,hi⟩ := prime_above_root (by decide : 0 < 8) (hn.trans_le (le_max_left n p))
  let : Fact (Nat.Prime q) := ⟨prime⟩
  let b := min n p
  have pb : 0 < b := lt_min hn hp
  have cover : q^7 ≤ (q^7/b+1)*b := (Nat.div_lt_iff_lt_mul pb).mp (Nat.lt_succ_self _ ) |>.le
  have cap : q^10 ≤ 256*(q^7/b+1)*M := by
    rcases le_total n p with h|h
    · rw [max_eq_right h] at hi
      obtain ⟨rows,_,ss,free,mass,_⟩ := hermitian_full_three_rows (ZMod q)
        (n := q^7) (p := q^8) (length := q^2) (degree := q^3) (by simp [ZMod.card])
      have le := scaled_rectangle_mass_bound (half := false) (k := 3)
        (Nat.succ_pos (q^7/b)) (by decide : 0 < 256) top
        (cover.trans (Nat.mul_le_mul_left _ (min_le_left n p))) hi rows (fun i => (ss i).1) free
      rwa [mass,show q^8*q^2 = q^10 by ring] at le
    · rw [max_eq_left h] at hi
      obtain ⟨rows,_,ss,free,mass,_⟩ := hermitian_full_three_rows (ZMod q)
        (n := q^8) (p := q^7) (length := q^3) (degree := q^2) (by simp [ZMod.card])
      have le := scaled_rectangle_mass_bound (half := false) (k := 3)
        (by decide : 0 < 256) (Nat.succ_pos (q^7/b)) top hi
        (cover.trans (Nat.mul_le_mul_left _ (min_le_right n p))) rows (fun i => (ss i).1) free
      rwa [mass,show q^7*q^3 = q^10 by ring,mul_comm _ 256] at le
  rcases stripe_ceiling pb prime.pos cap with left|right
  · left
    exact (Nat.pow_le_pow_left lo 10).trans (by rw [show (q^8)^10 = (q^10)^8 by ring]; exact Nat.pow_le_pow_left left _)
  · right
    refine (Nat.mul_le_mul_right (b^8) (Nat.pow_le_pow_left lo 3)).trans ?_
    rw [show (q^8)^3*b^8 = (q^3*b)^8 by ring]
    exact Nat.pow_le_pow_left right _

end OnlineReachabilityPreservers.Weave
