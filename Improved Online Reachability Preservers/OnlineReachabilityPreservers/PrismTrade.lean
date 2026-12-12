import OnlineReachabilityPreservers.PrismFrozen
import OnlineReachabilityPreservers.WeaveIndex

/-! Combine the modular construction with the quadratic, balanced
and Hermitian incidence constructions at the same two budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Prism

theorem lower {n p M : ℕ} (hn : 0 < n) (hp : 0 < p) (top : Weave.Ceiling n p M)
    (big : max n p ≤ M) :
    let a := max n p
    let b := min n p
    a^36*b^9 ≤ (512*M)^41 ∨ a^10*b^2 ≤ (512*M)^11 := by
  intro a b
  by_contra! high
  have test : Test b a (512*M) := by
    apply eighth
    · rw [mul_assoc,mul_comm (b^9)]
      exact high.1.le.trans (Nat.le_mul_of_pos_left _ (by positivity))
    rw [mul_assoc,mul_comm (b^2)]
    exact high.2.le.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have either : Test n p (512*M) ∨ Test p n (512*M) := by
    unfold a b at test
    rcases le_total n p with le|le
    · exact .inl (by rwa [min_eq_left le,max_eq_right le] at test)
    exact .inr (by rwa [min_eq_right le,max_eq_left le] at test)
  obtain ⟨v,hv,q,hq,out,_,ss,free,lo,_⟩ := frozen hn hp (by omega) (by omega) either
  have := top.smaller hv hq out (fun i => (ss i).2) free
  omega

theorem trade {a b z : ℕ} (a1 : 1 ≤ a) (b1 : 1 ≤ b) (large : a ≤ z)
    (cube : b^4 ≤ z^3) (quad : a^6 ≤ z^5 ∨ a^2*b^5 ≤ z^5)
    (herm : a^10 ≤ z^8 ∨ a^3*b^8 ≤ z^8) (box : a^36*b^9 ≤ z^41 ∨ a^10*b^2 ≤ z^11) :
    (a*b)^32 ≤ a^3*z^48 ∧ (a*b)^98 ≤ b^15*z^147 := by
  have z1 := a1.trans large
  suffices a^29*b^32 ≤ z^48 ∧ a^98*b^83 ≤ z^147 by
    constructor
    · rw [show (a*b)^32 = a^3*(a^29*b^32) by ring]
      exact Nat.mul_le_mul_left _ this.1
    rw [show (a*b)^98 = b^15*(a^98*b^83) by ring]
    exact Nat.mul_le_mul_left _ this.2
  have grow {i j k l : ℕ} (f : i ≤ k) (g : j ≤ l) : a^i*b^j ≤ a^k*b^l :=
    Nat.mul_le_mul (Nat.pow_le_pow_right a1 f) (Nat.pow_le_pow_right b1 g)
  rcases quad with balanced | thin
  · rcases herm with h|h
    · constructor
      · calc
          _ ≤ a^30*b^32 := grow (by decide) le_rfl
          _ = (a^10)^3*(b^4)^8 := by ring
          _ ≤ (z^8)^3*(z^3)^8 := Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left cube _)
          _ = _ := by ring
      calc
        _ ≤ a^100*b^88 := grow (by decide) (by decide)
        _ = (a^10)^10*(b^4)^22 := by ring
        _ ≤ (z^8)^10*(z^3)^22 := Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left cube _)
        _ = z^146 := by ring
        _ ≤ _ := Nat.pow_le_pow_right z1 (by decide)
    constructor
    · calc
        _ ≤ a^30*b^32 := grow (by decide) le_rfl
        _ = (a^6)^3*(a^3*b^8)^4 := by ring
        _ ≤ (z^5)^3*(z^8)^4 := Nat.mul_le_mul (Nat.pow_le_pow_left balanced _) (Nat.pow_le_pow_left h _)
        _ = z^47 := by ring
        _ ≤ _ := Nat.pow_le_pow_right z1 (by decide)
    calc
      _ ≤ a^99*b^88 := grow (by decide) (by decide)
      _ = (a^6)^11*(a^3*b^8)^11 := by ring
      _ ≤ (z^5)^11*(z^8)^11 := Nat.mul_le_mul (Nat.pow_le_pow_left balanced _) (Nat.pow_le_pow_left h _)
      _ = z^143 := by ring
      _ ≤ _ := Nat.pow_le_pow_right z1 (by decide)
  rcases box with small|wide
  · constructor
    · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      calc
        _ = (a^36*b^9)*(a^2*b^5)^11 := by ring
        _ ≤ z^41*(z^5)^11 := Nat.mul_le_mul small (Nat.pow_le_pow_left thin _)
        _ = _ := by ring
    calc
      _ = (a^36*b^9)^2*(a^2*b^5)^13 := by ring
      _ ≤ (z^41)^2*(z^5)^13 := Nat.mul_le_mul (Nat.pow_le_pow_left small _) (Nat.pow_le_pow_left thin _)
      _ = _ := by ring
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      _ = a^116*b^128 := by ring
      _ ≤ a^116*b^129 := grow le_rfl (by decide)
      _ = (a^10*b^2)^7*(a^2*b^5)^23 := by ring
      _ ≤ (z^11)^7*(z^5)^23 := Nat.mul_le_mul (Nat.pow_le_pow_left wide _) (Nat.pow_le_pow_left thin _)
      _ = _ := by ring
  calc
    _ ≤ a^98*b^84 := grow le_rfl (by decide)
    _ = (a^10*b^2)^7*(a^2*b^5)^14 := by ring
    _ ≤ (z^11)^7*(z^5)^14 := Nat.mul_le_mul (Nat.pow_le_pow_left wide _) (Nat.pow_le_pow_left thin _)
    _ = _ := by ring

end OnlineReachabilityPreservers.Prism
