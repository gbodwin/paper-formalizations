import OnlineReachabilityPreservers.FacetsCombine

/-! Include rectangles beyond the quadratic threshold using the other quadratic estimate. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Facets
open Finset
variable {a b X Y : ℕ}

theorem relax {i j m : ℕ} (pos : 0 < Y) (pm : 0 < m) (le : i ≤ j) (h : X^j ≤ m*Y^j) :
    X^i ≤ m*Y^i := by
  by_cases p : X ≤ Y
  · exact (Nat.pow_le_pow_left p _).trans (Nat.le_mul_of_pos_left _ pm)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_add,← mul_assoc] at h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos d)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_not_ge p) _)).trans h

theorem Bands.wide (h : Bands a b X Y) (ha : 0 < a) (hb : 0 < b) (hy : 0 < Y)
    (aspect : a^11 ≤ b^15) : X^45 ≤ a*Y^45 := by
  rcases le_total (b^5) (a^4) with t|t
  · apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 15)
    calc
      _ = (b^5*X^15)^3 := by ring
      _ ≤ (a^4*Y^15)^3 := Nat.pow_le_pow_left (h.thin t) _
      _ = a^11*(a*Y^45) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ aspect
  rcases le_total (a^7) (b^8) with l|l
  · exact (h.upper ha hb l).1
  exact relax hy ha (by decide) (h.middle ha hb t l).1

theorem Bands.wide_small (h : Bands a b X Y) (ha : 0 < a) (hb : 0 < b) (hy : 0 < Y)
    (aspect : a^56 ≤ b^75) : X^42 ≤ b*Y^42 := by
  rcases le_total (b^5) (a^4) with t|t
  · apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 70)
    calc
      _ = (b^5*X^15)^14 := by ring
      _ ≤ (a^4*Y^15)^14 := Nat.pow_le_pow_left (h.thin t) _
      _ = a^56*Y^210 := by ring
      _ ≤ b^75*Y^210 := Nat.mul_le_mul_right _ aspect
      _ = _ := by ring
  rcases le_total (a^7) (b^8) with l|l
  · exact (h.upper ha hb l).2
  exact relax hy hb (by decide) (h.middle ha hb t l).2

end OnlineReachabilityPreservers.Facets
