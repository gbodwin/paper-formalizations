import OnlineReachabilityPreservers.FacetsInverse

/-! Sharpness within the five numerical inequalities only. No extremal examples are asserted. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Facets
open Finset
variable {t : ℕ}

theorem middle_model (ht : 1 < t) :
    Bands (t^72) (t^60) t 1 ∧ (t^72)^4 ≤ (t^60)^5 ∧ (t^60)^8 ≤ (t^72)^7 ∧
      t^72 < t^73 ∧ t^60 < t^61 := by
  have inc {i j : ℕ} (h : i < j) : t^i < t^j := Nat.pow_lt_pow_right ht h
  have l : (t^72)^4 < (t^60)^5 := by simp only [← pow_mul]; exact inc (by decide)
  have u : (t^60)^8 < (t^72)^7 := by simp only [← pow_mul]; exact inc (by decide)
  refine ⟨⟨fun h => (l.not_ge h).elim,fun _ => ?_,fun _ => ?_,fun h => (u.not_ge h).elim,?_⟩,
    l.le,u.le,inc (by decide),inc (by decide)⟩
  · unfold Bound
    exact le_of_eq (by ring)
  · unfold Bound
    exact le_of_eq (by ring)
  · simp only [Bound,one_pow,mul_one,← pow_add]
    exact (inc (by decide)).le

theorem upper_model (ht : 1 < t) :
    Bands (t^45) (t^42) t 1 ∧ (t^45)^7 ≤ (t^42)^8 ∧
      t^45 < t^46 ∧ t^42 < t^43 := by
  have inc {i j : ℕ} (h : i < j) : t^i < t^j := Nat.pow_lt_pow_right ht h
  have l : (t^45)^4 < (t^42)^5 := by simp only [← pow_mul]; exact inc (by decide)
  have u : (t^45)^7 < (t^42)^8 := by simp only [← pow_mul]; exact inc (by decide)
  refine ⟨⟨fun h => (l.not_ge h).elim,fun _ => ?_,fun h => (u.not_ge h).elim,fun _ => ?_,?_⟩,
    u.le,inc (by decide),inc (by decide)⟩
  · simp only [Bound,one_pow,mul_one,← pow_mul,← pow_add]
    exact (inc (by decide)).le
  · unfold Bound
    exact le_of_eq (by ring)
  · unfold Bound
    exact le_of_eq (by ring)

end OnlineReachabilityPreservers.Facets
