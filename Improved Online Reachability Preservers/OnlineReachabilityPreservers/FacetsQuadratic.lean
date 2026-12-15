import OnlineReachabilityPreservers.FacetsStripe

/-! Rectangles cut from the quadratic construction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Facets
open Finset

variable {n p M : ℕ}

theorem quadratic_grid (q : ℕ) (prime : Nat.Prime q) : Grid (q^4) (q^5) (q^5*q^1) := by
  let : Fact (Nat.Prime q) := ⟨prime⟩
  obtain ⟨rows,_,ss,free,mass,_⟩ := quadratic_full_three_rows (ZMod q)
    (n := q^4) (p := q^5) (length := q) (degree := q^2) (by simp [ZMod.card])
  exact ⟨rows,fun i => (ss i).1,free,mass.trans (by ring)⟩

theorem quadratic_grid_dual (q : ℕ) (prime : Nat.Prime q) : Grid (q^5) (q^4) (q^5*q^1) := by
  let : Fact (Nat.Prime q) := ⟨prime⟩
  obtain ⟨rows,_,ss,free,mass,_⟩ := quadratic_full_three_rows (ZMod q)
    (n := q^5) (p := q^4) (length := q^2) (degree := q) (by simp [ZMod.card])
  exact ⟨rows,fun i => (ss i).1,free,mass.trans (by ring)⟩

theorem quadratic (hn : 0 < n) (hp : 0 < p) (top : Weave.Ceiling n p M)
    (aspect : (max n p)^4 ≤ (min n p)^5) :
    (max n p)^4*(min n p)^1 ≤ (32*M)^4 := by
  rcases le_total n p with h|h
  · rw [max_eq_right h,min_eq_left h] at aspect ⊢
    exact stripe hn hp top (by decide) aspect quadratic_grid
  rw [max_eq_left h,min_eq_right h] at aspect ⊢
  exact transpose_stripe hp hn top (by decide) aspect quadratic_grid_dual

end OnlineReachabilityPreservers.Facets
