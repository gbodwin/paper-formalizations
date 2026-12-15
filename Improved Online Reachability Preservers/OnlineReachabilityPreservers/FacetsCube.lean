import OnlineReachabilityPreservers.FacetsHermitian

/-! Rectangles cut from the cube construction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Facets
open Finset

variable {n p M : ℕ}

theorem cube_grid (q : ℕ) (prime : Nat.Prime q) : Grid (q^3) (q^3) (q^3*q^1) := by
  let : Fact (Nat.Prime q) := ⟨prime⟩
  obtain ⟨rows,_,ss,free,mass,_⟩ := prime_moment_full_rows q 3 (by decide)
  exact ⟨rows,fun i => (ss i).2.1,free 3 (min_le_left ..),mass.trans (by ring)⟩

theorem cube (hn : 0 < n) (hp : 0 < p) (top : Weave.Ceiling n p M)
    :
    (min n p)^3*(max n p)^1 ≤ (16*M)^3 := by
  have aspect := Nat.pow_le_pow_left ((min_le_left n p).trans (le_max_left n p)) 3
  rcases le_total n p with h|h
  · rw [max_eq_right h,min_eq_left h] at aspect ⊢
    exact transpose_stripe hp hn top (by decide) aspect cube_grid
  rw [max_eq_left h,min_eq_right h] at aspect ⊢
  exact stripe hn hp top (by decide) aspect cube_grid

end OnlineReachabilityPreservers.Facets
