import OnlineReachabilityPreservers.FacetsQuadratic

/-! Rectangles cut from the hermitian construction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Facets
open Finset

variable {n p M : ℕ}

theorem hermitian_grid (q : ℕ) (prime : Nat.Prime q) : Grid (q^7) (q^8) (q^8*q^2) := by
  let : Fact (Nat.Prime q) := ⟨prime⟩
  obtain ⟨rows,_,ss,free,mass,_⟩ := hermitian_full_three_rows (ZMod q)
    (n := q^7) (p := q^8) (length := q^2) (degree := q^3) (by simp [ZMod.card])
  exact ⟨rows,fun i => (ss i).1,free,mass.trans (by ring)⟩

theorem hermitian_grid_dual (q : ℕ) (prime : Nat.Prime q) : Grid (q^8) (q^7) (q^8*q^2) := by
  let : Fact (Nat.Prime q) := ⟨prime⟩
  obtain ⟨rows,_,ss,free,mass,_⟩ := hermitian_full_three_rows (ZMod q)
    (n := q^8) (p := q^7) (length := q^3) (degree := q^2) (by simp [ZMod.card])
  exact ⟨rows,fun i => (ss i).1,free,mass.trans (by ring)⟩

theorem hermitian (hn : 0 < n) (hp : 0 < p) (top : Weave.Ceiling n p M)
    (aspect : (max n p)^7 ≤ (min n p)^8) :
    (max n p)^7*(min n p)^2 ≤ (256*M)^7 := by
  rcases le_total n p with h|h
  · rw [max_eq_right h,min_eq_left h] at aspect ⊢
    exact stripe hn hp top (by decide) aspect hermitian_grid
  rw [max_eq_left h,min_eq_right h] at aspect ⊢
  exact transpose_stripe hp hn top (by decide) aspect hermitian_grid_dual

end OnlineReachabilityPreservers.Facets
