import OnlineReachabilityPreservers.CurveConstruction

/-! Two ranges of growing aspect ratio at the original half maximum.
The budgets can be exchanged, and no common field size is assumed. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The quadratic range. Compare the fifth power of one budget to the
fourth power of the other, up to a factor of 512 in either direction. -/
theorem localOrderDistinctExtremal_frozen_full_three_quadratic_range {n p : ℕ}
    (large : 500000^9 ≤ n*p)
    (band : (n^5 ≤ 512*p^4 ∧ p^4 ≤ 512*n^5) ∨ (p^5 ≤ 512*n^4 ∧ n^4 ≤ 512*p^5)) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v),
        Function.Injective rows ∧ (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  rcases band with ⟨hn,hp⟩ | ⟨hp,hn⟩
  · exact Curve.comparison (s := 3) (c := 2) (i := 1) (j := 2) (by unfold Curve.Shape; decide)
      large hn hp
  · exact Curve.comparison (s := 3) (c := 2) (i := 2) (j := 1) (by unfold Curve.Shape; decide)
      large hn hp

/-- The Hermitian range. Compare the eighth power of one budget to the
seventh power of the other, up to a factor of 512 in either direction. -/
theorem localOrderDistinctExtremal_frozen_full_three_hermitian_range {n p : ℕ}
    (large : 500000^15 ≤ n*p)
    (band : (n^8 ≤ 512*p^7 ∧ p^7 ≤ 512*n^8) ∨ (p^8 ≤ 512*n^7 ∧ n^7 ≤ 512*p^8)) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v),
        Function.Injective rows ∧ (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  rcases band with ⟨hn,hp⟩ | ⟨hp,hn⟩
  · exact Curve.comparison (s := 5) (c := 7) (i := 2) (j := 3) (by unfold Curve.Shape; decide)
      large hn hp
  · exact Curve.comparison (s := 5) (c := 7) (i := 3) (j := 2) (by unfold Curve.Shape; decide)
      large hn hp

end OnlineReachabilityPreservers
