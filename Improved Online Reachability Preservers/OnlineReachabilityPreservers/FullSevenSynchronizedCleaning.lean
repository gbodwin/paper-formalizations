import OnlineReachabilityPreservers.SynchronizedFullCleaning

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Cut the rows together with their reverse partners, keep a heavy
subfamily within the original row budget, and then split and trim the
vertices. The premise pays the original lower caps from the retained mass. -/
theorem regularization_list_frozen_full_seven_of_synchronized_kept_mass {n p M a b retention : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7) (triangleFree : IsEmpty (DirectedRowTriangle paths))
    (hn : 0<n) (hp : 0<p) (dense : 8*n≤M) (long : 8*p≤M) (denom : 0<b) (keeps : 0<retention)
    (upper : (∑ i, (paths i).length)≤M) (initial : a*M≤b*(∑ i, (paths i).length))
    (score : let x : ℝ := 31*(a:ℝ)/(31*b+16*a)
      1/(retention:ℝ)+1/2 ≤ x-(2/31)*x^2) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_of_synchronized_kept_mass paths simple free (by decide)
    (noDistinctRowComparisonCyclesThrough_three_iff.mpr triangleFree) hn hp dense long denom keeps upper initial score

/-- The row-first construction keeps one eighth of the original mass
when no directed triangle uses three distinct rows. -/
theorem regularization_list_frozen_full_seven_of_no_distinct_row_triangle {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7) (triangleFree : IsEmpty (DirectedRowTriangle paths))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_of_no_distinct_row_cycles paths simple free (by decide)
    (noDistinctRowComparisonCyclesThrough_three_iff.mpr triangleFree) hn hp dense long

/-- Distinct nonempty input has a distinct nonempty witness with the
same one-eighth retention and original caps. -/
theorem regularization_literal_frozen_full_seven_of_no_distinct_row_triangle {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i≠[]) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7) (triangleFree : IsEmpty (DirectedRowTriangle paths))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_literal_frozen_full_of_no_distinct_row_cycles paths distinct nonempty simple free (by decide)
    (noDistinctRowComparisonCyclesThrough_three_iff.mpr triangleFree) hn hp dense

/-- It suffices to erase at most two sevenths of the original incidences
to eliminate directed triangles on three distinct rows. The witness
keeps one 232nd of the original mass and all four original caps. -/
theorem regularization_list_frozen_full_seven_of_distinct_row_triangle_erasure {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7) (deleted : Finset (Fin p × Fin n))
    (triangleFree : IsEmpty (DirectedRowTriangle (erasePieceIncidences paths deleted)))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (cost : 7*(pieceIncidences paths univ ∩ deleted).card≤2*(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤232*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_of_distinct_row_cycle_erasure paths simple free (by decide) deleted
    (noDistinctRowComparisonCyclesThrough_three_iff.mpr triangleFree) hn hp dense long cost

/-- The same two-sevenths erasure condition gives a distinct nonempty
witness for literal input. -/
theorem regularization_literal_frozen_full_seven_of_distinct_row_triangle_erasure {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i≠[]) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7) (deleted : Finset (Fin p × Fin n))
    (triangleFree : IsEmpty (DirectedRowTriangle (erasePieceIncidences paths deleted)))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (cost : 7*(pieceIncidences paths univ ∩ deleted).card≤2*(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤232*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_literal_frozen_full_of_distinct_row_cycle_erasure paths distinct nonempty simple free (by decide) deleted
    (noDistinctRowComparisonCyclesThrough_three_iff.mpr triangleFree) hn hp dense cost

end OnlineReachabilityPreservers
