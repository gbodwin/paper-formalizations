import OnlineReachabilityPreservers.FullSevenExtensionMonotonicity
import OnlineReachabilityPreservers.FullSevenReverseRowRepair

/-! Original-average full-seven cleaning for exact reverse pairs with a small extension charge. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- Opposite comparisons between exact reverse rows cost at most a
quarter of the mass. A grouped charge of at most one twelfth on the
original pieces leaves enough for the second stage. -/
theorem regularization_list_frozen_full_seven_of_reverse_rows {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (exactReverse : ∀ ⦃i q x y⦄, i ≠ q → Before paths i x y → Before paths q y x →
      paths q = (paths i).reverse)
    (extension : let M := ∑ i, (paths i).length
      12*groupedExtensionCharge paths (splitListPaths paths (4*M/p)) Sigma.fst Sigma.fst ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_sequential_opposite_erasure
    paths simple free hn hp dense long ?_
  let M := ∑ i, (paths i).length
  let width := 4*M/p
  let pieces := splitListPaths paths width
  have widthPos : 0 < width := (four_average_width hp long).1
  have two : BridgeFree (Before paths) 2 := fun _ small => free (small.trans (by decide))
  obtain ⟨deleted,safe,cost⟩ := exists_opposite_erasure_of_reverse_rows paths simple two widthPos
    (fun {_ _ _ _} h first last => exactReverse h first last)
  let reduced := erasePieceIncidences pieces deleted
  have less := groupedExtensionCharge_le_of_sublist paths pieces reduced Sigma.fst Sigma.fst
    (fun i => List.filter_sublist.nodup (simple i.fst)) (erasePieceIncidences_sublist pieces deleted)
  have count : (pieceIncidences pieces univ ∩ deleted).card ≤ deleted.card :=
    card_le_card inter_subset_right
  have prior : 12*groupedExtensionCharge paths pieces Sigma.fst Sigma.fst ≤ M := extension
  refine ⟨deleted,safe,?_⟩
  change (pieceIncidences pieces univ ∩ deleted).card +
    groupedExtensionCharge paths reduced Sigma.fst Sigma.fst ≤ M/3
  omega

/-- The same exact-reverse hypothesis and original-piece charge yield
a distinct nonempty witness in the literal model. -/
theorem regularization_literal_frozen_full_seven_of_reverse_rows {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i ≠ [])
    (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (exactReverse : ∀ ⦃i q x y⦄, i ≠ q → Before paths i x y → Before paths q y x →
      paths q = (paths i).reverse)
    (extension : let M := ∑ i, (paths i).length
      12*groupedExtensionCharge paths (splitListPaths paths (4*M/p)) Sigma.fst Sigma.fst ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_reverse_rows paths simple free hn hp dense long
        (fun {_ _ _ _} h first last => exactReverse h first last) extension

end OnlineReachabilityPreservers
