import OnlineReachabilityPreservers.MarkedCycleTransversal

/-! Use the actual retained mass to choose thresholds for the cycle-pair
tests in output-average cleaning. -/

namespace OnlineReachabilityPreservers
open Finset SimpleGraph

/-- It suffices to hit original cycle pairs at roots that can require
splitting in a retained output-average rectangle. -/
def incidenceCyclePairMaskFitsOutputAverage {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (half : Bool) (deleted : Finset (Fin p × Fin n)) : Prop :=
  let kept := erasePieceIncidences paths deleted
  let K := ∑ i, (kept i).length
  (∀ i, (2*K/49)/p < (kept i).length → incidenceCyclePairMaskHitsAt paths deleted k (.inl i)) ∧
    (half = true → ∀ v, (2*K/49)/n < (occurrences (fun i => (kept i).toFinset) v).card →
      incidenceCyclePairMaskHitsAt paths deleted k (.inr v))

/-- Erase an occupied mask of at most half the original mass.
Test only roots beyond the widths guaranteed by a mass-retaining rectangle. -/
theorem regularization_list_output_average_of_incidence_cycle_pair_mask {n p k : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (deleted : Finset (Fin p × Fin n)) (occupied : deleted ⊆ pieceIncidences paths univ)
    (fits : incidenceCyclePairMaskFitsOutputAverage (k := k) paths half deleted)
    (small : 2*deleted.card ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 392*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (paths i).length
  let kept := erasePieceIncidences paths deleted
  let K := ∑ i, (kept i).length
  have sub (i : Fin p) : (kept i).Sublist (paths i) := erasePieceIncidences_sublist paths deleted i
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have keptAllowed := localOrderAdmissible_of_sublist simple sub allowed
  have mass : K + (pieceIncidences paths univ ∩ deleted).card = M :=
    erasePieceIncidences_mass_add_loss simple univ deleted
  rw [inter_eq_right.mpr occupied] at mass
  change 2*deleted.card ≤ M at small
  have retained : M ≤ 2*K := by omega
  have upper : K ≤ M := by omega
  refine regularization_list_output_average_of_dense_rectangle_splits (k := k) kept keptSimple half ?_
    hn hp dense long retained upper
  intro A B
  dsimp only
  intro rectangleMass _
  let rectangle := restrictListPaths kept A B
  let m := ∑ i : B, (rectangle i).length
  let D := 2*m/n
  let L := 2*m/p
  have keptMass : K ≤ 49*m := rectangleMass
  have threshold : 2*K/49 ≤ 2*m := by omega
  have vWidth : (2*K/49)/n ≤ D := Nat.div_le_div_right threshold
  have rWidth : (2*K/49)/p ≤ L := Nat.div_le_div_right threshold
  have rectangleSimple (i : B) : (rectangle i).Nodup := restrictListPath_nodup (keptSimple i.val) A
  have restricted : localOrderAdmissible half k rectangle := by
    cases half
    · exact restrictListPaths_fullFree keptSimple keptAllowed A B
    · exact restrictListPaths_halfFree keptSimple keptAllowed A B
  let hom : pathIncidenceGraph rectangle →g pathIncidenceGraph kept :=
    pathIncidenceGraph_hom Subtype.val Subtype.val (fun {_ _} on => mem_restrictListPath.mp on)
  have vertexMap : Function.Injective hom :=
    Sum.map_injective.mpr ⟨Subtype.val_injective,Subtype.val_injective⟩
  have edgeMap : Set.InjOn (Sym2.map hom) (pathIncidenceGraph rectangle).edgeSet :=
    fun {_ _} _ _ same => Sym2.map.injective vertexMap same
  have rowLength (i : B) : (rectangle i).length ≤ (kept i.val).length := calc
    _ = ((kept i.val).toFinset ∩ A).card := restrictListPath_length (keptSimple i.val) A
    _ ≤ _ := (card_le_card inter_subset_left).trans (List.toFinset_card_le _)
  have vertexDegree (x : A) : (occurrences (fun i : B => (rectangle i).toFinset) x).card ≤
      (occurrences (fun i => (kept i).toFinset) x.val).card := by
    apply card_le_card_of_injOn Subtype.val
    · intro i on
      have kept : x ∈ rectangle i := List.mem_toFinset.mp
        ((mem_occurrences (marks := fun j : B => (rectangle j).toFinset)).mp on)
      exact mem_occurrences.mpr (List.mem_toFinset.mpr (mem_restrictListPath.mp kept))
    · exact Subtype.val_injective.injOn
  have rows (i : B) (wide : L < (rectangle i).length) :
      NoShortCyclePairAt (pathIncidenceGraph rectangle) k (.inl i) := by
    have original := noShortCyclePairAt_erase_of_mask_hits
      (fits.1 i.val ((rWidth.trans_lt wide).trans_le (rowLength i)))
    exact original.of_edge_injective_hom hom edgeMap
  cases half
  · exact listRegularizedPaths_fullFree_of_row_cycle_pairs rectangleSimple restricted D L rows
  · have vertices (x : A) (wide : D < (occurrences (fun i : B => (rectangle i).toFinset) x).card) :
        NoShortCyclePairAt (pathIncidenceGraph rectangle) k (.inr x) := by
      have original := noShortCyclePairAt_erase_of_mask_hits
        (fits.2 rfl x.val ((vWidth.trans_lt wide).trans_le (vertexDegree x)))
      exact original.of_edge_injective_hom hom edgeMap
    exact listRegularizedPaths_admissible_of_local_cycle_pairs rectangleSimple restricted D L rows vertices

/-- The output-average mask criterion also yields a distinct nonempty
witness for distinct nonempty simple input at cutoffs of at least two. -/
theorem regularization_literal_output_average_of_incidence_cycle_pair_mask
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n))
    (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (deleted : Finset (Fin p × Fin n)) (occupied : deleted ⊆ pieceIncidences paths univ)
    (fits : incidenceCyclePairMaskFitsOutputAverage (k := k) paths half deleted)
    (small : 2*deleted.card ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧
      M ≤ 7056*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        listOutputAverageCaps clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, nonempty, simple, free, retained, upper, caps⟩ :=
    regularization_list_output_average_distinct_of_indexed
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) allowed two hn hp dense
      (fun long => regularization_list_output_average_of_incidence_cycle_pair_mask paths
        (fun i => (valid i).2) allowed hn hp dense long deleted occupied fits small)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨nonempty i, simple i⟩, free, retained, upper, caps⟩

end OnlineReachabilityPreservers
