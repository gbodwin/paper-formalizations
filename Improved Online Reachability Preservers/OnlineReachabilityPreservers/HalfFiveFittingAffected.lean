import OnlineReachabilityPreservers.HalfFiveForcedPieceChoices

/-! Half-five cleaning from the affected incidences of a fitting support. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- Choose a fitting incidence support before forming the matching constraints.
Every matching edge uses two affected incidences of that support. Unaffected
incidences therefore contribute twice to the margin test. -/
theorem regularization_list_frozen_half_five_of_fitting_supported_affected
    {n p : ℕ} {paths : Fin p → List (Fin n)}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (certificate :
      let M := ∑ i, (paths i).length
      let D := 4 * M / n
      let L := 4 * M / p
      ∃ A : Finset (ListVertexBlockIndex paths D), A.card ≤ n ∧
      ∃ B : Finset (ListBlockIndex (splitListVertices paths D) L), B.card ≤ p ∧
      ∃ support ⊆ degreeFirstRectangleIncidences paths D L A B,
      ∃ selected : Fin p → Fin p → Finset (ℕ × ℕ),
        (∀ a b, a < b → forcedDegreeFirstPieceCells support a b ⊆ selected a b ∧
          PiecePairMatching (selected a b)) ∧
        support.card + (support \ selectedDegreeFirstAffected support selected).card ≥ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let D := 4 * M / n
  let L := 4 * M / p
  let all := pieceIncidences (listRegularizedPaths paths D L) univ
  obtain ⟨A,vertexFit,B,rowFit,support,inside,selected,eligible,retained⟩ := certificate
  have valid : support ⊆ all := inside.trans (filter_subset _ _)
  have two : HalfBridgeFree (Before paths) 2 := fun {_} h => free (h.trans (by decide))
  have witness := (rejected_piece_edges_supported_iff_forced_cells simple two valid selected).mpr
    (fun a b earlier => (eligible a b earlier).1)
  obtain ⟨cover,covered,matching,exactCount,_,matched,_,clear⟩ :=
    exists_selected_degree_first_cover_and_matching simple free valid selected
      (fun a b earlier => (eligible a b earlier).2) witness
  let affected := selectedDegreeFirstAffected support selected
  let kept := support \ cover
  have affectedIn : affected ⊆ support := filter_subset _ _
  have split := card_sdiff_add_card_eq_card affectedIn
  have keptSize := card_sdiff_add_card_eq_card covered
  have limit := SelectedDegreeFirstConflict.two_mul_matching_card_le_affected matched
  change M ≤ support.card + (support \ affected).card at retained
  change 2 * matching.card ≤ affected.card at limit
  have enough : M ≤ 2 * kept.card := by
    change M ≤ 2 * (support \ cover).card
    omega
  have charge {q r : ℕ} (fit : r ≤ q) : 4 * (((M - 1) / (4 * q)) * r) ≤ M - 1 := calc
    _ ≤ 4 * (((M - 1) / (4 * q)) * q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fit)
    _ = ((M - 1) / (4 * q)) * (4 * q) := by ring
    _ ≤ M - 1 := Nat.div_mul_le_self _ _
  have Mpos : 0 < M := hn.trans_le dense
  have margin : ((M - 1) / (4 * n)) * A.card + ((M - 1) / (4 * p)) * B.card < kept.card := by
    have aBound := charge vertexFit
    have bBound := charge rowFit
    omega
  exact regularization_list_frozen_half_five_of_supported_rounded_rectangle simple free hn hp dense long
    ⟨A,vertexFit,B,rowFit,kept,sdiff_subset.trans inside,clear,margin⟩

/-- The fitted support certificate also supplies a distinct nonempty
half-five witness for literal simple path systems. -/
theorem regularization_list_frozen_half_five_distinct_of_fitting_supported_affected
    {n p : ℕ} {paths : Fin p → List (Fin n)} (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (certificate :
      let M := ∑ i, (paths i).length
      let D := 4 * M / n
      let L := 4 * M / p
      ∃ A : Finset (ListVertexBlockIndex paths D), A.card ≤ n ∧
      ∃ B : Finset (ListBlockIndex (splitListVertices paths D) L), B.card ≤ p ∧
      ∃ support ⊆ degreeFirstRectangleIncidences paths D L A B,
      ∃ selected : Fin p → Fin p → Finset (ℕ × ℕ),
        (∀ a b, a < b → forcedDegreeFirstPieceCells support a b ⊆ selected a b ∧
          PiecePairMatching (selected a b)) ∧
        support.card + (support \ selectedDegreeFirstAffected support selected).card ≥ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 8 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := true) (retention := 8)
    paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
    (fun long => regularization_list_frozen_half_five_of_fitting_supported_affected (fun i => (valid i).2)
      free hn hp dense long certificate)

end OnlineReachabilityPreservers
