import OnlineReachabilityPreservers.FullSevenSequentialRepair
import OnlineReachabilityPreservers.HalfSixLinearIntervalObstructions
import OnlineReachabilityPreservers.HalfSixRowColumnPairs

/-! Interval covers from the number of distinct row and column pairs after an erasure. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Keep an independent set in the graph of distinct projected pairs. -/
theorem exists_halfSixInterval_cover_of_sparse_row_column_pairs {n p D : ℕ}
    (paths : Fin p → List (Fin n))
    (sparse : (halfSixRowColumnPairs paths).card ≤ D * (pieceIncidences paths univ).card) :
    ∃ deleted ⊆ pieceIncidences paths univ,
      HalfSixIntervalTriangleIncidenceCover paths deleted ∧
      (pieceIncidences paths univ).card ≤
        (2 * D + 1) * ((pieceIncidences paths univ).card - deleted.card) := by
  obtain ⟨deleted, occupied, hits, mass⟩ := finite_hitting_set_of_linear_count
    (pieceIncidences paths univ) (halfSixRowColumnPairs paths) D
    (fun _ on => halfSixRowColumnPairs_supported on)
    (fun _ on => (halfSixRowColumnPairs_card_and_position on).1.ge) sparse
  exact ⟨deleted, occupied,
    halfSixIntervalTriangleIncidenceCover_of_hits_row_column_pairs paths deleted hits, mass⟩

/-- The pair graph can be formed again after an initial erasure. A pair can disappear
when every witnessing pattern loses a comparison, even if both endpoints survive. -/
theorem exists_halfSixInterval_cover_of_sparse_residual_row_column_pairs {n p D : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (first : Finset (Fin p × Fin n)) (occupied : first ⊆ pieceIncidences paths univ)
    (sparse : let residual := erasePieceIncidences paths first
      (halfSixRowColumnPairs residual).card ≤ D * (pieceIncidences residual univ).card) :
    ∃ deleted ⊆ pieceIncidences paths univ, first ⊆ deleted ∧
      HalfSixIntervalTriangleIncidenceCover paths deleted ∧
      (pieceIncidences (erasePieceIncidences paths first) univ).card ≤
        (2 * D + 1) * ((pieceIncidences paths univ).card - deleted.card) := by
  let residual := erasePieceIncidences paths first
  have residualSimple (i : Fin p) : (residual i).Nodup :=
    (erasePieceIncidences_sublist paths first i).nodup (simple i)
  have residualGround : pieceIncidences residual univ = pieceIncidences paths univ \ first := by
    ext ⟨i, x⟩
    simp [residual, mem_pieceIncidences, mem_erasePieceIncidences]
  obtain ⟨extra, fresh, cover, mass⟩ := exists_halfSixInterval_cover_of_sparse_row_column_pairs residual sparse
  have extraInOriginal : extra ⊆ pieceIncidences paths univ := by
    rw [residualGround] at fresh
    exact fresh.trans sdiff_subset
  have disjoint : Disjoint first extra := by
    rw [residualGround] at fresh
    exact disjoint_left.mpr (fun _ on extraOn => (mem_sdiff.mp (fresh extraOn)).2 on)
  refine ⟨first ∪ extra, union_subset occupied extraInOriginal, subset_union_left, ?_, ?_⟩
  · apply (halfSixIntervalTriangleIncidenceCover_iff_erase paths simple _).mpr
    rw [← erasePieceIncidences_union]
    exact (halfSixIntervalTriangleIncidenceCover_iff_erase residual residualSimple extra).mp cover
  · have same : (pieceIncidences paths univ).card - (first ∪ extra).card =
        (pieceIncidences residual univ).card - extra.card := by
      rw [card_union_of_disjoint disjoint, residualGround, card_sdiff_of_subset occupied, Nat.sub_sub]
    rwa [same]

/-- Sparse residual pairs give an indexed half-six witness. The factor `c`
accounts for the mass retained after opposite pruning and the initial erasure. -/
theorem regularization_list_output_average_half_six_of_sparse_residual_row_column_pairs
    {n p D c : ℕ} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (first : Finset (Fin p × Fin n))
    (occupied : first ⊆ pieceIncidences (removeOppositeIntersections paths) univ)
    (sparse : let residual := erasePieceIncidences (removeOppositeIntersections paths) first
      (halfSixRowColumnPairs residual).card ≤ D * (pieceIncidences residual univ).card)
    (retained : (∑ i, (paths i).length) ≤
      c * (pieceIncidences (erasePieceIncidences (removeOppositeIntersections paths) first) univ).card) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * (c * (2 * D + 1))) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let pruned := removeOppositeIntersections paths
  let M := ∑ i, (paths i).length
  let K := ∑ i, (pruned i).length
  let r := c * (2 * D + 1)
  have simplePruned (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have cardGround : (pieceIncidences pruned univ).card = K := pieceIncidences_card simplePruned univ
  obtain ⟨deleted, supported, _, cover, mass⟩ :=
    exists_halfSixInterval_cover_of_sparse_residual_row_column_pairs
      pruned simplePruned first occupied sparse
  rw [cardGround] at mass
  have fit : deleted.card ≤ K := (card_le_card supported).trans_eq cardGround
  have paid : M + r * deleted.card ≤ r * K := by
    have bound : M ≤ r * (K - deleted.card) := by
      simpa only [r, Nat.mul_assoc] using retained.trans (Nat.mul_le_mul_left c mass)
    calc
      _ ≤ r * (K - deleted.card) + r * deleted.card := Nat.add_le_add_right bound _
      _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel fit]
  apply regularization_list_output_average_half_six_of_interval_triangle_cover
    (r := r) paths simple free hn hp dense long deleted cover
  dsimp only
  rw [inter_eq_right.mpr supported]
  exact paid

/-- The residual criterion also supplies distinct nonempty output rows. -/
theorem regularization_literal_output_average_half_six_of_sparse_residual_row_column_pairs
    {n p D c : ℕ} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (first : Finset (Fin p × Fin n))
    (occupied : first ⊆ pieceIncidences (removeOppositeIntersections paths) univ)
    (sparse : let residual := erasePieceIncidences (removeOppositeIntersections paths) first
      (halfSixRowColumnPairs residual).card ≤ D * (pieceIncidences residual univ).card)
    (retained : (∑ i, (paths i).length) ≤
      c * (pieceIncidences (erasePieceIncidences (removeOppositeIntersections paths) first) univ).card) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (7056 * (c * (2 * D + 1))) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v, vFit, q, qFit, clean, distinctClean, nonempty, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half := true) (retention := 392 * (c * (2 * D + 1))) paths distinct (fun i => (valid i).1)
      (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_sparse_residual_row_column_pairs
        paths (fun i => (valid i).2) free hn hp dense long first occupied sparse retained)
  rw [show 18 * (392 * (c * (2 * D + 1))) = 7056 * (c * (2 * D + 1)) by ring] at retain
  exact ⟨v, vFit, q, qFit, clean, distinctClean, fun i => ⟨nonempty i, simple i⟩,
    allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
