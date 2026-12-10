import OnlineReachabilityPreservers.HalfFiveFittedRowRepair
import OnlineReachabilityPreservers.HalfFiveMixedOverlapErasure

/-!
# Sequential path and vertex fitting for half-five regularization

Splitting and trimming the paths first lets the vertex fitting use the retained
mass. This improves the required input mass for fitting both original budgets.
-/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

private theorem path_only_fit_margin {M K R a : ℕ} (positive : 0 < M)
    (lower : 34 * M ≤ 61 * K) (upper : K ≤ M) (split : R + a = K)
    (path : 8 * M * a ≤ K ^ 2) :
    14 * M ≤ 27 * R := by
  have lo : 34 * (M : ℝ) ≤ 61 * (K : ℝ) := by exact_mod_cast lower
  have hi : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast upper
  have paid : 8 * (M : ℝ) * (a : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast path
  have kept : (R : ℝ) + (a : ℝ) = (K : ℝ) := by exact_mod_cast split
  have comparison := mul_nonneg (sub_nonneg.mpr lo)
    (show 0 ≤ 454 * (M : ℝ) - 61 * (K : ℝ) by linarith only [hi, Nat.cast_nonneg (α := ℝ) M])
  have identity : 8 * (M : ℝ) * (K : ℝ) =
      8 * (M : ℝ) * (R : ℝ) + 8 * (M : ℝ) * (a : ℝ) := by rw [← kept]; ring
  have margin : (8 * (M : ℝ)) * ((14 / 27 : ℝ) * (M : ℝ)) ≤
      (8 * (M : ℝ)) * (R : ℝ) := by
    nlinarith only [comparison, paid, identity, sq_nonneg (M : ℝ)]
  have cancelled := le_of_mul_le_mul_left margin
    (show 0 < 8 * (M : ℝ) by have h : 0 < (M : ℝ) := Nat.cast_pos.mpr positive; positivity)
  exact_mod_cast (show (14 : ℝ) * (M : ℝ) ≤ 27 * (R : ℝ) by linarith only [cancelled])

/-- Aligned path splitting and quadratic trimming fit the original row
budget while preserving half-five and bounding every degree by its original value. -/
theorem exists_aligned_path_pieces_with_fitted_budget_and_degrees {n p M : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hp : 0 < p) (long : p ≤ M) (upper : (∑ i, (rows i).length) ≤ M) :
    ∃ q ≤ p, ∃ fitted : Fin q → List (Fin n), ∃ loss : ℕ,
      (∀ i, (fitted i).Nodup) ∧ HalfBridgeFree (Before fitted) 5 ∧
      UniqueOppositePartnersAtVertices fitted ∧ (∀ i, (fitted i).length ≤ 4 * M / p) ∧
      (∑ i, (fitted i).length) + loss = ∑ i, (rows i).length ∧
      8 * M * loss ≤ (∑ i, (rows i).length) ^ 2 ∧
      (∀ v, (occurrences (fun i => (fitted i).toFinset) v).card ≤
        (occurrences (fun i => (rows i).toFinset) v).card) := by
  classical
  let L := 4 * M / p
  let threshold := L / 2 + 1
  have Lpos : 0 < L := (four_average_width hp long).1
  obtain ⟨sizes, pieces, pieceSimple, pieceFree, pieceUnique, width, mass, degrees, remainder⟩ :=
    split_of_local_opposite_partners_with_profile_and_degrees rows simple free unique Lpos
  let J := Σₗ i : Fin p, Fin (sizes i)
  let full : Finset J := univ.filter fun i => L / 2 < (pieces i).length
  have rest : (univ \ full).card ≤ p := by
    have same : univ \ full = univ.filter (fun i => (pieces i).length ≤ L / 2) := by
      ext i
      simp [full]
    rwa [same]
  have capacity : 2 * M ≤ threshold * p := half_average_width_capacity hp
  have pieceUpper : (∑ i : J, (pieces i).length) ≤ M := mass.trans_le upper
  obtain ⟨kept, fits, lossBound⟩ :=
    trim_full_weight_blocks_quadratic_of_lower_bound (fun i : J => (pieces i).length)
      full (show 0 < threshold by omega)
      (fun i on => Nat.succ_le_of_lt (mem_filter.mp on).2)
      rest (pieceUpper.trans (show M ≤ threshold * p by omega))
  let q := kept.card
  let order : Fin q ≃o kept := Fintype.orderIsoFinOfCardEq _ (Fintype.card_coe _)
  let selected (i : Fin q) := pieces (order i).val
  have loss : 8 * M * (∑ i ∈ univ \ kept, (pieces i).length) ≤ (∑ i : J, (pieces i).length) ^ 2 := by
    calc
      _ = 4 * (2 * M) * (∑ i ∈ univ \ kept, (pieces i).length) := by ring
      _ ≤ 4 * (threshold * p) * (∑ i ∈ univ \ kept, (pieces i).length) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ capacity)
      _ ≤ _ := lossBound
  have massSelected :
      (∑ i, (selected i).length) + (∑ i ∈ univ \ kept, (pieces i).length) =
        ∑ i : J, (pieces i).length := by
    change (∑ i, (pieces (order.toEquiv i).val).length) + (∑ i ∈ univ \ kept, (pieces i).length) = _
    rw [Equiv.sum_comp order.toEquiv (fun i : kept => (pieces i.val).length)]
    rw [← Finset.sum_subtype kept (fun _ => Iff.rfl) (fun i => (pieces i).length)]
    exact (add_comm _ _).trans (sum_sdiff (subset_univ kept))
  have selectedFree : HalfBridgeFree (Before selected) 5 := by
    intro k limit b earlier
    exact pieceFree limit (b.mapPaths (fun i => (order i).val)
      (Subtype.val_injective.comp order.injective) (fun _ _ _ h => h)) (order.strictMono earlier)
  have selectedUnique : UniqueOppositePartnersAtVertices selected := by
    intro x i j k first second
    exact order.injective (Subtype.ext (pieceUnique first second))
  have selectedDegree (v : Fin n) : (occurrences (fun i => (selected i).toFinset) v).card ≤
      (occurrences (fun i => (rows i).toFinset) v).card := by
    rw [← degrees v]
    apply card_le_card_of_injOn (fun i => (order i).val) _ (Subtype.val_injective.comp order.injective).injOn
    intro i on
    exact (mem_occurrences (marks := fun j => (pieces j).toFinset)).mpr
      ((mem_occurrences (marks := fun j => (selected j).toFinset)).mp on)
  rw [mass] at massSelected loss
  exact ⟨q, fits, selected, _, fun i => pieceSimple (order i).val, selectedFree, selectedUnique,
    fun i => width (order i).val, massSelected, loss, selectedDegree⟩

/-- Aligned path splitting and quadratic trimming fit the original row
budget while preserving the half-five and opposite-partner conditions. -/
theorem exists_aligned_path_pieces_with_fitted_budget {n p M : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hp : 0 < p) (long : p ≤ M) (upper : (∑ i, (rows i).length) ≤ M) :
    ∃ q ≤ p, ∃ fitted : Fin q → List (Fin n), ∃ loss : ℕ,
      (∀ i, (fitted i).Nodup) ∧ HalfBridgeFree (Before fitted) 5 ∧
      UniqueOppositePartnersAtVertices fitted ∧ (∀ i, (fitted i).length ≤ 4 * M / p) ∧
      (∑ i, (fitted i).length) + loss = ∑ i, (rows i).length ∧
      8 * M * loss ≤ (∑ i, (rows i).length) ^ 2 := by
  obtain ⟨q, fits, fitted, loss, fittedSimple, fittedFree, fittedUnique, width, mass, trim, _⟩ :=
    exists_aligned_path_pieces_with_fitted_budget_and_degrees rows simple free unique hp long upper
  exact ⟨q, fits, fitted, loss, fittedSimple, fittedFree, fittedUnique, width, mass, trim⟩

/-- First fit the path budget, then pack and trim vertices using only the
mass of the already fitted paths. -/
theorem regularization_list_frozen_half_five_of_sequential_packed_fitting {n p M : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8 * n ≤ M) (long : p ≤ M)
    (lower : 34 * M ≤ 61 * (∑ i, (rows i).length)) (upper : (∑ i, (rows i).length) ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨q, fits, fitted, loss, fittedSimple, fittedFree, fittedUnique, width, mass, trim⟩ :=
    exists_aligned_path_pieces_with_fitted_budget rows simple free unique hp long upper
  exact regularization_list_frozen_half_five_of_packed_vertices_and_fitted_rows fitted
    fittedSimple fittedFree fittedUnique hn hp dense long width (by simpa using fits)
    (path_only_fit_margin (show 0 < M by omega) lower upper mass trim) (by omega)

/-- An initial partner repair retaining 34/61 of the incidences suffices
for sequential fitting at the original budgets and averages. -/
theorem regularization_list_frozen_half_five_of_sequential_partner_mass {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (repair : ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ 34 * (∑ i, (rows i).length) ≤ 61 * (∑ i, (kept i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v, vFit, q, qFit, clean, nd, allowed, lower, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, nd, fun _ ok bridge _ => (allowed ok).false bridge, by omega, upper, caps⟩
  · obtain ⟨kept, sub, unique, mass⟩ := repair
    have nRoom : 8 * n ≤ M :=
      (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
    exact regularization_list_frozen_half_five_of_sequential_packed_fitting kept
      (fun i => (sub i).nodup (simple i)) (localOrderAdmissible_of_sublist (half := true) simple sub free)
      unique hn hp nRoom long mass (sum_le_sum fun i _ => (sub i).length_le)

/-- Pay the extra long-overlap charge only when an erased incidence
has a later long reverse partner. -/
theorem regularization_list_frozen_half_five_of_sequential_charged_overlap_erasure {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (width : ∀ a ∈ orderedOppositePairs rows,
      ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 3 ∨
        8 ≤ ((rows a.1).toFinset ∩ (rows a.2).toFinset).card)
    (credit : 366 * (mixedShortLongOppositeCells rows).card +
      61 * (mixedShortLongChargedCells rows).card ≤ 9 * (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_sequential_partner_mass rows simple free hn hp dense long
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept, sub, unique, mass⟩ :=
    exists_partner_repair_after_charged_mixed_overlap_erasure rows simple freeThree width
  exact ⟨kept, sub, unique, by omega⟩

/-- Uniform erasure budget when the later-partner charge is unavailable. -/
theorem regularization_list_frozen_half_five_of_sequential_mixed_overlap_erasure {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (width : ∀ a ∈ orderedOppositePairs rows,
      ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 3 ∨
        8 ≤ ((rows a.1).toFinset ∩ (rows a.2).toFinset).card)
    (credit : 427 * (mixedShortLongOppositeCells rows).card ≤ 9 * (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  have charged := Finset.card_le_card (mixedShortLongChargedCells_subset rows)
  exact regularization_list_frozen_half_five_of_sequential_charged_overlap_erasure rows simple
    free hn hp dense long width (by omega)

/-- The charged erasure budget for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_sequential_charged_overlap_erasure {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (width : ∀ a ∈ orderedOppositePairs rows,
      ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 3 ∨
        8 ≤ ((rows a.1).toFinset ∩ (rows a.2).toFinset).card)
    (credit : 366 * (mixedShortLongOppositeCells rows).card +
      61 * (mixedShortLongChargedCells rows).card ≤ 9 * (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_sequential_charged_overlap_erasure
        rows (fun i => (valid i).2) free hn hp dense long width credit)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

/-- The sequential mixed-overlap criterion for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_sequential_mixed_overlap_erasure {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (width : ∀ a ∈ orderedOppositePairs rows,
      ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 3 ∨
        8 ≤ ((rows a.1).toFinset ∩ (rows a.2).toFinset).card)
    (credit : 427 * (mixedShortLongOppositeCells rows).card ≤ 9 * (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  have charged := Finset.card_le_card (mixedShortLongChargedCells_subset rows)
  exact regularization_literal_frozen_half_five_of_sequential_charged_overlap_erasure rows distinct
    valid free hn hp dense width (by omega)

end OnlineReachabilityPreservers
