import OnlineReachabilityPreservers.HalfFiveMixedResidualSelection
import OnlineReachabilityPreservers.HalfFiveBranchingCleaning

/-! A small preliminary erasure may expose components covered by the local phase repair. -/

namespace OnlineReachabilityPreservers

open Finset

local notation "Before" => SourceAudit.BeforeIn

/-- At most one 120th of the original mass may be removed before applying
the local residual masks. All four caps still use the original averages. -/
theorem regularization_list_frozen_half_five_of_local_residual_masks_after_sublist {n p : ℕ}
    (rows restricted : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (sub : ∀ i, (restricted i).Sublist (rows i))
    (retained : 119 * (∑ i, (rows i).length) ≤ 120 * (∑ i, (restricted i).length))
    (marked : Fin p → Fin n → Option (Fin p))
    (compatible : MarkedOppositeCohorts restricted marked)
    (shape : ResidualIncidenceComponentsLocalMasksOrDegreeTwo restricted marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v, vFit, q, qFit, clean, valid, allowed, keep, bound, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, valid, fun _ ok b _ => (allowed ok).false b, by omega, bound, caps⟩
  have restrictedSimple (i : Fin p) : (restricted i).Nodup := (sub i).nodup (simple i)
  have restrictedFree : HalfBridgeFree (Before restricted) 5 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  have four : HalfBridgeFree (Before restricted) 4 := fun _ h => restrictedFree (h.trans (by decide))
  obtain ⟨kept, stage, _, unique, mass⟩ :=
    exists_local_opposite_partner_sublists_of_local_residual_masks
      restricted restrictedSimple four marked compatible shape
  have keptSimple (i : Fin p) : (kept i).Nodup := (stage i).nodup (restrictedSimple i)
  have keptFree : HalfBridgeFree (Before kept) 5 :=
    localOrderAdmissible_of_sublist (half := true) restrictedSimple stage restrictedFree
  have strictMass : 8 * max n p ≤ M := by omega
  have nFit := (Nat.mul_le_mul_left 8 (le_max_left n p)).trans strictMass
  have pFit := (Nat.mul_le_mul_left 8 (le_max_right n p)).trans strictMass
  have upper : (∑ i, (kept i).length) ≤ M :=
    sum_le_sum (fun i _ => ((stage i).trans (sub i)).length_le)
  have lower : 119 * M ≤ 200 * ∑ i, (kept i).length := by
    change 119 * M ≤ 120 * ∑ i, (restricted i).length at retained
    omega
  exact regularization_list_frozen_half_five_of_dense_local_partner_mass_after_small_loss
    kept keptSimple keptFree unique hn hp nFit pFit lower upper

/-- The preliminary-erasure condition for distinct nonempty input rows. -/
theorem regularization_literal_frozen_half_five_of_local_residual_masks_after_sublist {n p : ℕ}
    (rows restricted : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (sub : ∀ i, (restricted i).Sublist (rows i))
    (retained : 119 * (∑ i, (rows i).length) ≤ 120 * (∑ i, (restricted i).length))
    (marked : Fin p → Fin n → Option (Fin p))
    (compatible : MarkedOppositeCohorts restricted marked)
    (shape : ResidualIncidenceComponentsLocalMasksOrDegreeTwo restricted marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, lower, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_local_residual_masks_after_sublist
        rows restricted (fun i => (valid i).2) free sub retained marked compatible shape hn hp dense long)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, lower, upper, caps⟩

/-- Count only deleted incidences that occur in the original rows. -/
theorem regularization_list_frozen_half_five_of_local_residual_masks_after_erasure {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (deleted : Finset (Fin p × Fin n))
    (cost : 120 * (pieceIncidences rows univ ∩ deleted).card ≤ ∑ i, (rows i).length)
    (marked : Fin p → Fin n → Option (Fin p))
    (compatible : MarkedOppositeCohorts (erasePieceIncidences rows deleted) marked)
    (shape : ResidualIncidenceComponentsLocalMasksOrDegreeTwo (erasePieceIncidences rows deleted) marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have accounting : (∑ i, (erasePieceIncidences rows deleted i).length) +
      (pieceIncidences rows univ ∩ deleted).card = ∑ i, (rows i).length :=
    erasePieceIncidences_mass_add_loss simple univ deleted
  exact regularization_list_frozen_half_five_of_local_residual_masks_after_sublist rows
    (erasePieceIncidences rows deleted) simple free (erasePieceIncidences_sublist rows deleted)
    (by omega) marked compatible shape hn hp dense long

end OnlineReachabilityPreservers
