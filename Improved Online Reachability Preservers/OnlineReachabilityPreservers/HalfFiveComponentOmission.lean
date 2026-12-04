import OnlineReachabilityPreservers.HalfFiveMixedResidualSelection
import OnlineReachabilityPreservers.HalfFiveBranchingCleaning

/-! Omit entire uncertified components while preserving the reciprocal phase model. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

local notation "Before" => SourceAudit.BeforeIn

/-- Keep every marked incidence and at least three fifths of the input
unmarked mass outside the omitted residual components. -/
theorem exists_local_opposite_partner_sublists_with_omitted_components {V : Type*}
    [Fintype V] [LinearOrder V] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 4)
    (marked : Fin p → V → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (omitted : Finset (residualIncidenceGraph rows marked).ConnectedComponent)
    (shape : ∀ c ∉ omitted, Nonempty (BudgetedFixedComponentMask c) ∨
      Nonempty (PassiveComponentMasks c) ∨ ∀ v ∈ c.supp, (residualIncidenceGraph rows marked).degree v ≤ 2) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marked i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      3 * (∑ i, (rows i).length) + 2 * protectedIncidenceCount rows marked ≤
        5 * (∑ i, (kept i).length) + 3 * (∑ c ∈ omitted, phaseComponentSize c) := by
  apply exists_local_opposite_partner_sublists_of_reciprocal_selection_with_loss rows
    simple free marked compatible (∑ c ∈ omitted, phaseComponentSize c)
  dsimp only
  let two : HalfBridgeFree (Before rows) 2 := fun _ h => free (h.trans (by decide))
  let mate := residualIncidenceMate two compatible
  apply exists_large_reciprocal_degree_one_selection_of_local_masks_with_omissions mate
    (residualIncidenceMate_involutive two compatible) (residualIncidenceMate_reverses two compatible)
    (residualIncidenceMate_separate two compatible) omitted shape
  intro c degree v walk cycle inside
  apply residualIncidenceGraph_no_four_cycle_of_local_degree free compatible walk cycle
  intro w on
  exact degree w ((ConnectedComponent.sound (walk.takeUntil w on).reachable.symm).trans inside)

/-- Original-average regularization can omit residual incidences up
to one 120th of the original mass plus two thirds of the marked mass. -/
theorem regularization_list_frozen_half_five_of_local_masks_with_omitted_components {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (marked : Fin p → Fin n → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (omitted : Finset (residualIncidenceGraph rows marked).ConnectedComponent)
    (shape : ∀ c ∉ omitted, Nonempty (BudgetedFixedComponentMask c) ∨
      Nonempty (PassiveComponentMasks c) ∨ ∀ v ∈ c.supp, (residualIncidenceGraph rows marked).degree v ≤ 2)
    (cost : 120 * (∑ c ∈ omitted, phaseComponentSize c) ≤
      (∑ i, (rows i).length) + 80 * protectedIncidenceCount rows marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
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
  have four : HalfBridgeFree (Before rows) 4 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept, sub, _, unique, mass⟩ :=
    exists_local_opposite_partner_sublists_with_omitted_components rows simple four marked compatible omitted shape
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have keptFree : HalfBridgeFree (Before kept) 5 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  have strictMass : 8 * max n p ≤ M := by omega
  have nFit := (Nat.mul_le_mul_left 8 (le_max_left n p)).trans strictMass
  have pFit := (Nat.mul_le_mul_left 8 (le_max_right n p)).trans strictMass
  have upper : (∑ i, (kept i).length) ≤ M := sum_le_sum (fun i _ => (sub i).length_le)
  have lower : 119 * M ≤ 200 * ∑ i, (kept i).length := by
    change 3 * M + 2 * protectedIncidenceCount rows marked ≤
      5 * (∑ i, (kept i).length) + 3 * (∑ c ∈ omitted, phaseComponentSize c) at mass
    change 120 * (∑ c ∈ omitted, phaseComponentSize c) ≤
      M + 80 * protectedIncidenceCount rows marked at cost
    omega
  exact regularization_list_frozen_half_five_of_dense_local_partner_mass_after_small_loss
    kept keptSimple keptFree unique hn hp nFit pFit lower upper

/-- The omitted-component criterion for distinct nonempty input rows. -/
theorem regularization_literal_frozen_half_five_of_local_masks_with_omitted_components {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (marked : Fin p → Fin n → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (omitted : Finset (residualIncidenceGraph rows marked).ConnectedComponent)
    (shape : ∀ c ∉ omitted, Nonempty (BudgetedFixedComponentMask c) ∨
      Nonempty (PassiveComponentMasks c) ∨ ∀ v ∈ c.supp, (residualIncidenceGraph rows marked).degree v ≤ 2)
    (cost : 120 * (∑ c ∈ omitted, phaseComponentSize c) ≤
      (∑ i, (rows i).length) + 80 * protectedIncidenceCount rows marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, lower, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_local_masks_with_omitted_components
        rows (fun i => (valid i).2) free marked compatible omitted shape cost hn hp dense long)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, lower, upper, caps⟩

end OnlineReachabilityPreservers
