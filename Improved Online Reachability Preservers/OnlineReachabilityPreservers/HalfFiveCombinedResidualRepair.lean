import OnlineReachabilityPreservers.HalfFiveComponentOmission

/-! Combine a preliminary row restriction with omitting remaining components. -/
set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn

/-- Preliminary incidence loss and omitted residual component mass use
one budget, which may be increased by the marked mass after restriction. -/
theorem regularization_list_frozen_half_five_of_restricted_masks_with_omissions {n p : ℕ}
    (rows restricted : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (sub : ∀ i, (restricted i).Sublist (rows i))
    (removed : ℕ) (massAccount : (∑ i, (rows i).length) ≤ (∑ i, (restricted i).length) + removed)
    (marked : Fin p → Fin n → Option (Fin p)) (compatible : MarkedOppositeCohorts restricted marked)
    (omitted : Finset (residualIncidenceGraph restricted marked).ConnectedComponent)
    (shape : ∀ c ∉ omitted, Nonempty (BudgetedFixedComponentMask c) ∨
      Nonempty (PassiveComponentMasks c) ∨ ∀ v ∈ c.supp, (residualIncidenceGraph restricted marked).degree v ≤ 2)
    (cost : 120 * (removed + ∑ c ∈ omitted, phaseComponentSize c) ≤
      (∑ i, (rows i).length) + 80 * protectedIncidenceCount restricted marked)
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
  have restrictedSimple (i) := (sub i).nodup (simple i)
  have restrictedFree : HalfBridgeFree (Before restricted) 5 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  have four : HalfBridgeFree (Before restricted) 4 := fun _ h => restrictedFree (h.trans (by decide))
  obtain ⟨kept, keptSub, _, unique, mass⟩ :=
    exists_local_opposite_partner_sublists_with_omitted_components
      restricted restrictedSimple four marked compatible omitted shape
  have keptSimple (i) := (keptSub i).nodup (restrictedSimple i)
  have keptFree : HalfBridgeFree (Before kept) 5 :=
    localOrderAdmissible_of_sublist (half := true) restrictedSimple keptSub restrictedFree
  have strictMass : 8 * max n p ≤ M := by omega
  have nFit := (Nat.mul_le_mul_left 8 (le_max_left n p)).trans strictMass
  have pFit := (Nat.mul_le_mul_left 8 (le_max_right n p)).trans strictMass
  have upper : (∑ i, (kept i).length) ≤ M := sum_le_sum (fun i _ => ((keptSub i).trans (sub i)).length_le)
  have lower : 119 * M ≤ 200 * ∑ i, (kept i).length := by
    change M ≤ (∑ i, (restricted i).length) + removed at massAccount
    change 120 * (removed + ∑ c ∈ omitted, phaseComponentSize c) ≤
      M + 80 * protectedIncidenceCount restricted marked at cost
    omega
  exact regularization_list_frozen_half_five_of_dense_local_partner_mass_after_small_loss
    kept keptSimple keptFree unique hn hp nFit pFit lower upper

/-- The combined loss bound for distinct nonempty original rows. -/
theorem regularization_literal_frozen_half_five_of_restricted_masks_with_omissions {n p : ℕ}
    (rows restricted : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (sub : ∀ i, (restricted i).Sublist (rows i))
    (removed : ℕ) (massAccount : (∑ i, (rows i).length) ≤ (∑ i, (restricted i).length) + removed)
    (marked : Fin p → Fin n → Option (Fin p)) (compatible : MarkedOppositeCohorts restricted marked)
    (omitted : Finset (residualIncidenceGraph restricted marked).ConnectedComponent)
    (shape : ∀ c ∉ omitted, Nonempty (BudgetedFixedComponentMask c) ∨
      Nonempty (PassiveComponentMasks c) ∨ ∀ v ∈ c.supp, (residualIncidenceGraph restricted marked).degree v ≤ 2)
    (cost : 120 * (removed + ∑ c ∈ omitted, phaseComponentSize c) ≤
      (∑ i, (rows i).length) + 80 * protectedIncidenceCount restricted marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, lower, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_restricted_masks_with_omissions
        rows restricted (fun i => (valid i).2) free sub removed massAccount marked compatible omitted
        shape cost hn hp dense long)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, lower, upper, caps⟩

/-- In the erasure form, charge only erased cells that were present
in the original rows. -/
theorem regularization_list_frozen_half_five_of_erased_masks_with_omissions {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (deleted : Finset (Fin p × Fin n))
    (marked : Fin p → Fin n → Option (Fin p))
    (compatible : MarkedOppositeCohorts (erasePieceIncidences rows deleted) marked)
    (omitted : Finset (residualIncidenceGraph (erasePieceIncidences rows deleted) marked).ConnectedComponent)
    (shape : ∀ c ∉ omitted, Nonempty (BudgetedFixedComponentMask c) ∨
      Nonempty (PassiveComponentMasks c) ∨
        ∀ v ∈ c.supp, (residualIncidenceGraph (erasePieceIncidences rows deleted) marked).degree v ≤ 2)
    (cost : 120 * ((pieceIncidences rows univ ∩ deleted).card + ∑ c ∈ omitted, phaseComponentSize c) ≤
      (∑ i, (rows i).length) + 80 * protectedIncidenceCount (erasePieceIncidences rows deleted) marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have account : (∑ i, (erasePieceIncidences rows deleted i).length) +
      (pieceIncidences rows univ ∩ deleted).card = ∑ i, (rows i).length :=
    erasePieceIncidences_mass_add_loss simple univ deleted
  exact regularization_list_frozen_half_five_of_restricted_masks_with_omissions
    rows (erasePieceIncidences rows deleted) simple free (erasePieceIncidences_sublist rows deleted)
    _ account.ge marked compatible omitted shape cost hn hp dense long

end OnlineReachabilityPreservers
