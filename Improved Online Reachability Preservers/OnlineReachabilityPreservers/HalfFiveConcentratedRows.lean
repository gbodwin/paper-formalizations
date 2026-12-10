import OnlineReachabilityPreservers.HalfFiveSequentialFitting

/-! When retained support uses sufficiently few original rows, all aligned pieces fit. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- Aligned pieces preserve degree and mass. Completed pieces pay for their
own slots, and each original row contributes at most one short remainder. -/
theorem exists_aligned_path_pieces_with_row_count_bound {n p r M : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hp : 0 < p) (long : p ≤ M) :
    ∃ sizes : Fin r → ℕ, ∃ pieces : (Σₗ i : Fin r, Fin (sizes i)) → List (Fin n),
      (∀ i, (pieces i).Nodup) ∧ HalfBridgeFree (Before pieces) 5 ∧
      UniqueOppositePartnersAtVertices pieces ∧ (∀ i, (pieces i).length ≤ 4 * M / p) ∧
      (∑ i, (pieces i).length) = (∑ i, (rows i).length) ∧
      (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
        (occurrences (fun i => (rows i).toFinset) v).card) ∧
      (2 * M) * Fintype.card (Σₗ i : Fin r, Fin (sizes i)) ≤ (2 * M) * r + p * (∑ i, (rows i).length) := by
  classical
  let L := 4 * M / p
  let threshold := L / 2 + 1
  have Lpos : 0 < L := (four_average_width hp long).1
  obtain ⟨sizes, pieces, pieceSimple, pieceFree, pieceUnique, width, mass, degrees, remainder⟩ :=
    split_of_local_opposite_partners_with_profile_and_degrees rows simple free unique Lpos
  let J := Σₗ i : Fin r, Fin (sizes i)
  let full : Finset J := univ.filter fun i => L / 2 < (pieces i).length
  have rest : (univ \ full).card ≤ r := by
    have same : univ \ full = univ.filter (fun i => (pieces i).length ≤ L / 2) := by
      ext i
      simp [full]
    rwa [same]
  have filled : threshold * full.card ≤ ∑ i : J, (pieces i).length := calc
    _ = ∑ _ ∈ full, threshold := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ full, (pieces i).length :=
      sum_le_sum fun i on => Nat.succ_le_of_lt (mem_filter.mp on).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ full)
  have capacity : 2 * M ≤ threshold * p := half_average_width_capacity hp
  have payment : 2 * M * full.card ≤ p * (∑ i, (rows i).length) := calc
    _ ≤ (threshold * p) * full.card := Nat.mul_le_mul_right _ capacity
    _ = p * (threshold * full.card) := by ring
    _ ≤ _ := by rw [← mass]; exact Nat.mul_le_mul_left p filled
  have count : (2 * M) * Fintype.card J ≤ (2 * M) * r + p * (∑ i, (rows i).length) := by
    rw [← card_univ, ← card_sdiff_add_card_eq_card (subset_univ full), Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ rest) payment
  exact ⟨sizes, pieces, pieceSimple, pieceFree, pieceUnique, width, mass, degrees, count⟩

/-- If the number and mass of the repaired rows leave enough room in the
original path budget, keep every aligned piece and use only the degree trim. -/
theorem regularization_list_frozen_half_five_of_packed_fitting_with_row_slack {n p r M : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8 * n ≤ M) (long : p ≤ M)
    (lower : 14 * M ≤ 27 * (∑ i, (rows i).length)) (upper : (∑ i, (rows i).length) ≤ M)
    (room : p * (∑ i, (rows i).length) + (2 * M) * r ≤ (2 * M) * p) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨sizes, pieces, pieceSimple, pieceFree, pieceUnique, width, mass, _, count⟩ :=
    exists_aligned_path_pieces_with_row_count_bound rows simple free unique hp long
  let J := Σₗ i : Fin r, Fin (sizes i)
  have piecesFit : Fintype.card J ≤ p :=
    Nat.le_of_mul_le_mul_left (count.trans (by simpa only [Nat.add_comm] using room)) (by omega)
  exact regularization_list_frozen_half_five_of_packed_vertices_and_fitted_rows pieces
    pieceSimple pieceFree pieceUnique hn hp dense long width piecesFit (by rwa [mass]) (by rwa [mass])

/-- Shrink a partner-unique system to an exact mass by erasing occupied cells. -/
theorem exists_partner_unique_sublist_of_exact_mass {n p S : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (unique : UniqueOppositePartnersAtVertices rows) (room : S ≤ ∑ i, (rows i).length) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ ∑ i, (kept i).length = S := by
  let occupied := pieceIncidences rows univ
  have mass : occupied.card = ∑ i, (rows i).length := pieceIncidences_card simple univ
  obtain ⟨cells, within, count⟩ := exists_subset_card_eq (show S ≤ occupied.card by omega)
  let kept := erasePieceIncidences rows (occupied \ cells)
  have sub := erasePieceIncidences_sublist rows (occupied \ cells)
  have exactCells : pieceIncidences kept univ = cells := by
    ext z
    rcases z with ⟨i, x⟩
    simp only [mem_pieceIncidences, mem_univ, true_and, kept, mem_erasePieceIncidences, mem_sdiff]
    constructor
    · rintro ⟨orig, valid⟩
      by_contra off
      exact valid ⟨mem_pieceIncidences.mpr ⟨mem_univ _, orig⟩, off⟩
    · intro on
      exact ⟨(mem_pieceIncidences.mp (within on)).2, fun no => no.2 on⟩
  have lift {i x y} (step : Before kept i x y) : Before rows i x y :=
    listBefore_of_sublist (simple i) (sub i) step
  refine ⟨kept, sub, ?_, ?_⟩
  · have liftOpposite {i j x} (h : OppositeAtVertex kept x i j) : OppositeAtVertex rows x i j := by
      obtain ⟨y, pair⟩ := h
      exact ⟨y, pair.imp (fun h => ⟨lift h.1, lift h.2⟩) (fun h => ⟨lift h.1, lift h.2⟩)⟩
    intro x i j k first second
    exact unique (liftOpposite first) (liftOpposite second)
  · rw [← pieceIncidences_card (fun i => (sub i).nodup (simple i)) univ, exactCells, count]

/-- If at least 161/162 of the original mass lies in at most two thirds
of the original rows, fit both budgets without a bound on overlap sizes. -/
theorem regularization_list_frozen_half_five_of_concentrated_rows {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (heavy : Finset (Fin p)) (few : 3 * heavy.card ≤ 2 * p)
    (concentrated : 161 * (∑ i, (rows i).length) ≤ 162 * (∑ i ∈ heavy, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v, vFit, q, qFit, clean, simple, allowed, retained, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, simple, fun _ ok bridge _ => (allowed ok).false bridge,
      by omega, upper, caps⟩
  · let r := heavy.card
    let order : Fin r ≃o heavy := Fintype.orderIsoFinOfCardEq _ (Fintype.card_coe _)
    let selected (i : Fin r) := rows (order i).val
    have selectedMass : ∑ i, (selected i).length = ∑ i ∈ heavy, (rows i).length := by
      change (∑ i, (rows (order.toEquiv i).val).length) = _
      rw [Equiv.sum_comp order.toEquiv (fun i : heavy => (rows i.val).length)]
      exact sum_attach heavy (fun i => (rows i).length)
    have selectedFree : HalfBridgeFree (Before selected) 5 := by
      intro k limit b earlier
      exact free limit (b.mapPaths (fun i => (order i).val)
        (Subtype.val_injective.comp order.injective) (fun _ _ _ h => h)) (order.strictMono earlier)
    have selectedSimple (i : Fin r) : (selected i).Nodup := simple (order i).val
    have freeThree : HalfBridgeFree (Before selected) 3 := fun _ h => selectedFree (h.trans (by decide))
    obtain ⟨kept, sub, unique, mass⟩ := exists_twelve_twenty_thirds_partner_repair selected selectedSimple freeThree
    have keptSimple (i : Fin r) : (kept i).Nodup := (sub i).nodup (selectedSimple i)
    have keptFree := localOrderAdmissible_of_sublist (half := true) selectedSimple sub selectedFree
    have lower : 14 * M ≤ 27 * (∑ i, (kept i).length) := by
      rw [selectedMass] at mass
      omega
    let target := (14 * M + 26) / 27
    obtain ⟨fitted, fittingSub, fittingUnique, exactMass⟩ :=
      exists_partner_unique_sublist_of_exact_mass kept keptSimple unique (S := target) (by dsimp [target]; omega)
    have nRoom : 8 * n ≤ M := (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
    have targetLower : 14 * M ≤ 27 * target := by dsimp [target]; omega
    have targetUpper : 3 * target ≤ 2 * M := by dsimp [target]; omega
    have room : p * target + (2 * M) * r ≤ (2 * M) * p := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
      calc
        _ = p * (3 * target) + (2 * M) * (3 * r) := by ring
        _ ≤ p * (2 * M) + (2 * M) * (2 * p) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ targetUpper) (Nat.mul_le_mul_left _ few)
        _ = _ := by ring
    exact regularization_list_frozen_half_five_of_packed_fitting_with_row_slack fitted
      (fun i => (fittingSub i).nodup (keptSimple i))
      (localOrderAdmissible_of_sublist (half := true) keptSimple fittingSub keptFree)
      fittingUnique hn hp nRoom long (by rwa [exactMass]) (by rw [exactMass]; omega) (by rwa [exactMass])

/-- The concentrated-row criterion for distinct nonempty original rows. -/
theorem regularization_literal_frozen_half_five_of_concentrated_rows {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (heavy : Finset (Fin p)) (few : 3 * heavy.card ≤ 2 * p)
    (concentrated : 161 * (∑ i, (rows i).length) ≤ 162 * (∑ i ∈ heavy, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_concentrated_rows rows
        (fun i => (valid i).2) free hn hp dense long heavy few concentrated)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
