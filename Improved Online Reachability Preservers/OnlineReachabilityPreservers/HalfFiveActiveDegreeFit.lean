import OnlineReachabilityPreservers.HalfFiveCappedDegrees
import OnlineReachabilityPreservers.HalfFiveConcentratedRows
import OnlineReachabilityPreservers.HalfFiveSequentialFitting
import OnlineReachabilityPreservers.HalfFiveSevenLabelBlockRepair

/-! The occupied support can pay for packed vertex copies directly. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- The vertex labels actually used by the rows. -/
def occupiedRowLabels {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (rows : I → List V) : Finset V :=
  univ.filter fun v => (occurrences (fun i => (rows i).toFinset) v).Nonempty

theorem mem_occupiedRowLabels {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    {rows : I → List V} {v : V} :
    v ∈ occupiedRowLabels rows ↔ (occurrences (fun i => (rows i).toFinset) v).Nonempty := by
  simp [occupiedRowLabels]

variable {I V : Type*} [Fintype I] [LinearOrder I] [Fintype V] [LinearOrder V]

/-- Each occupied label pays for its first copy. Every additional
occupied copy has degree at least one below the width. -/
theorem oppositeCohortCopiedRows_occupied_labels_bound (rows : I → List V) {width : ℕ}
    (simple : ∀ i, (rows i).Nodup) (wide : 2 ≤ width) (unique : UniqueOppositePartnersAtVertices rows) :
    (width - 1) * (occupiedRowLabels (oppositeCohortCopiedRows rows width)).card ≤
      (width - 1) * (occupiedRowLabels rows).card + ∑ i, (rows i).length := by
  classical
  let copies := oppositeCohortCopiedRows rows width
  let copied := occupiedRowLabels copies
  let full := copied.filter fun v => v.snd.val ≠ 0
  have fullSubset : full ⊆ copied := filter_subset _ _
  have part : (copied \ full).card + full.card = copied.card := card_sdiff_add_card_eq_card fullSubset
  have first : (copied \ full).card ≤ (occupiedRowLabels rows).card := by
    apply card_le_card_of_injOn Sigma.fst
    · intro v on
      have active : v ∈ occupiedRowLabels copies := (mem_sdiff.mp on).1
      obtain ⟨i, present⟩ := mem_occupiedRowLabels.mp active
      have onCopy : v ∈ copies i := List.mem_toFinset.mp
        ((mem_occurrences (marks := fun j => (copies j).toFinset)).mp present)
      have onMapped : v.fst ∈ (copies i).map (fun u => u.fst) := List.mem_map.mpr ⟨v, onCopy, rfl⟩
      have onOriginal : v.fst ∈ rows i := oppositeCohortCopiedRows_project rows width i ▸ onMapped
      exact mem_occupiedRowLabels.mpr ⟨i, mem_occurrences.mpr (List.mem_toFinset.mpr onOriginal)⟩
    · rintro ⟨v,i⟩ one ⟨w,j⟩ two same
      change v = w at same
      subst w
      have iZero : i.val = 0 := by
        by_contra nonzero
        exact (mem_sdiff.mp one).2 (mem_filter.mpr ⟨(mem_sdiff.mp one).1, nonzero⟩)
      have jZero : j.val = 0 := by
        by_contra nonzero
        exact (mem_sdiff.mp two).2 (mem_filter.mpr ⟨(mem_sdiff.mp two).1, nonzero⟩)
      exact congrArg (Sigma.mk v) (Fin.ext (iZero.trans jZero.symm))
  have fullMass : (width - 1) * full.card ≤ ∑ v, (occurrences (fun i => (copies i).toFinset) v).card := by
    calc
      _ = ∑ _ ∈ full, (width - 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ full, (occurrences (fun i => (copies i).toFinset) v).card := by
        apply sum_le_sum
        intro v on
        have profile := packedComponentBin_profile (oppositeCohortGraph rows v.fst) wide
          (oppositeCohortGraph_components_card_le_two unique v.fst) v.snd
        change width - 1 ≤ (occurrences (fun i => (oppositeCohortCopiedRows rows width i).toFinset) v).card
        rw [oppositeCohortCopiedRows_degree_eq_bin_length]
        exact (show width - 1 ≤ width - 2 + 1 by omega).trans (profile.2 (mem_filter.mp on).2)
      _ ≤ _ := sum_le_sum_of_subset (subset_univ full)
  have mass : (∑ v, (occurrences (fun i => (copies i).toFinset) v).card) = ∑ i, (rows i).length := by
    rw [sum_occurrences]
    apply sum_congr rfl
    intro i _
    have nd : (copies i).Nodup :=
      List.Nodup.of_map Sigma.fst ((oppositeCohortCopiedRows_project rows width i).symm ▸ simple i)
    exact (List.toFinset_card_of_nodup nd).trans
      (by simpa only [List.length_map] using congrArg List.length (oppositeCohortCopiedRows_project rows width i))
  have firstMass := Nat.mul_le_mul_left (width - 1) first
  rw [mass] at fullMass
  change (width - 1) * copied.card ≤ _
  rw [← part, Nat.mul_add]
  exact Nat.add_le_add firstMass fullMass

/-- Fit the degree cap without losing incidences when the occupied original
support and the mass pay for all copied labels. The path budget is already fitted. -/
theorem regularization_list_frozen_half_five_of_fitting_occupied_vertex_copies {n p M : ℕ}
    (rows : I → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8 * n ≤ M) (long : p ≤ M) (rowBudget : Fintype.card I ≤ p)
    (width : ∀ i, (rows i).length ≤ 4 * M / p)
    (lower : 2002 * M ≤ 4000 * (∑ i, (rows i).length)) (upper : (∑ i, (rows i).length) ≤ M)
    (room : let D := 4 * M / n
      (D - 1) * (occupiedRowLabels rows).card + (∑ i, (rows i).length) ≤ (D - 1) * n) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let D := 4 * M / n
  have Dwide : 2 ≤ D := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  let copies := oppositeCohortCopiedRows rows D
  let A := occupiedRowLabels copies
  let crop := restrictListPaths copies A (univ : Finset I)
  have copySimple (i : I) : (copies i).Nodup :=
    List.Nodup.of_map Sigma.fst ((oppositeCohortCopiedRows_project rows D i).symm ▸ simple i)
  have copyFree := oppositeCohortCopiedRows_halfFive D simple free
  have copyBounds := oppositeCohortCopiedRows_profile D Dwide unique
  have copyCard : A.card ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D - 1 by omega)
    exact (oppositeCohortCopiedRows_occupied_labels_bound rows simple Dwide unique).trans room
  have copyLen (i : (univ : Finset I)) : (crop i).length = (rows i.val).length := by
    have inside : (copies i.val).toFinset ⊆ A := fun _ on =>
      mem_occupiedRowLabels.mpr ⟨i.val, mem_occurrences.mpr on⟩
    calc
      _ = ((copies i.val).toFinset ∩ A).card := restrictListPath_length (copySimple i.val) A
      _ = (copies i.val).length := by rw [inter_eq_left.mpr inside, List.toFinset_card_of_nodup (copySimple i.val)]
      _ = _ := by
        simpa only [List.length_map] using congrArg List.length (oppositeCohortCopiedRows_project rows D i.val)
  have copyMass : (∑ i, (crop i).length) = ∑ i, (rows i).length := calc
    _ = ∑ i : (univ : Finset I), (rows i.val).length := sum_congr rfl fun i _ => copyLen i
    _ = ∑ i ∈ (univ : Finset I), (rows i).length :=
      (sum_subtype (univ : Finset I) (fun _ => Iff.rfl) (fun i => (rows i).length)).symm
    _ = _ := rfl
  have projected : (fun i => (crop i).toFinset) = rectanglePaths (fun i => (copies i).toFinset) A univ :=
    funext (restrictListPaths_toFinset copies A univ)
  have cropDegree (v : A) : (occurrences (fun i => (crop i).toFinset) v).card ≤ D := by
    rw [projected]
    exact (rectanglePaths_degree_le (fun i => (copies i).toFinset) A univ v).trans (copyBounds.1 v.val)
  exact regularization_list_frozen_after_caps_with_ratios_of_mass (half := true) (k := 5)
    (retention := 2000) (vNum := 1) (vDen := 1) (pNum := 1) (pDen := 1)
    crop (fun i => restrictListPath_nodup (copySimple i.val) A) (restrictListPaths_halfFree copySimple copyFree A univ)
    hn hp (by omega) long (by decide) (by decide) (by decide) (by decide)
    (by simpa only [one_mul, Fintype.card_coe] using copyCard)
    (by simpa only [one_mul, Fintype.card_coe, card_univ] using rowBudget)
    (fun i => (copyLen i).trans_le (width i.val)) cropDegree (by rwa [copyMass])
    (by simpa only [copyMass, one_mul] using lower)

/-- With room for the repaired support and all additional degree copies,
fit both budgets from a seven-thirteenths partner repair. -/
theorem regularization_list_frozen_half_five_of_occupied_vertex_room {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (repair : let M := ∑ i, (rows i).length
      let D := 4 * M / n
      ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
        UniqueOppositePartnersAtVertices kept ∧ 7 * M ≤ 13 * (∑ i, (kept i).length) ∧
        (D - 1) * (occupiedRowLabels kept).card + (∑ i, (kept i).length) ≤ (D - 1) * n) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v, vFit, q, qFit, clean, simple, allowed, retained, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, simple, fun _ ok bridge _ => (allowed ok).false bridge,
      by omega, upper, caps⟩
  · have nRoom : 8 * n ≤ M := (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
    obtain ⟨kept, sub, unique, mass, room⟩ := repair
    have upper : (∑ i, (kept i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
    obtain ⟨q, fits, fitted, loss, fittedSimple, fittedFree, fittedUnique, width, split, paid, degree⟩ :=
      exists_aligned_path_pieces_with_fitted_budget_and_degrees kept
        (fun i => (sub i).nodup (simple i)) (localOrderAdmissible_of_sublist (half := true) simple sub free)
        unique hp long upper
    have support : occupiedRowLabels fitted ⊆ occupiedRowLabels kept := by
      intro v on
      exact mem_occupiedRowLabels.mpr (Finset.card_pos.mp
        ((Finset.card_pos.mpr (mem_occupiedRowLabels.mp on)).trans_le (degree v)))
    have enough := half_full_path_only_margin (hn.trans_le dense) mass upper split paid
    refine regularization_list_frozen_half_five_of_fitting_occupied_vertex_copies fitted
      fittedSimple fittedFree fittedUnique hn hp nRoom long (by simpa using fits) width enough (by omega) ?_
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card support)) (by omega)).trans room

/-- Sufficient room for occupied vertex copies when the original rows
use at most five sixths of the available labels. -/
theorem regularization_list_frozen_half_five_of_sparse_occupied_vertex_support {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : 8 * n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (support : 6 * (occupiedRowLabels rows).card ≤ 5 * n)
    (repair : ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ 7 * (∑ i, (rows i).length) ≤ 13 * (∑ i, (kept i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let D := 4 * M / n
  obtain ⟨kept, sub, unique, mass⟩ := repair
  let target := (7 * M + 12) / 13
  obtain ⟨fitted, fittedSub, fittedUnique, fittedMass⟩ :=
    exists_partner_unique_sublist_of_exact_mass kept (fun i => (sub i).nodup (simple i)) unique
      (S := target) (by dsimp [target]; omega)
  have fittedToOrig (i : Fin p) : (fitted i).Sublist (rows i) := (fittedSub i).trans (sub i)
  have fittedSupport : occupiedRowLabels fitted ⊆ occupiedRowLabels rows := by
    intro v on
    obtain ⟨i, member⟩ := mem_occupiedRowLabels.mp on
    have present := (mem_occurrences (marks := fun j => (fitted j).toFinset)).mp member
    exact mem_occupiedRowLabels.mpr ⟨i,
      mem_occurrences.mpr (List.mem_toFinset.mpr ((fittedToOrig i).subset (List.mem_toFinset.mp present)))⟩
  have fittedCount : 6 * (occupiedRowLabels fitted).card ≤ 5 * n :=
    (Nat.mul_le_mul_left _ (card_le_card fittedSupport)).trans support
  have budget := packed_degree_trim_capacity hn dense
  have capacity : 15 * M ≤ 4 * ((D - 1) * n) := by
    change 16 * M ≤ 4 * ((D - 1) * n) + 8 * n at budget
    omega
  have bounded : 8 * target ≤ 5 * M := by
    have regular : 8 ≤ M := by omega
    by_cases big : 11 ≤ M
    · dsimp only [target]
      omega
    · have small : M = 8 ∨ M = 9 ∨ M = 10 := by omega
      rcases small with eq | eq | eq <;> dsimp only [target] <;> rw [eq] <;> decide
  have targetFits : 6 * target ≤ (D - 1) * n := by omega
  have room : (D - 1) * (occupiedRowLabels fitted).card + (∑ i, (fitted i).length) ≤ (D - 1) * n := by
    rw [fittedMass]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6)
    calc
      _ = (D - 1) * (6 * (occupiedRowLabels fitted).card) + 6 * target := by ring
      _ ≤ (D - 1) * (5 * n) + (D - 1) * n := Nat.add_le_add
        (Nat.mul_le_mul_left _ fittedCount) targetFits
      _ = _ := by ring
  exact regularization_list_frozen_half_five_of_occupied_vertex_room rows simple free hn hp
    (by omega) long ⟨fitted, fittedToOrig, fittedUnique, by rw [fittedMass]; dsimp [target]; omega, room⟩

/-- A sparse occupied vertex support and closed overlap blocks allow both
budgets to be fitted, including when the original degrees exceed their cap. -/
theorem regularization_list_frozen_half_five_of_sparse_support_and_overlap_blocks
    {n p : ℕ} {C : Type*} [Fintype C]
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (support : 6 * (occupiedRowLabels rows).card ≤ 5 * n)
    (block : Fin p → Fin n → C) (closed : OppositeComparisonsStayInBlocks rows block)
    (width : ∀ c,
      let piece := oppositeBlockRows rows block c
      (∀ a ∈ orderedOppositePairs piece, ((piece a.1).toFinset ∩ (piece a.2).toFinset).card ≤ 6) ∨
      (∀ a ∈ orderedOppositePairs piece, 7 ≤ ((piece a.1).toFinset ∩ (piece a.2).toFinset).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  by_cases nRoom : 8 * n ≤ M
  · have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
    exact regularization_list_frozen_half_five_of_sparse_occupied_vertex_support rows simple free
      hn hp nRoom long support
      (exists_seven_thirteenths_partner_repair_of_short_or_long_blocks rows simple freeThree block closed width)
  · have low : M ≤ 8 * max n p := (le_of_lt (not_le.mp nRoom)).trans
      (Nat.mul_le_mul_left _ (le_max_left n p))
    obtain ⟨v, vFit, q, qFit, clean, simple, allowed, retained, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, simple, fun _ ok bridge _ => (allowed ok).false bridge,
      by omega, upper, caps⟩

/-- The occupied-support block criterion for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_sparse_support_and_overlap_blocks
    {n p : ℕ} {C : Type*} [Fintype C]
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (support : 6 * (occupiedRowLabels rows).card ≤ 5 * n)
    (block : Fin p → Fin n → C) (closed : OppositeComparisonsStayInBlocks rows block)
    (width : ∀ c,
      let piece := oppositeBlockRows rows block c
      (∀ a ∈ orderedOppositePairs piece, ((piece a.1).toFinset ∩ (piece a.2).toFinset).card ≤ 6) ∨
      (∀ a ∈ orderedOppositePairs piece, 7 ≤ ((piece a.1).toFinset ∩ (piece a.2).toFinset).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_sparse_support_and_overlap_blocks rows
        (fun i => (valid i).2) free hn hp dense long support block closed width)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
