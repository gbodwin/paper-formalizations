import OnlineReachabilityPreservers.FullSevenJointPairPhases

/-! Choose additional original incidences to erase by grouping the
phase costs of ordered pairs at their shared closing-row contact. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]

omit [LinearOrder I] [Fintype I] [Fintype V] in
private theorem before_erase_of_mask_subset {paths : I → List V} (simple : ∀ i, (paths i).Nodup)
    {initial extra : Finset (I × V)} (subset : initial ⊆ extra) {i : I} {x y : V}
    (step : Before (erasePieceIncidences paths extra) i x y) :
    Before (erasePieceIncidences paths initial) i x y := by
  obtain ⟨original, left, right⟩ := (before_erase_iff_surviving_endpoints (simple i)).mp step
  exact (before_erase_iff_surviving_endpoints (simple i)).mpr
    ⟨original, fun on => left (subset on), fun on => right (subset on)⟩

theorem survivingPairShiftPatterns_subset_of_mask_subset {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (L : ℕ) {initial extra : Finset (I × V)}
    (subset : initial ⊆ extra) (pair : I × I) :
    survivingPairShiftPatterns paths L extra pair ⊆ survivingPairShiftPatterns paths L initial pair := by
  classical
  intro t on
  obtain ⟨present, same, side, firstFit, secondFit⟩ := mem_filter.mp on
  obtain ⟨_, different, other, legs, close, first, last⟩ := mem_filter.mp present
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, different, other, legs,
    before_erase_of_mask_subset simple subset close, before_erase_of_mask_subset simple subset first,
    before_erase_of_mask_subset simple subset last⟩, same, side, firstFit, secondFit⟩

private theorem survivingPairJointPhaseCost_anti {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (L : ℕ) {initial extra : Finset (I × V)}
    (subset : initial ⊆ extra) (pair : I × I) :
    survivingPairJointPhaseCost paths L extra pair ≤ survivingPairJointPhaseCost paths L initial pair := by
  classical
  have patterns := survivingPairShiftPatterns_subset_of_mask_subset simple L subset pair
  unfold survivingPairJointPhaseCost
  apply min_le_min
  · apply Nat.mul_le_mul_left
    apply card_le_card
    intro off on
    obtain ⟨t, pattern, phase⟩ := mem_biUnion.mp on
    exact mem_biUnion.mpr ⟨t, patterns pattern, phase⟩
  · exact sum_le_sum_of_subset_of_nonneg patterns (fun _ _ _ => Nat.zero_le _)

/-- Use the common label on the closing row, when the two rows intersect. -/
noncomputable def pairClosingContact (paths : I → List V) (pair : I × I) : Option (I × V) := by
  classical
  exact if h : ∃ v, v ∈ paths pair.1 ∧ v ∈ paths pair.2 then some (pair.1, Classical.choose h) else none

theorem survivingPairShiftPatterns_contact {paths : I → List V}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y) {L : ℕ} {initial : Finset (I × V)}
    {pair : I × I} {t : TriangleShiftPattern I V} (on : t ∈ survivingPairShiftPatterns paths L initial pair) :
    ∃ x, pairClosingContact paths pair = some (pair.1,x) ∧
      x ∈ erasePieceIncidences paths initial pair.1 ∧ x ∈ erasePieceIncidences paths initial pair.2 := by
  classical
  obtain ⟨existsT, row, other, _, _⟩ := mem_filter.mp on
  obtain ⟨_, firstDifferent, lastDifferent, _, close, first, last⟩ := mem_filter.mp existsT
  have common : ∃ x, pair.1 ≠ pair.2 ∧ x ∈ erasePieceIncidences paths initial pair.1 ∧
      x ∈ erasePieceIncidences paths initial pair.2 := by
    rw [← row]
    rcases other with h | h
    · rw [← h]
      exact ⟨t.y, firstDifferent, close.2.1, first.1⟩
    · rw [← h]
      exact ⟨t.x, lastDifferent, close.1, last.2.1⟩
  obtain ⟨x, different, onFirst, onSecond⟩ := common
  have firstRaw := (mem_erasePieceIncidences.mp onFirst).1
  have lastRaw := (mem_erasePieceIncidences.mp onSecond).1
  have shared : ∃ v, v ∈ paths pair.1 ∧ v ∈ paths pair.2 := ⟨x,firstRaw,lastRaw⟩
  have picked := Classical.choose_spec shared
  have identifies := unique different picked.1 picked.2 firstRaw lastRaw
  exact ⟨x, by rw [pairClosingContact, dite_eq_left shared, identifies], onFirst, onSecond⟩

private theorem survivingPairJointPhaseCost_eq_zero_of_no_patterns {paths : I → List V} {L : ℕ}
    {initial : Finset (I × V)} {pair : I × I}
    (none : ∀ t, t ∉ survivingPairShiftPatterns paths L initial pair) :
    survivingPairJointPhaseCost paths L initial pair = 0 := by
  have empty := eq_empty_iff_forall_notMem.mpr none
  simp [survivingPairJointPhaseCost, empty]

private theorem survivingPairJointPhaseCost_eq_zero_of_deleted_contact {paths : I → List V}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y) {L : ℕ} {initial : Finset (I × V)}
    {pair : I × I} {cell : I × V} (contact : pairClosingContact paths pair = some cell)
    (deleted : cell ∈ initial) : survivingPairJointPhaseCost paths L initial pair = 0 := by
  apply survivingPairJointPhaseCost_eq_zero_of_no_patterns
  intro t on
  obtain ⟨x, label, onFirst, _⟩ := survivingPairShiftPatterns_contact (@unique) on
  have same := Option.some.inj (label.symm.trans contact)
  exact (mem_erasePieceIncidences.mp onFirst).2 (same ▸ deleted)

private noncomputable def contactJointPhaseCost (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) (cell : I × V) : ℕ :=
  ∑ pair ∈ (univ : Finset (I × I)).filter (fun pair => pairClosingContact paths pair = some cell),
    survivingPairJointPhaseCost paths L initial pair

/-- Charge each closing-row contact by the cheaper of erasing it and
paying the residual phase costs of the ordered pairs that use it. -/
noncomputable def contactCappedJointPhaseCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) : ℕ :=
  ∑ cell : I × V, min (L^3) (contactJointPhaseCost paths L initial cell)

private theorem sum_contactJointPhaseCost {paths : I → List V}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y) (L : ℕ) (initial : Finset (I × V)) :
    (∑ cell, contactJointPhaseCost paths L initial cell) = survivingPairJointPhaseCharge paths L initial := by
  classical
  unfold contactJointPhaseCost
  simp only [sum_filter]
  rw [sum_comm]
  change (∑ pair : I × I, ∑ cell : I × V,
    if pairClosingContact paths pair = some cell then survivingPairJointPhaseCost paths L initial pair else 0) =
      ∑ pair, survivingPairJointPhaseCost paths L initial pair
  apply sum_congr rfl
  intro pair _
  cases h : pairClosingContact paths pair with
  | none =>
    have zero := survivingPairJointPhaseCost_eq_zero_of_no_patterns (paths := paths) (L := L) (initial := initial) (pair := pair)
      (fun t on => by
        obtain ⟨_, contact, _, _⟩ := survivingPairShiftPatterns_contact (@unique) on
        rw [h] at contact
        contradiction)
    simp [zero]
  | some cell => simp

theorem exists_added_contact_mask_of_capped_charge {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y) (L : ℕ) (initial : Finset (I × V)) :
    ∃ added : Finset (I × V),
      (∀ cell ∈ added, cell.2 ∈ erasePieceIncidences paths initial cell.1) ∧
      L^3*(initial ∪ added).card + survivingPairJointPhaseCharge paths L (initial ∪ added) ≤
        L^3*initial.card + contactCappedJointPhaseCharge paths L initial := by
  classical
  let added := (univ : Finset (I × V)).filter (fun cell => L^3 < contactJointPhaseCost paths L initial cell)
  have occupied (cell : I × V) (on : cell ∈ added) : cell.2 ∈ erasePieceIncidences paths initial cell.1 := by
    have positive : 0 < contactJointPhaseCost paths L initial cell :=
      (Nat.zero_le _).trans_lt (mem_filter.mp on).2
    by_contra missing
    have zero : contactJointPhaseCost paths L initial cell = 0 := by
      unfold contactJointPhaseCost
      apply sum_eq_zero
      intro pair inside
      have label := (mem_filter.mp inside).2
      apply survivingPairJointPhaseCost_eq_zero_of_no_patterns
      intro t present
      obtain ⟨x, contact, onFirst, _⟩ := survivingPairShiftPatterns_contact (@unique) present
      have same := Option.some.inj (contact.symm.trans label)
      apply missing
      rw [← same]
      exact onFirst
    exact positive.ne' zero
  refine ⟨added, occupied, ?_⟩
  have paid := Nat.mul_le_mul_left (L^3) (card_union_le initial added)
  rw [Nat.mul_add] at paid
  rw [← sum_contactJointPhaseCost (@unique) L (initial ∪ added)]
  refine (Nat.add_le_add_right paid _).trans ?_
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  have count : L^3*added.card = ∑ cell : I × V, if cell ∈ added then L^3 else 0 := by
    rw [← sum_filter]
    have filtered : (univ : Finset (I × V)).filter (fun cell => cell ∈ added) = added := by
      ext cell
      simp
    rw [filtered, sum_const]
    change L^3*added.card = added.card*L^3
    exact Nat.mul_comm _ _
  rw [count, ← sum_add_distrib]
  apply sum_le_sum
  intro cell _
  by_cases on : cell ∈ added
  · have less := (mem_filter.mp on).2
    have zero : contactJointPhaseCost paths L (initial ∪ added) cell = 0 := by
      unfold contactJointPhaseCost
      apply sum_eq_zero
      intro pair inside
      exact survivingPairJointPhaseCost_eq_zero_of_deleted_contact (@unique) (mem_filter.mp inside).2
        (mem_union_right _ on)
    simp [on, zero, min_eq_left less.le]
  · have small : contactJointPhaseCost paths L initial cell ≤ L^3 := by
      apply Nat.le_of_not_gt
      exact fun greater => on (mem_filter.mpr ⟨mem_univ _, greater⟩)
    rw [ite_eq_right on, zero_add, min_eq_right small]
    apply sum_le_sum
    intro pair _
    exact survivingPairJointPhaseCost_anti simple L subset_union_left pair

theorem contactCappedJointPhaseCharge_le_pair_charge {paths : I → List V}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y) (L : ℕ) (initial : Finset (I × V)) :
    contactCappedJointPhaseCharge paths L initial ≤ survivingPairJointPhaseCharge paths L initial := by
  rw [← sum_contactJointPhaseCost (@unique) L initial]
  exact sum_le_sum (fun _ _ => min_le_right _ _)

theorem regularization_list_frozen_full_seven_of_contact_capped_phase_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+contactCappedJointPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  obtain ⟨added, _, bound⟩ := exists_added_contact_mask_of_capped_charge simple (@unique) L initial
  exact regularization_list_frozen_full_seven_of_joint_pair_budget paths simple (@unique) free
    hn hp dense long (initial ∪ added) (fun high => (Nat.mul_le_mul_left 3 bound).trans (span high))

theorem regularization_literal_frozen_full_seven_of_contact_capped_phase_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+contactCappedJointPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_contact_capped_phase_budget paths simple (@unique)
        free hn hp dense long initial span

end OnlineReachabilityPreservers
