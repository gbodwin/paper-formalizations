import OnlineReachabilityPreservers.FullSevenExactSharedLegContacts

/-! Count the full union of phase events assigned to an original incidence. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

section Groups

variable {I C V : Type*} [Fintype I] [Fintype C] [DecidableEq C] [DecidableEq I] [DecidableEq V]

private def phaseAssignmentForGroups (key : I → C) (L : ℕ) :
    (I → Fin L) ≃ ((c : C) → {i : I // key i = c} → Fin L) where
  toFun offset _ i := offset i.val
  invFun groupOffset i := groupOffset (key i) ⟨i, rfl⟩
  left_inv offset := rfl
  right_inv groupOffset := by
    funext c i
    obtain ⟨i, rfl⟩ := i
    rfl

/-- Restrictions inside disjoint groups of rows multiply. -/
theorem card_phase_assignments_of_disjoint_row_groups {L : ℕ} (key : I → C)
    (allowed : (c : C) → Finset ({i : I // key i = c} → Fin L)) :
    ((univ : Finset (I → Fin L)).filter (fun offset =>
      ∀ c, (fun i : {i : I // key i = c} => offset i.val) ∈ allowed c)).card =
      ∏ c : C, (allowed c).card := by
  classical
  let equiv := phaseAssignmentForGroups key L
  let total := (univ : Finset (I → Fin L)).filter (fun offset =>
    ∀ c, (fun i : {i : I // key i = c} => offset i.val) ∈ allowed c)
  have images : total.map equiv.toEmbedding = Fintype.piFinset allowed := by
    ext groupOffset
    rw [Fintype.mem_piFinset]
    constructor
    · intro on
      obtain ⟨offset, yes, rfl⟩ := mem_map.mp on
      exact (mem_filter.mp yes).2
    · intro on
      refine mem_map.mpr ⟨equiv.symm groupOffset, mem_filter.mpr ⟨mem_univ _, ?_⟩, equiv.apply_symm_apply _⟩
      intro c
      change equiv (equiv.symm groupOffset) c ∈ allowed c
      rw [equiv.apply_symm_apply]
      exact on c
  calc
    total.card = (total.map equiv.toEmbedding).card := (card_map _).symm
    _ = _ := by rw [images, Fintype.card_piFinset]

/-- Allowed assignments inside one group when every active triangle is avoided. -/
noncomputable def trianglePhaseAvoidanceInGroup (paths : I → List V) {L : ℕ}
    (key : I → C) (closing : I) (phase : Fin L) (patterns : Finset (TriangleShiftPattern I V))
    (together : ∀ t ∈ patterns, key t.first = key t.second) (c : C) :
    Finset ({i : I // key i = c} → Fin L) := by
  classical
  exact univ.filter fun groupOffset =>
    (∀ i : {i : I // key i = c}, i.val = closing → groupOffset i = phase) ∧
    ∀ (t : TriangleShiftPattern I V) (on : t ∈ patterns) (place : key t.first = c),
      phase ∈ t.closingPhases paths L →
      ¬ (groupOffset ⟨t.first, place⟩ ∈ t.firstPhases paths L ∧
        groupOffset ⟨t.second, (together t on).symm.trans place⟩ ∈ t.secondPhases paths L)

/-- At a fixed closing phase, the exact avoidance count factors over any
groups containing both supporting rows of each candidate triangle. -/
theorem card_no_triangle_at_fixed_phase_of_row_groups
    (paths : I → List V) {L : ℕ} (key : I → C) (closing : I) (phase : Fin L)
    (patterns : Finset (TriangleShiftPattern I V))
    (closes : ∀ t ∈ patterns, t.closing = closing)
    (together : ∀ t ∈ patterns, key t.first = key t.second) :
    (by classical exact ((univ : Finset (I → Fin L)).filter (fun offset =>
      offset closing = phase ∧ ¬ ∃ t ∈ patterns,
        offset t.closing ∈ t.closingPhases paths L ∧
        offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L)).card) =
      ∏ c : C, (trianglePhaseAvoidanceInGroup paths key closing phase patterns together c).card := by
  classical
  refine Eq.trans ?_ (card_phase_assignments_of_disjoint_row_groups key
    (trianglePhaseAvoidanceInGroup paths key closing phase patterns together))
  congr 1
  ext offset
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨fixed, avoids⟩ c
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · intro i eq
      change offset i.val = phase
      rwa [eq]
    · intro t on place atPhase happens
      refine avoids ⟨t, on, ?_, happens⟩
      rw [closes t on, fixed]
      exact atPhase
  · intro groupOffset
    have fixed : offset closing = phase :=
      (mem_filter.mp (groupOffset (key closing))).2.1 ⟨closing, rfl⟩ rfl
    refine ⟨fixed, ?_⟩
    rintro ⟨t, on, atPhase, first, last⟩
    rw [closes t on, fixed] at atPhase
    exact (mem_filter.mp (groupOffset (key t.first))).2.2 t on rfl atPhase ⟨first, last⟩

/-- Subtract the product of the group avoidance counts from the full
closing-phase fiber to count a union of activation events exactly. -/
theorem card_triangle_union_at_fixed_phase_of_row_groups
    (paths : I → List V) {L : ℕ} (key : I → C) (closing : I) (phase : Fin L)
    (patterns : Finset (TriangleShiftPattern I V))
    (closes : ∀ t ∈ patterns, t.closing = closing)
    (together : ∀ t ∈ patterns, key t.first = key t.second) :
    (by classical exact ((univ : Finset (I → Fin L)).filter (fun offset =>
      offset closing = phase ∧ ∃ t ∈ patterns,
        offset t.closing ∈ t.closingPhases paths L ∧
        offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L)).card) =
      (univ.filter (fun offset : I → Fin L => offset closing = phase)).card -
        ∏ c : C, (trianglePhaseAvoidanceInGroup paths key closing phase patterns together c).card := by
  classical
  let fiber := (univ : Finset (I → Fin L)).filter (fun offset => offset closing = phase)
  let activates (offset : I → Fin L) := ∃ t ∈ patterns,
    offset t.closing ∈ t.closingPhases paths L ∧
      offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L
  have count := card_filter_add_card_filter_not (s := fiber) activates
  have avoidance : (fiber.filter fun offset => ¬ activates offset).card =
      ∏ c : C, (trianglePhaseAvoidanceInGroup paths key closing phase patterns together c).card := by
    simpa only [fiber, activates, filter_filter] using
      card_no_triangle_at_fixed_phase_of_row_groups paths key closing phase patterns closes together
  rw [avoidance] at count
  simpa only [fiber, activates, filter_filter] using Nat.eq_sub_of_add_eq count

end Groups

variable {I V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]

/-- All patterns assigned to the same original incidence. -/
noncomputable def contactShiftPatterns (paths : I → List V)
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (cell : I × V) :
    Finset (TriangleShiftPattern I V) := by
  classical
  exact (contactsPairGroup paths cell).biUnion patterns

/-- Count the union of eligible events at this contact and closing phase. -/
noncomputable def exactContactConditionalCount (paths : I → List V) {L : ℕ}
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (cell : I × V)
    (phase : Fin L) : ℕ := by
  classical
  exact ((univ : Finset (I → Fin L)).filter fun offset => offset cell.1 = phase ∧
    ∃ t ∈ contactShiftPatterns paths patterns cell,
      offset t.closing ∈ t.closingPhases paths L ∧
        offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L).card

omit [Fintype V] in
/-- For a contact, place the two legs of each pattern in the same row group.
The activation count is the full closing-phase fiber less the product of
the group avoidance counts. -/
theorem exactContactConditionalCount_eq_groups {C : Type*} [Fintype C] [DecidableEq C]
    (paths : I → List V) {L : ℕ} (key : I → C)
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (cell : I × V) (phase : Fin L)
    (closes : ∀ pair t, t ∈ patterns pair → t.closing = pair.1)
    (together : ∀ t ∈ contactShiftPatterns paths patterns cell, key t.first = key t.second) :
    exactContactConditionalCount paths patterns cell phase =
      (univ.filter (fun offset : I → Fin L => offset cell.1 = phase)).card -
        ∏ c : C, (trianglePhaseAvoidanceInGroup paths key cell.1 phase
          (contactShiftPatterns paths patterns cell) together c).card := by
  classical
  unfold exactContactConditionalCount
  apply card_triangle_union_at_fixed_phase_of_row_groups
  intro t on
  obtain ⟨pair, assigned, listed⟩ := mem_biUnion.mp on
  exact (closes pair t listed).trans (pairClosingContact_fst (mem_filter.mp assigned).2)

/-- Round the union count up on the usual conditional scale and take the
smaller of this cap and the sum-based cap. -/
noncomputable def conditionalExactContactUnionCharge (paths : I → List V) {L : ℕ}
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (cell : I × V)
    (phase : Fin L) : ℕ :=
  let scale := L^(Fintype.card I - 3)
  min (conditionalExactSharedLegContactCharge paths patterns cell phase)
    ((exactContactConditionalCount paths patterns cell phase + scale - 1) / scale)

theorem conditional_contact_active_phase_count_le_with_exact_union
    (paths : I → List V) {L : ℕ} (positive : 0 < L) (enough : 3 ≤ Fintype.card I)
    (cell : I × V) (phase : Fin L)
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (active : (I → Fin L) → Finset (I × I))
    (roles : ∀ pair t, t ∈ patterns pair → t.closing = pair.1 ∧ t.closing ≠ t.first ∧
      t.closing ≠ t.second ∧ t.first ≠ t.second ∧ (t.first = pair.2 ∨ t.second = pair.2))
    (events : ∀ offset : I → Fin L, offset cell.1 = phase → ∀ pair ∈ contactsPairGroup paths cell,
      pair ∈ active offset → ∃ t ∈ patterns pair,
        offset t.closing ∈ t.closingPhases paths L ∧
        offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L) :
    (by classical exact ((univ : Finset (I → Fin L)).filter (fun offset =>
      offset cell.1 = phase ∧ cell ∈ activeClosingContactCells paths (active offset))).card) ≤
      L^(Fintype.card I - 3) * conditionalExactContactUnionCharge paths patterns cell phase := by
  classical
  let scale := L^(Fintype.card I - 3)
  unfold conditionalExactContactUnionCharge
  rw [mul_min]
  refine le_min
    (conditional_contact_active_phase_count_le_with_exact_shared_leg paths positive enough
      cell phase patterns active roles events) ?_
  have coverage : ((univ : Finset (I → Fin L)).filter (fun offset =>
      offset cell.1 = phase ∧ cell ∈ activeClosingContactCells paths (active offset))).card ≤
      exactContactConditionalCount paths patterns cell phase := by
    unfold exactContactConditionalCount
    apply card_le_card
    intro offset on
    obtain ⟨_, fixed, used⟩ := mem_filter.mp on
    obtain ⟨pair, activePair, assigned⟩ := (mem_filter.mp used).2
    have inGroup : pair ∈ contactsPairGroup paths cell := mem_filter.mpr ⟨mem_univ _, assigned⟩
    obtain ⟨t, listed, realized⟩ := events offset fixed pair inGroup activePair
    exact mem_filter.mpr ⟨mem_univ _, fixed, t, mem_biUnion.mpr ⟨pair, inGroup, listed⟩, realized⟩
  change _ ≤ scale * ((exactContactConditionalCount paths patterns cell phase + scale - 1) / scale)
  refine coverage.trans ?_
  have positiveScale : 0 < scale := pow_pos positive _
  have split := Nat.mod_add_div (exactContactConditionalCount paths patterns cell phase + scale - 1) scale
  have remainder := Nat.mod_lt (exactContactConditionalCount paths patterns cell phase + scale - 1) positiveScale
  omega

noncomputable def maskedExactContactUnionPhaseCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) : ℕ :=
  maskedPhaseChargeFromContactCaps paths (conditionalExactContactUnionCharge (L := L) paths) initial

theorem maskedExactContactUnionPhaseCharge_le_maskedExactSharedLeg
    (paths : I → List V) (L : ℕ) (initial : Finset (I × V)) :
    maskedExactContactUnionPhaseCharge paths L initial ≤ maskedExactSharedLegPhaseCharge paths L initial :=
  maskedPhaseChargeFromContactCaps_mono paths _ _ initial (fun _ _ _ _ => min_le_left _ _)

theorem regularization_list_frozen_full_seven_of_masked_exact_contact_union_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (budget : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+maskedExactContactUnionPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_weighted_repeat_phase_budget paths simple
    (@unique) free hn hp dense long initial (fun L => maskedExactContactUnionPhaseCharge paths L initial) ?_ budget
  dsimp only
  intro positive enough
  exact exists_shifted_masked_contacts_with_minimized_conditional_caps
    (originalPackedPathRanksOfUnique paths simple (@unique)) (fun _ _ => rfl)
    simple (@unique) free positive enough initial (62*(∑ i, (paths i).length)) (117*p)
    (conditionalExactContactUnionCharge paths)
    (fun cell phase patterns active roles events =>
      conditional_contact_active_phase_count_le_with_exact_union paths positive enough cell phase
        patterns active roles events)

theorem regularization_literal_frozen_full_seven_of_masked_exact_contact_union_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (budget : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+maskedExactContactUnionPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_masked_exact_contact_union_budget paths simple (@unique)
        free hn hp dense long initial budget

end OnlineReachabilityPreservers
