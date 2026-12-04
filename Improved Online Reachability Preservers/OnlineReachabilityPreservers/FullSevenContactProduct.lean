import OnlineReachabilityPreservers.FullSevenContactStars

/-! Express the exact repair charge through the existing per-pair
activation counts and a product of their avoidance fractions. -/

namespace OnlineReachabilityPreservers

open Finset

section PhaseGroups

variable {I C V : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C] [DecidableEq V]

/-- The independent full fiber in a row group contains exactly the
assignments that respect the prescribed closing coordinate, if present. -/
noncomputable def fixedClosingPhaseGroup {L : ℕ} (key : I → C) (closing : I)
    (phase : Fin L) (c : C) : Finset ({i : I // key i = c} → Fin L) := by
  classical
  exact univ.filter fun inside =>
    ∀ i : {i : I // key i = c}, i.val = closing → inside i = phase

theorem card_fixed_closing_phase_eq_group_product {L : ℕ}
    (key : I → C) (closing : I) (phase : Fin L) :
    (univ.filter (fun offset : I → Fin L => offset closing = phase)).card =
      ∏ c : C, (fixedClosingPhaseGroup key closing phase c).card := by
  classical
  rw [← card_phase_assignments_of_disjoint_row_groups key]
  congr 1
  ext offset
  simp only [fixedClosingPhaseGroup, mem_filter, mem_univ, true_and]
  constructor
  · intro fixed c i same
    rwa [same]
  · intro all
    exact all (key closing) ⟨closing, rfl⟩ rfl

/-- The avoidance fraction at a fixed closing phase is the product
of the avoidance fractions of the disjoint supporting groups. -/
theorem no_triangle_fraction_at_fixed_phase_of_row_groups
    (paths : I → List V) {L : ℕ} (key : I → C) (closing : I) (phase : Fin L)
    (patterns : Finset (TriangleShiftPattern I V))
    (closes : ∀ t ∈ patterns, t.closing = closing)
    (together : ∀ t ∈ patterns, key t.first = key t.second) :
    ((by classical exact ((univ : Finset (I → Fin L)).filter (fun offset =>
      offset closing = phase ∧ ¬ ∃ t ∈ patterns,
        offset t.closing ∈ t.closingPhases paths L ∧
        offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L)).card : ℕ) : ℚ) /
      (univ.filter (fun offset : I → Fin L => offset closing = phase)).card =
      ∏ c : C, ((trianglePhaseAvoidanceInGroup paths key closing phase patterns together c).card : ℚ) /
        (fixedClosingPhaseGroup key closing phase c).card := by
  rw [card_no_triangle_at_fixed_phase_of_row_groups paths key closing phase patterns closes together,
    card_fixed_closing_phase_eq_group_product key closing phase, Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]

/-- Constraining only one support group leaves all other fractions
equal to one. -/
theorem no_triangle_fraction_of_one_group
    (paths : I → List V) {L : ℕ} (key : I → C) (closing : I) (phase : Fin L)
    (patterns : Finset (TriangleShiftPattern I V))
    (closes : ∀ t ∈ patterns, t.closing = closing)
    (together : ∀ t ∈ patterns, key t.first = key t.second) (chosen : C) :
    let only := patterns.filter (fun t => key t.first = chosen)
    ((by classical exact ((univ : Finset (I → Fin L)).filter (fun offset =>
      offset closing = phase ∧ ¬ ∃ t ∈ only,
        offset t.closing ∈ t.closingPhases paths L ∧
        offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L)).card : ℕ) : ℚ) /
      (univ.filter (fun offset : I → Fin L => offset closing = phase)).card =
      ((trianglePhaseAvoidanceInGroup paths key closing phase patterns together chosen).card : ℚ) /
        (fixedClosingPhaseGroup key closing phase chosen).card := by
  classical
  let only := patterns.filter (fun t => key t.first = chosen)
  have onlyCloses (t : TriangleShiftPattern I V) (on : t ∈ only) : t.closing = closing :=
    closes t (mem_filter.mp on).1
  have onlyTogether (t : TriangleShiftPattern I V) (on : t ∈ only) : key t.first = key t.second :=
    together t (mem_filter.mp on).1
  change _ = _
  rw [no_triangle_fraction_at_fixed_phase_of_row_groups paths key closing phase only onlyCloses onlyTogether]
  rw [Finset.prod_eq_single chosen]
  · have same :
      trianglePhaseAvoidanceInGroup paths key closing phase only onlyTogether chosen =
        trianglePhaseAvoidanceInGroup paths key closing phase patterns together chosen := by
      ext inside
      simp only [trianglePhaseAvoidanceInGroup, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨fixed, avoids⟩
        exact ⟨fixed, fun t on place => avoids t (mem_filter.mpr ⟨on, place⟩) place⟩
      · rintro ⟨fixed, avoids⟩
        exact ⟨fixed, fun t on place => avoids t (mem_filter.mp on).1 place⟩
    rw [same]
  · intro c _ different
    have same : trianglePhaseAvoidanceInGroup paths key closing phase only onlyTogether c =
        fixedClosingPhaseGroup key closing phase c := by
      ext inside
      simp only [trianglePhaseAvoidanceInGroup, fixedClosingPhaseGroup, mem_filter, mem_univ, true_and]
      refine ⟨And.left, fun fixed => ⟨fixed, ?_⟩⟩
      intro t on place
      exact (different (place.symm.trans (mem_filter.mp on).2)).elim
    rw [same]
    apply div_self
    exact_mod_cast (card_ne_zero.mpr ⟨fun _ => phase, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩)
  · exact fun absent => (absent (mem_univ _)).elim

theorem card_fixed_closing_phase {L : ℕ} (row : I) (phase : Fin L) :
    (univ.filter (fun offset : I → Fin L => offset row = phase)).card = L ^ (Fintype.card I - 1) := by
  classical
  simpa only [mem_singleton, card_singleton, Nat.mul_one] using
    shifted_offsets_single_row_card row ({phase} : Finset (Fin L))

end PhaseGroups

section Contacts

variable {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]

/-- Count the active assignments for one actual pair. Pairs outside
the contact and pairs reusing the closing row contribute zero. -/
noncomputable def exactContactCenterActivationCount (paths : I → List V) {L : ℕ}
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (cell : I × V) (phase : Fin L)
    (center : I) : ℕ := by
  classical
  exact if (cell.1, center) ∈ contactsPairGroup paths cell ∧ cell.1 ≠ center then
    exactSharedLegConditionalCount paths (patterns (cell.1, center)) cell.1 center phase else 0

private theorem closingPhase_avoidance_fraction_eq_complement
    (paths : I → List V) {L : ℕ} (h : I) (phase : Fin L)
    (patterns : Finset (TriangleShiftPattern I V)) :
    let fiber := (univ : Finset (I → Fin L)).filter (fun offset => offset h = phase)
    let activates (offset : I → Fin L) := ∃ t ∈ patterns,
      offset t.closing ∈ t.closingPhases paths L ∧ offset t.first ∈ t.firstPhases paths L ∧
        offset t.second ∈ t.secondPhases paths L
    ((fiber.filter (fun offset => ¬ activates offset)).card : ℚ) / fiber.card =
      1 - ((fiber.filter activates).card : ℚ) / fiber.card := by
  classical
  dsimp only
  let fiber := (univ : Finset (I → Fin L)).filter (fun offset => offset h = phase)
  let activates (offset : I → Fin L) := ∃ t ∈ patterns,
    offset t.closing ∈ t.closingPhases paths L ∧ offset t.first ∈ t.firstPhases paths L ∧
      offset t.second ∈ t.secondPhases paths L
  change ((fiber.filter (fun offset => ¬ activates offset)).card : ℚ) / fiber.card =
    1 - ((fiber.filter activates).card : ℚ) / fiber.card
  have parts := card_filter_add_card_filter_not (s := fiber) activates
  have eq : (fiber.card : ℚ) = (fiber.filter activates).card +
      (fiber.filter (fun offset => ¬ activates offset)).card := by
    exact_mod_cast parts.symm
  have positive : 0 < fiber.card := card_pos.mpr ⟨fun _ => phase, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  field_simp
  linarith

private theorem contactCenter_pattern_family
    (paths : I → List V)
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (cell : I × V)
    (key : I → I)
    (centered : ∀ pair ∈ contactsPairGroup paths cell, ∀ t ∈ patterns pair,
      key t.first = pair.2 ∧ key t.second = pair.2)
    (cent : I) :
    (contactShiftPatterns paths patterns cell).filter (fun t => key t.first = cent) =
      if (cell.1, cent) ∈ contactsPairGroup paths cell then patterns (cell.1, cent) else ∅ := by
  classical
  split_ifs with inside
  · ext t
    constructor
    · intro on
      obtain ⟨union, center⟩ := mem_filter.mp on
      obtain ⟨pair, belongs, listed⟩ := mem_biUnion.mp union
      have first := pairClosingContact_fst (mem_filter.mp belongs).2
      have last := (centered pair belongs t listed).1.symm.trans center
      exact (Prod.ext first last : pair = (cell.1, cent)) ▸ listed
    · intro on
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(cell.1, cent), inside, on⟩,
        (centered (cell.1, cent) inside t on).1⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro t on
    obtain ⟨union, center⟩ := mem_filter.mp on
    obtain ⟨pair, belongs, listed⟩ := mem_biUnion.mp union
    have first := pairClosingContact_fst (mem_filter.mp belongs).2
    have last := (centered pair belongs t listed).1.symm.trans center
    exact inside ((Prod.ext first last : pair = (cell.1, cent)) ▸ belongs)

private theorem card_active_in_contact_center
    (paths : I → List V) {L : ℕ}
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (cell : I × V)
    (phase : Fin L) (key : I → I) (center : I)
    (roles : ∀ pair t, t ∈ patterns pair → t.closing = pair.1 ∧ t.closing ≠ t.first ∧
      t.closing ≠ t.second ∧ t.first ≠ t.second ∧ (t.first = pair.2 ∨ t.second = pair.2))
    (centered : ∀ pair ∈ contactsPairGroup paths cell, ∀ t ∈ patterns pair,
      key t.first = pair.2 ∧ key t.second = pair.2) :
    (by classical exact ((univ : Finset (I → Fin L)).filter (fun offset => offset cell.1 = phase ∧
      ∃ t ∈ (contactShiftPatterns paths patterns cell).filter (fun t => key t.first = center),
        offset t.closing ∈ t.closingPhases paths L ∧ offset t.first ∈ t.firstPhases paths L ∧
          offset t.second ∈ t.secondPhases paths L)).card) =
      exactContactCenterActivationCount paths patterns cell phase center := by
  classical
  rw [contactCenter_pattern_family paths patterns cell key centered]
  unfold exactContactCenterActivationCount
  by_cases inside : (cell.1, center) ∈ contactsPairGroup paths cell
  · rw [ite_eq_left inside]
    by_cases distinct : cell.1 ≠ center
    · rw [ite_eq_left ⟨inside, distinct⟩]
      exact card_shared_leg_active_at_fixed_closing_phase paths distinct phase (patterns (cell.1, center))
        (fun t on => by
          obtain ⟨same, first, last, apart, leg⟩ := roles (cell.1, center) t on
          exact ⟨same, same ▸ first, same ▸ last, apart, leg⟩)
    · have empty : patterns (cell.1, center) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t on
        obtain ⟨same, first, last, _, leg⟩ := roles (cell.1, center) t on
        have eq := same.trans (not_ne_iff.mp distinct)
        exact leg.elim (fun a => first (eq.trans a.symm)) (fun a => last (eq.trans a.symm))
      rw [empty, ite_eq_right (fun h => distinct h.2)]
      simp
  · rw [ite_eq_right inside, ite_eq_right (fun h => inside h.1)]
    simp

/-- The exact contact activation fraction is one minus the product
of the avoidance fractions from its individual supporting pairs. -/
theorem exactContactConditionalCount_div_eq_one_sub_center_product
    (paths : I → List V) {L : ℕ} (patterns : I × I → Finset (TriangleShiftPattern I V))
    (cell : I × V) (phase : Fin L) (key : I → I)
    (roles : ∀ pair t, t ∈ patterns pair → t.closing = pair.1 ∧ t.closing ≠ t.first ∧
      t.closing ≠ t.second ∧ t.first ≠ t.second ∧ (t.first = pair.2 ∨ t.second = pair.2))
    (centered : ∀ pair ∈ contactsPairGroup paths cell, ∀ t ∈ patterns pair,
      key t.first = pair.2 ∧ key t.second = pair.2) :
    let total := L ^ (Fintype.card I - 1)
    (exactContactConditionalCount paths patterns cell phase : ℚ) / total =
      1 - ∏ center : I, (1 - (exactContactCenterActivationCount paths patterns cell phase center : ℚ) / total) := by
  classical
  let tSet := contactShiftPatterns paths patterns cell
  let fiber := (univ : Finset (I → Fin L)).filter (fun offset => offset cell.1 = phase)
  have closes (t : TriangleShiftPattern I V) (on : t ∈ tSet) : t.closing = cell.1 := by
    obtain ⟨pair, inside, listed⟩ := mem_biUnion.mp on
    exact (roles pair t listed).1.trans (pairClosingContact_fst (mem_filter.mp inside).2)
  have together (t : TriangleShiftPattern I V) (on : t ∈ tSet) : key t.first = key t.second := by
    obtain ⟨pair, inside, listed⟩ := mem_biUnion.mp on
    exact (centered pair inside t listed).1.trans (centered pair inside t listed).2.symm
  have factor := no_triangle_fraction_at_fixed_phase_of_row_groups paths key cell.1 phase tSet closes together
  have complement := closingPhase_avoidance_fraction_eq_complement paths cell.1 phase tSet
  simp only [filter_filter] at complement
  have active : (exactContactConditionalCount paths patterns cell phase : ℚ) / fiber.card =
      1 - ∏ c : I, ((trianglePhaseAvoidanceInGroup paths key cell.1 phase tSet together c).card : ℚ) /
        (fixedClosingPhaseGroup key cell.1 phase c).card := by
    unfold exactContactConditionalCount
    rw [← factor]
    linarith
  dsimp only
  rw [← card_fixed_closing_phase cell.1 phase]
  rw [active]
  congr 1
  apply prod_congr rfl
  intro center _
  have one := no_triangle_fraction_of_one_group paths key cell.1 phase tSet closes together center
  have only := closingPhase_avoidance_fraction_eq_complement paths cell.1 phase
    (tSet.filter (fun t => key t.first = center))
  simp only [filter_filter] at only
  rw [← one, only, card_active_in_contact_center paths patterns cell phase key center roles centered]

variable [Fintype V]

/-- For the actual masked phase patterns, the required support grouping
follows already from full exclusion through three. -/
theorem masked_exact_contact_fraction_eq_one_sub_center_product
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (SourceAudit.BeforeIn paths) 3)
    {L : ℕ} (initial : Finset (I × V)) (phase : Fin L)
    (early : TriangleShiftPattern I V → Bool) (cell : I × V) :
    let patterns := maskedOrientedPairPatterns paths initial phase early
    let total := L ^ (Fintype.card I - 1)
    (exactContactConditionalCount paths patterns cell phase : ℚ) / total =
      1 - ∏ center : I, (1 - (exactContactCenterActivationCount paths patterns cell phase center : ℚ) / total) := by
  classical
  obtain ⟨key, centered⟩ :=
    exists_grouping_by_center_of_masked_contacts paths simple (@unique) free initial phase early cell
  refine exactContactConditionalCount_div_eq_one_sub_center_product paths _ cell phase key ?_ centered
  intro pair t on
  have original := (mem_filter.mp (mem_filter.mp on).1).1
  obtain ⟨triangle, row, leg, _, _⟩ := mem_filter.mp original
  have distinct := (mem_filter.mp triangle).2
  exact ⟨row, distinct.1, distinct.2.1, distinct.2.2.1, leg⟩

end Contacts

end OnlineReachabilityPreservers
