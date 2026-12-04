import OnlineReachabilityPreservers.FullSevenMaskedSharedLegPhases

/-! Count activation of one closing-row and supporting-row pair exactly.
After fixing their phases, conditions on the other rows are independent. -/

namespace OnlineReachabilityPreservers

open Finset

variable {I V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I]

/-- Fix the two common rows' phases and collect the remaining allowed
phases separately for every possible third row. -/
noncomputable def conditionalThirdRowPhases (paths : I → List V) {L : ℕ}
    (patterns : Finset (TriangleShiftPattern I V)) (leg : I) (atClosing atLeg : Fin L)
    (row : I) : Finset (Fin L) := by
  classical
  exact (patterns.filter fun t =>
    atClosing ∈ t.closingPhases paths L ∧
      (if t.first = leg then t.second else t.first) = row ∧
      (if t.first = leg then atLeg ∈ t.firstPhases paths L else atLeg ∈ t.secondPhases paths L)).biUnion
    (fun t => if t.first = leg then t.secondPhases paths L else t.firstPhases paths L)

omit [Fintype I] in
/-- Conditioned on a closing and a common-leg phase, realizing at least
one triangle is a union of conditions on the remaining rows. -/
theorem shared_leg_activation_iff_third_row_event
    (paths : I → List V) {L : ℕ} {closing leg : I} (atClosing atLeg : Fin L)
    (patterns : Finset (TriangleShiftPattern I V))
    (roles : ∀ t ∈ patterns, t.closing = closing ∧ closing ≠ t.first ∧
      closing ≠ t.second ∧ t.first ≠ t.second ∧ (t.first = leg ∨ t.second = leg))
    {offset : I → Fin L} (closeFixed : offset closing = atClosing) (legFixed : offset leg = atLeg) :
    (∃ t ∈ patterns, offset t.closing ∈ t.closingPhases paths L ∧
      offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L) ↔
      ∃ k, k ≠ closing ∧ k ≠ leg ∧
        offset k ∈ conditionalThirdRowPhases paths patterns leg atClosing atLeg k := by
  classical
  constructor
  · rintro ⟨t,on,active,first,second⟩
    obtain ⟨row,nFirst,nSecond,separate,shared⟩ := roles t on
    rw [row, closeFixed] at active
    by_cases left : t.first = leg
    · rw [left, legFixed] at first
      refine ⟨t.second,nSecond.symm,?_,mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨on,active,?_,?_⟩,?_⟩⟩
      · exact left ▸ separate.symm
      · rw [ite_eq_left left]
      · rwa [ite_eq_left left]
      · rwa [ite_eq_left left]
    · have right := shared.resolve_left left
      rw [right, legFixed] at second
      refine ⟨t.first,nFirst.symm,left,mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨on,active,?_,?_⟩,?_⟩⟩
      · rw [ite_eq_right left]
      · rwa [ite_eq_right left]
      · rwa [ite_eq_right left]
  · rintro ⟨k,_,_,event⟩
    obtain ⟨t,on,rest⟩ := mem_biUnion.mp event
    obtain ⟨listed,active,third,shared⟩ := mem_filter.mp on
    obtain ⟨row,_,_,_,legOn⟩ := roles t listed
    refine ⟨t,listed,?_,?_⟩
    · rwa [row,closeFixed]
    · by_cases left : t.first = leg
      · rw [ite_eq_left left] at third shared rest
        exact ⟨by rwa [left,legFixed],third.symm ▸ rest⟩
      · have right := legOn.resolve_left left
        rw [ite_eq_right left] at third shared rest
        exact ⟨third.symm ▸ rest,by rwa [right,legFixed]⟩

private noncomputable def sharedLegAvoidanceSlots (paths : I → List V) {L : ℕ}
    (patterns : Finset (TriangleShiftPattern I V)) (closing leg : I) (atClosing atLeg : Fin L)
    (row : I) : Finset (Fin L) := by
  classical
  exact if row = closing then {atClosing} else if row = leg then {atLeg}
    else univ \ conditionalThirdRowPhases paths patterns leg atClosing atLeg row

/-- The exact complement is a product of independent phase restrictions. -/
theorem card_shared_leg_inactive_at_two_fixed_phases
    (paths : I → List V) {L : ℕ} {closing leg : I} (different : closing ≠ leg) (atClosing atLeg : Fin L)
    (patterns : Finset (TriangleShiftPattern I V))
    (roles : ∀ t ∈ patterns, t.closing = closing ∧ closing ≠ t.first ∧
      closing ≠ t.second ∧ t.first ≠ t.second ∧ (t.first = leg ∨ t.second = leg)) :
    (by classical exact ((univ : Finset (I → Fin L)).filter
      (fun offset => offset closing = atClosing ∧ offset leg = atLeg ∧
        ¬ ∃ t ∈ patterns, offset t.closing ∈ t.closingPhases paths L ∧
          offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L)).card) =
      ∏ row : I, if row=closing ∨ row=leg then 1 else
        L - (conditionalThirdRowPhases paths patterns leg atClosing atLeg row).card := by
  classical
  let slots := sharedLegAvoidanceSlots paths patterns closing leg atClosing atLeg
  have same : (univ.filter (fun offset : I → Fin L =>
      offset closing = atClosing ∧ offset leg = atLeg ∧
        ¬ ∃ t ∈ patterns, offset t.closing ∈ t.closingPhases paths L ∧
          offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L)) =
      Fintype.piFinset slots := by
    ext offset
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨_, closeFixed, legFixed, absent⟩ row
      by_cases close : row = closing
      · simp [slots, sharedLegAvoidanceSlots, close, closeFixed]
      by_cases along : row = leg
      · simp [slots, sharedLegAvoidanceSlots, different.symm, along, legFixed]
      · have off : offset row ∉ conditionalThirdRowPhases paths patterns leg atClosing atLeg row :=
          fun active => absent ((shared_leg_activation_iff_third_row_event paths atClosing atLeg
            patterns roles closeFixed legFixed).mpr ⟨row,close,along,active⟩)
        simp [slots, sharedLegAvoidanceSlots, close, along, off]
    · intro all
      have closeFixed : offset closing = atClosing := by
        simpa [slots, sharedLegAvoidanceSlots] using all closing
      have legFixed : offset leg = atLeg := by
        simpa [slots, sharedLegAvoidanceSlots, different.symm] using all leg
      refine ⟨mem_univ _,closeFixed,legFixed,?_⟩
      intro realized
      obtain ⟨row,close,along,active⟩ := (shared_leg_activation_iff_third_row_event paths atClosing atLeg
        patterns roles closeFixed legFixed).mp realized
      have outside : offset row ∉ conditionalThirdRowPhases paths patterns leg atClosing atLeg row := by
        simpa [slots, sharedLegAvoidanceSlots, close, along] using all row
      exact outside active
  rw [same, Fintype.card_piFinset]
  apply prod_congr rfl
  intro row _
  by_cases close : row = closing
  · simp [slots, sharedLegAvoidanceSlots, close]
  by_cases along : row = leg
  · simp [slots, sharedLegAvoidanceSlots, different.symm, along]
  · simp [slots, sharedLegAvoidanceSlots, close, along, card_sdiff_of_subset (subset_univ _)]

/-- The exact number of activated assignments is the size of the fixed
fiber less the independent avoidance count. -/
theorem card_shared_leg_active_at_two_fixed_phases
    (paths : I → List V) {L : ℕ} {closing leg : I} (different : closing ≠ leg) (atClosing atLeg : Fin L)
    (patterns : Finset (TriangleShiftPattern I V))
    (roles : ∀ t ∈ patterns, t.closing = closing ∧ closing ≠ t.first ∧
      closing ≠ t.second ∧ t.first ≠ t.second ∧ (t.first = leg ∨ t.second = leg)) :
    (by classical exact ((univ : Finset (I → Fin L)).filter
      (fun offset => offset closing = atClosing ∧ offset leg = atLeg ∧
        ∃ t ∈ patterns, offset t.closing ∈ t.closingPhases paths L ∧
          offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L)).card) =
      (∏ row : I, if row=closing ∨ row=leg then 1 else L) -
      ∏ row : I, if row=closing ∨ row=leg then 1 else
        L - (conditionalThirdRowPhases paths patterns leg atClosing atLeg row).card := by
  classical
  let fiber := (univ : Finset (I → Fin L)).filter
    fun offset => offset closing = atClosing ∧ offset leg = atLeg
  let on (offset : I → Fin L) := ∃ t ∈ patterns, offset t.closing ∈ t.closingPhases paths L ∧
    offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L
  have count := card_filter_add_card_filter_not (s := fiber) on
  have avoid : (fiber.filter fun offset => ¬ on offset).card =
      ∏ row : I, if row=closing ∨ row=leg then 1 else
        L - (conditionalThirdRowPhases paths patterns leg atClosing atLeg row).card := by
    simpa only [fiber,on,filter_filter,and_assoc] using
      card_shared_leg_inactive_at_two_fixed_phases paths different atClosing atLeg patterns roles
  have total : fiber.card = ∏ row : I, if row=closing ∨ row=leg then 1 else L := by
    have emptyRoles (t : TriangleShiftPattern I V) :
        t ∈ (∅ : Finset (TriangleShiftPattern I V)) → t.closing = closing ∧ closing ≠ t.first ∧
          closing ≠ t.second ∧ t.first ≠ t.second ∧ (t.first = leg ∨ t.second = leg) := by simp
    simpa [fiber,conditionalThirdRowPhases] using card_shared_leg_inactive_at_two_fixed_phases
      paths different atClosing atLeg (∅ : Finset (TriangleShiftPattern I V)) emptyRoles
  rw [avoid, total] at count
  have exactCount := Nat.eq_sub_of_add_eq count
  simpa only [fiber,on,filter_filter,and_assoc] using exactCount

/-- Count active assignments at a fixed closing phase by summing the
complement products over the phase of the shared leg. -/
noncomputable def exactSharedLegConditionalCount (paths : I → List V) {L : ℕ}
    (patterns : Finset (TriangleShiftPattern I V)) (closing leg : I) (atClosing : Fin L) : ℕ := by
  classical
  exact
      ∑ atLeg : Fin L,
        ((∏ row : I, if row=closing ∨ row=leg then 1 else L) -
          ∏ row : I, if row=closing ∨ row=leg then 1 else
            L - (conditionalThirdRowPhases paths patterns leg atClosing atLeg row).card)

/-- Sum the exact activations over the phases of the shared row. -/
theorem card_shared_leg_active_at_fixed_closing_phase
    (paths : I → List V) {L : ℕ} {closing leg : I} (different : closing ≠ leg) (atClosing : Fin L)
    (patterns : Finset (TriangleShiftPattern I V))
    (roles : ∀ t ∈ patterns, t.closing = closing ∧ closing ≠ t.first ∧
      closing ≠ t.second ∧ t.first ≠ t.second ∧ (t.first = leg ∨ t.second = leg)) :
    (by classical exact ((univ : Finset (I → Fin L)).filter (fun offset => offset closing = atClosing ∧
      ∃ t ∈ patterns, offset t.closing ∈ t.closingPhases paths L ∧
        offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L)).card) =
      exactSharedLegConditionalCount paths patterns closing leg atClosing := by
  unfold exactSharedLegConditionalCount
  classical
  let on (offset : I → Fin L) := offset closing = atClosing ∧
    ∃ t ∈ patterns, offset t.closing ∈ t.closingPhases paths L ∧
      offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L
  let active (offset : I → Fin L) := ({()} : Finset Unit).filter fun _ => on offset
  have fiber := active_assignment_card_eq_sum_fixed_phase active leg ()
  change ((univ : Finset (I → Fin L)).filter on).card = _
  have selected : (univ.filter fun offset : I → Fin L => () ∈ active offset) =
      (univ.filter on) := by
    ext offset
    simp only [active,mem_filter,mem_univ,mem_singleton,true_and]
  rw [← selected, fiber]
  apply sum_congr rfl
  intro phase _
  have conditional : (univ.filter fun offset : I → Fin L => offset leg = phase ∧ () ∈ active offset) =
      (univ.filter fun offset => offset closing = atClosing ∧ offset leg = phase ∧
        ∃ t ∈ patterns, offset t.closing ∈ t.closingPhases paths L ∧
          offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L) := by
    ext offset
    simp only [active,on,mem_filter,mem_univ,mem_singleton,true_and,and_left_comm]
  rw [conditional]
  exact card_shared_leg_active_at_two_fixed_phases paths different atClosing phase patterns roles

/-- Use the smallest integer cap on the usual conditional repair scale. -/
noncomputable def exactSharedLegPairCharge (paths : I → List V) {L : ℕ}
    (patterns : Finset (TriangleShiftPattern I V)) (closing leg : I) (atClosing : Fin L) : ℕ :=
  let scale := L^(Fintype.card I-3)
  (exactSharedLegConditionalCount paths patterns closing leg atClosing + scale - 1) / scale

private theorem round_conditional_count_le_iff {n scale cap : ℕ} (positive : 0 < scale) :
    (n + scale - 1) / scale ≤ cap ↔ n ≤ scale * cap := by
  rw [Nat.div_le_iff_le_mul positive, Nat.mul_comm cap scale]
  omega

theorem exactSharedLegConditionalCount_le_scaled_charge (paths : I → List V)
    {L : ℕ} (positive : 0 < L) (patterns : Finset (TriangleShiftPattern I V))
    (closing leg : I) (atClosing : Fin L) :
    exactSharedLegConditionalCount paths patterns closing leg atClosing ≤
      L^(Fintype.card I-3) * exactSharedLegPairCharge paths patterns closing leg atClosing := by
  exact (round_conditional_count_le_iff (pow_pos positive _)).mp (le_rfl :
      exactSharedLegPairCharge paths patterns closing leg atClosing ≤ _)

theorem exactSharedLegPairCharge_le_sharedLegPairCharge (paths : I → List V)
    {L : ℕ} (positive : 0 < L) (enough : 3 ≤ Fintype.card I) {closing leg : I} (different : closing ≠ leg)
    (patterns : Finset (TriangleShiftPattern I V))
    (roles : ∀ t ∈ patterns, t.closing = closing ∧ t.closing ≠ t.first ∧
      t.closing ≠ t.second ∧ t.first ≠ t.second)
    (hasLeg : ∀ t ∈ patterns, t.first = leg ∨ t.second = leg) (phase : Fin L) :
    exactSharedLegPairCharge paths patterns closing leg phase ≤ conditionalSharedLegPairCharge paths patterns leg phase := by
  have exactCount := card_shared_leg_active_at_fixed_closing_phase paths different phase patterns
    (fun t on => let h := roles t on; ⟨h.1,h.1 ▸ h.2.1,h.1 ▸ h.2.2.1,h.2.2.2,hasLeg t on⟩)
  have upper := conditional_pair_active_phase_count_le_with_shared_leg paths enough different patterns roles hasLeg phase
  rw [exactCount] at upper
  exact (round_conditional_count_le_iff (pow_pos positive _)).mpr upper

end OnlineReachabilityPreservers
