import OnlineReachabilityPreservers.FullSevenMaskedContactOrientation

/-! A pair shares one leg across all its possible triangles. Bound its
conditional charge by the phase support of that leg. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I]

/-- The selected contact fixes one of the two supporting rows. Only
closing triangles active at the fixed closing phase contribute to its
phase support. -/
noncomputable def conditionalSharedLegPhases (paths : I → List V) {L : ℕ}
    (patterns : Finset (TriangleShiftPattern I V)) (leg : I) (phase : Fin L) : Finset (Fin L) := by
  classical
  exact (patterns.filter (fun t => phase ∈ t.closingPhases paths L)).biUnion fun t =>
    if t.first = leg then t.firstPhases paths L else t.secondPhases paths L

noncomputable def conditionalSharedLegPairCharge (paths : I → List V) {L : ℕ}
    (patterns : Finset (TriangleShiftPattern I V)) (leg : I) (phase : Fin L) : ℕ :=
  min (conditionalPairShiftCharge paths patterns phase)
    (L*(conditionalSharedLegPhases paths patterns leg phase).card)

private theorem fixed_row_and_leg_phases_card {L : ℕ} (enough : 3 ≤ Fintype.card I)
    {row leg : I} (different : row ≠ leg) (phase : Fin L) (allowed : Finset (Fin L)) :
    ((univ : Finset (I → Fin L)).filter
      (fun offset => offset row = phase ∧ offset leg ∈ allowed)).card =
      L^(Fintype.card I-3) * (L*allowed.card) := by
  classical
  have extra : ({row,leg} : Finset I).card < (univ : Finset I).card := by
    rw [card_insert_of_notMem (by simpa using different), card_singleton, card_univ]
    omega
  obtain ⟨third,_,outside⟩ := exists_mem_notMem_of_card_lt_card extra
  have one : row ≠ third := fun eq => outside (eq ▸ mem_insert_self _ _)
  have two : leg ≠ third := fun eq => outside (eq ▸ mem_insert_of_mem (mem_singleton_self _))
  have count := shifted_offsets_three_rows_card different one two
    ({phase} : Finset (Fin L)) allowed (univ : Finset (Fin L))
  simp only [mem_singleton, mem_univ, and_true, card_singleton, one_mul, card_univ, Fintype.card_fin] at count
  exact count.trans (by ac_rfl)

theorem conditional_pair_active_phase_count_le_with_shared_leg (paths : I → List V) {L : ℕ}
    (enough : 3 ≤ Fintype.card I) {row leg : I} (different : row ≠ leg)
    (patterns : Finset (TriangleShiftPattern I V))
    (roles : ∀ t ∈ patterns, t.closing = row ∧ t.closing ≠ t.first ∧
      t.closing ≠ t.second ∧ t.first ≠ t.second)
    (hasLeg : ∀ t ∈ patterns, t.first = leg ∨ t.second = leg)
    (phase : Fin L) :
    (by classical exact ((univ : Finset (I → Fin L)).filter (fun offset => offset row = phase ∧
      ∃ t ∈ patterns, offset t.closing ∈ t.closingPhases paths L ∧
        offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L)).card) ≤
      L^(Fintype.card I-3)*conditionalSharedLegPairCharge paths patterns leg phase := by
  classical
  unfold conditionalSharedLegPairCharge
  rw [mul_min]
  apply le_min
  · exact conditional_pair_active_phase_count_le paths enough row patterns roles phase
  · rw [← fixed_row_and_leg_phases_card enough different phase]
    apply card_le_card
    intro offset on
    obtain ⟨_, fixed, t,listed,close,first,last⟩ := mem_filter.mp on
    rw [(roles t listed).1, fixed] at close
    apply mem_filter.mpr
    refine ⟨mem_univ _,fixed,mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨listed,close⟩,?_⟩⟩
    by_cases left : t.first = leg
    · rwa [ite_eq_left left, ← left]
    · rw [ite_eq_right left, ← (hasLeg t listed).resolve_left left]
      exact last

/-- Cap the charge of each pair by the phases of its shared leg, then
combine the pair charges at their common contact. -/
noncomputable def conditionalSharedLegContactCharge (paths : I → List V) {L : ℕ}
    (patterns : I × I → Finset (TriangleShiftPattern I V))
    (cell : I × V) (phase : Fin L) : ℕ := by
  classical
  exact min (if phase ∈ contactPhaseEnvelopeFor paths
      (fun pair => pairShiftEventPhases paths L (patterns pair)) cell then L^2 else 0)
    (∑ pair ∈ contactsPairGroup paths cell, conditionalSharedLegPairCharge paths (patterns pair) pair.2 phase)

theorem conditionalSharedLegContactCharge_le (paths : I → List V) {L : ℕ}
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (cell : I × V) (phase : Fin L) :
    conditionalSharedLegContactCharge paths patterns cell phase ≤
      conditionalContactShiftCharge paths patterns cell phase := by
  classical
  unfold conditionalSharedLegContactCharge
  apply min_le_min le_rfl
  exact sum_le_sum (fun _ _ => min_le_left _ _)

theorem conditional_contact_active_phase_count_le_with_shared_leg [Fintype V]
    (paths : I → List V) {L : ℕ} (enough : 3 ≤ Fintype.card I) (cell : I × V) (phase : Fin L)
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (active : (I → Fin L) → Finset (I × I))
    (roles : ∀ pair t, t ∈ patterns pair → t.closing = pair.1 ∧ t.closing ≠ t.first ∧
      t.closing ≠ t.second ∧ t.first ≠ t.second ∧ (t.first = pair.2 ∨ t.second = pair.2))
    (events : ∀ offset : I → Fin L, offset cell.1 = phase → ∀ pair ∈ contactsPairGroup paths cell,
      pair ∈ active offset → ∃ t ∈ patterns pair,
        offset t.closing ∈ t.closingPhases paths L ∧
        offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L) :
    (by classical exact ((univ : Finset (I → Fin L)).filter (fun offset =>
      offset cell.1 = phase ∧ cell ∈ activeClosingContactCells paths (active offset))).card) ≤
      L^(Fintype.card I-3) * conditionalSharedLegContactCharge paths patterns cell phase := by
  classical
  refine conditional_contact_active_phase_count_le_of_pair_caps paths enough cell phase patterns active
    (fun pair => conditionalSharedLegPairCharge paths (patterns pair) pair.2 phase)
    (fun pair t on => (roles pair t on).1) ?_ events
  intro pair assigned
  have row := pairClosingContact_fst (mem_filter.mp assigned).2
  by_cases different : cell.1 ≠ pair.2
  · refine (card_le_card ?_).trans (conditional_pair_active_phase_count_le_with_shared_leg paths enough
      different (patterns pair) (fun t on => let h := roles pair t on; ⟨h.1.trans row,h.2.1,h.2.2.1,h.2.2.2.1⟩)
      (fun t on => (roles pair t on).2.2.2.2) phase)
    intro offset on
    obtain ⟨_,fixed,inPair⟩ := mem_filter.mp on
    exact mem_filter.mpr ⟨mem_univ _,fixed,events offset fixed pair assigned inPair⟩
  · have none : ((univ : Finset (I → Fin L)).filter
        (fun offset => offset cell.1 = phase ∧ pair ∈ active offset)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro offset on
      obtain ⟨_,fixed,inPair⟩ := mem_filter.mp on
      obtain ⟨t,listed,_⟩ := events offset fixed pair assigned inPair
      obtain ⟨atRow,first,last,_,leg⟩ := roles pair t listed
      have same := atRow.trans (row.trans (not_ne_iff.mp different))
      exact leg.elim (fun eq => first (same.trans eq.symm)) (fun eq => last (same.trans eq.symm))
    rw [none, card_empty]
    exact Nat.zero_le _

variable [Fintype V]

private noncomputable def maskedRowChargeFor (paths : I → List V) {L : ℕ}
    (cap : (I × I → Finset (TriangleShiftPattern I V)) → (I × V) → Fin L → ℕ)
    (initial : Finset (I × V)) (i : I) (phase : Fin L) (early : TriangleShiftPattern I V → Bool) : ℕ :=
  ∑ v : V, cap (maskedOrientedPairPatterns paths initial phase early) (i,v) phase

private noncomputable def maskedRowMinimumFor (paths : I → List V) {L : ℕ}
    (cap : (I × I → Finset (TriangleShiftPattern I V)) → (I × V) → Fin L → ℕ)
    (initial : Finset (I × V)) (i : I) (phase : Fin L) : ℕ := by
  classical
  let costs := (univ : Finset (TriangleShiftPattern I V → Bool)).image
    (maskedRowChargeFor paths cap initial i phase)
  exact costs.min' ⟨_,mem_image.mpr ⟨fun _ => false,mem_univ _,rfl⟩⟩

noncomputable def maskedPhaseChargeFromContactCaps (paths : I → List V) {L : ℕ}
    (cap : (I × I → Finset (TriangleShiftPattern I V)) → (I × V) → Fin L → ℕ)
    (initial : Finset (I × V)) : ℕ :=
  ∑ i, ∑ phase : Fin L, maskedRowMinimumFor paths cap initial i phase

private theorem exists_maskedRowMinimumFor (paths : I → List V) {L : ℕ}
    (cap : (I × I → Finset (TriangleShiftPattern I V)) → (I × V) → Fin L → ℕ)
    (initial : Finset (I × V)) (i : I) (phase : Fin L) :
    ∃ early, maskedRowChargeFor paths cap initial i phase early =
      maskedRowMinimumFor paths cap initial i phase := by
  classical
  unfold maskedRowMinimumFor
  exact (mem_image.mp (min'_mem _ _)).imp (fun _ h => h.2)

theorem maskedPhaseChargeFromContactCaps_mono (paths : I → List V) {L : ℕ}
    (lower upper : (I × I → Finset (TriangleShiftPattern I V)) → (I × V) → Fin L → ℕ)
    (initial : Finset (I × V))
    (bounds : ∀ (i : I) (phase : Fin L) (early : TriangleShiftPattern I V → Bool) v,
      lower (maskedOrientedPairPatterns paths initial phase early) (i,v) phase ≤
        upper (maskedOrientedPairPatterns paths initial phase early) (i,v) phase) :
    maskedPhaseChargeFromContactCaps paths lower initial ≤
      maskedPhaseChargeFromContactCaps paths upper initial := by
  classical
  unfold maskedPhaseChargeFromContactCaps
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro phase _
  obtain ⟨early,minimum⟩ := exists_maskedRowMinimumFor paths upper initial i phase
  rw [← minimum]
  refine (min'_le _ _ (mem_image.mpr ⟨early,mem_univ _,rfl⟩)).trans ?_
  exact sum_le_sum (fun v _ => bounds i phase early v)

noncomputable def maskedSharedLegPhaseCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) : ℕ :=
  maskedPhaseChargeFromContactCaps paths (conditionalSharedLegContactCharge (L := L) paths) initial

theorem maskedSharedLegPhaseCharge_le_maskedPattern (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) :
    maskedSharedLegPhaseCharge paths L initial ≤ maskedPatternPhaseContactCharge paths L initial := by
  classical
  unfold maskedSharedLegPhaseCharge maskedPhaseChargeFromContactCaps maskedPatternPhaseContactCharge
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro phase _
  obtain ⟨early, minimum⟩ := exists_maskedOrientedRowMinimum paths initial i phase
  rw [← minimum]
  refine (min'_le _ _ (mem_image.mpr ⟨early,mem_univ _,rfl⟩)).trans ?_
  exact sum_le_sum (fun v _ => conditionalSharedLegContactCharge_le paths _ (i,v) phase)

theorem exists_shifted_masked_contacts_with_minimized_conditional_caps
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) {L : ℕ} (positive : 0 < L)
    (enough : 3 ≤ Fintype.card I) (initial : Finset (I × V)) (cutWeight contactWeight : ℕ)
    (contactCap : (I × I → Finset (TriangleShiftPattern I V)) → (I × V) → Fin L → ℕ)
    (capSound : ∀ (cell : I × V) (phase : Fin L) (patterns : I × I → Finset (TriangleShiftPattern I V))
      (active : (I → Fin L) → Finset (I × I)),
      (∀ pair t, t ∈ patterns pair → t.closing = pair.1 ∧ t.closing ≠ t.first ∧
        t.closing ≠ t.second ∧ t.first ≠ t.second ∧ (t.first = pair.2 ∨ t.second = pair.2)) →
      (∀ offset : I → Fin L, offset cell.1 = phase → ∀ pair ∈ contactsPairGroup paths cell,
        pair ∈ active offset → ∃ t ∈ patterns pair,
          offset t.closing ∈ t.closingPhases paths L ∧
          offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L) →
      (by classical exact ((univ : Finset (I → Fin L)).filter (fun offset =>
        offset cell.1 = phase ∧ cell ∈ activeClosingContactCells paths (active offset))).card) ≤
        L^(Fintype.card I-3) * contactCap patterns cell phase) :
    ∃ offset : I → Fin L, ∃ added : Finset (I × V),
      let cuts := shiftedRankCuts (fun i => (paths i).length) offset
      let pieces := packedPathPiece indexes cuts
      HitsSixStepRepeats paths pieces (·.fst)
        (liftOriginalIncidenceMask pieces (·.fst) (initial ∪ added)) ∧
      L^3*(cutWeight*cuts.card+contactWeight*added.card) ≤
        L^2*(cutWeight*(∑ i, if L < (paths i).length then (paths i).length-1 else 0)) +
          contactWeight*maskedPhaseChargeFromContactCaps paths contactCap initial := by
  classical
  choose early optimal using fun i (phase : Fin L) => exists_maskedRowMinimumFor paths contactCap initial i phase
  obtain ⟨offset, added, hits, cost⟩ := exists_shifted_masked_pattern_contacts_of_conditional_caps
    indexes ordered simple (@unique) free positive enough initial cutWeight contactWeight early contactCap capSound
  have paid : (∑ i, ∑ phase : Fin L, ∑ v : V,
      contactCap (maskedOrientedPairPatterns paths initial phase (early i phase)) (i,v) phase) =
      maskedPhaseChargeFromContactCaps paths contactCap initial := by
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun phase _ => optimal i phase))
  exact ⟨offset,added,hits,cost.trans_eq (congrArg (fun k => _ + contactWeight*k) paid)⟩

theorem exists_shifted_masked_shared_leg_contacts_with_weighted_budget
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) {L : ℕ} (positive : 0 < L)
    (enough : 3 ≤ Fintype.card I) (initial : Finset (I × V)) (cutWeight contactWeight : ℕ) :
    ∃ offset : I → Fin L, ∃ added : Finset (I × V),
      let cuts := shiftedRankCuts (fun i => (paths i).length) offset
      let pieces := packedPathPiece indexes cuts
      HitsSixStepRepeats paths pieces (·.fst)
        (liftOriginalIncidenceMask pieces (·.fst) (initial ∪ added)) ∧
      L^3*(cutWeight*cuts.card+contactWeight*added.card) ≤
        L^2*(cutWeight*(∑ i, if L < (paths i).length then (paths i).length-1 else 0)) +
          contactWeight*maskedSharedLegPhaseCharge paths L initial :=
  exists_shifted_masked_contacts_with_minimized_conditional_caps indexes ordered simple (@unique)
    free positive enough initial cutWeight contactWeight (conditionalSharedLegContactCharge paths)
    (fun cell phase patterns active roles events =>
      conditional_contact_active_phase_count_le_with_shared_leg paths enough cell phase patterns active roles events)

theorem regularization_list_frozen_full_seven_of_masked_shared_leg_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (budget : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+maskedSharedLegPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_weighted_repeat_phase_budget paths simple
    (@unique) free hn hp dense long initial (fun L => maskedSharedLegPhaseCharge paths L initial) ?_ budget
  dsimp only
  intro positive enough
  exact exists_shifted_masked_shared_leg_contacts_with_weighted_budget
    (originalPackedPathRanksOfUnique paths simple (@unique)) (fun _ _ => rfl)
    simple (@unique) free positive enough initial (62*(∑ i, (paths i).length)) (117*p)

theorem regularization_literal_frozen_full_seven_of_masked_shared_leg_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (initial : Finset (Fin p × Fin n))
    (budget : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+maskedSharedLegPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_masked_shared_leg_budget paths simple (@unique)
        free hn hp dense long initial budget

end OnlineReachabilityPreservers
