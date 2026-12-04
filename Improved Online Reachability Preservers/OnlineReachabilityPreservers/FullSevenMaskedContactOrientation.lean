import OnlineReachabilityPreservers.FullSevenMaskedExtensionPhases
import OnlineReachabilityPreservers.FullSevenPhaseEndpointCover

/-! Weight each surviving triangle's possible endpoint repairs using
the actual extension phases and the two independent leg phases. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]

noncomputable def maskedOrientedPairPatterns (paths : I → List V) {L : ℕ}
    (initial : Finset (I × V)) (phase : Fin L) (early : TriangleShiftPattern I V → Bool)
    (pair : I × I) : Finset (TriangleShiftPattern I V) := by
  classical
  exact (patternOrientedPairShiftPatterns paths L initial early pair).filter
    fun t => phase ∈ t.maskedExtendedClosingPhases paths initial L

noncomputable def maskedOrientedRowCharge (paths : I → List V) {L : ℕ}
    (initial : Finset (I × V)) (i : I) (phase : Fin L)
    (early : TriangleShiftPattern I V → Bool) : ℕ :=
  ∑ v : V, conditionalContactShiftCharge paths
    (maskedOrientedPairPatterns paths initial phase early) (i,v) phase

noncomputable def maskedOrientedRowMinimum (paths : I → List V) {L : ℕ}
    (initial : Finset (I × V)) (i : I) (phase : Fin L) : ℕ := by
  classical
  let costs := (univ : Finset (TriangleShiftPattern I V → Bool)).image
    (maskedOrientedRowCharge paths initial i phase)
  exact costs.min' ⟨_,mem_image.mpr ⟨fun _ => false,mem_univ _,rfl⟩⟩

theorem exists_maskedOrientedRowMinimum (paths : I → List V) {L : ℕ}
    (initial : Finset (I × V)) (i : I) (phase : Fin L) :
    ∃ early, maskedOrientedRowCharge paths initial i phase early =
      maskedOrientedRowMinimum paths initial i phase := by
  classical
  unfold maskedOrientedRowMinimum
  exact (mem_image.mp (min'_mem _ _)).imp (fun _ h => h.2)

theorem maskedOrientedRowMinimum_le (paths : I → List V) {L : ℕ}
    (initial : Finset (I × V)) (i : I) (phase : Fin L) (early : TriangleShiftPattern I V → Bool) :
    maskedOrientedRowMinimum paths initial i phase ≤ maskedOrientedRowCharge paths initial i phase early := by
  classical
  unfold maskedOrientedRowMinimum
  exact min'_le _ _ (mem_image.mpr ⟨early,mem_univ _,rfl⟩)

noncomputable def maskedPatternPhaseContactCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) : ℕ :=
  ∑ i, ∑ phase : Fin L, maskedOrientedRowMinimum paths initial i phase

private noncomputable def maskedOrientedActivePairs (paths : I → List V) {L : ℕ}
    (initial : Finset (I × V)) (early : I → Fin L → TriangleShiftPattern I V → Bool)
    (offset : I → Fin L) : Finset (I × I) := by
  classical
  exact univ.filter fun pair =>
    ∃ t ∈ maskedOrientedPairPatterns paths initial (offset pair.1) (early pair.1 (offset pair.1)) pair,
      offset t.closing ∈ t.closingPhases paths L ∧
      offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L

private theorem masked_oriented_active_cells_hit_repeats {paths : I → List V}
    (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) {L : ℕ} (positive : 0 < L)
    (offset : I → Fin L) (initial : Finset (I × V))
    (early : I → Fin L → TriangleShiftPattern I V → Bool) :
    let cuts := shiftedRankCuts (fun i => (paths i).length) offset
    let pieces := packedPathPiece indexes cuts
    let added := activeClosingContactCells paths (maskedOrientedActivePairs paths initial early offset)
    HitsSixStepRepeats paths pieces (·.fst)
      (liftOriginalIncidenceMask pieces (·.fst) (initial ∪ added)) := by
  classical
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  let contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes ordered cuts
  refine hitsSixStepRepeats_of_cover_masked_extended_split_triangles contiguous simple (@unique)
    free initial (activeClosingContactCells paths (maskedOrientedActivePairs paths initial early offset)) ?_
  intro tri extensions
  by_cases prior : Disjoint tri.originalIncidences initial
  · let survivor := tri.retain_of_disjoint_mask contiguous simple initial prior
    let t := tri.shiftPattern
    obtain ⟨on, cross, first, last⟩ := mem_filter.mp
      (survivor.to_active_shift_pattern indexes ordered simple positive offset initial)
    have close := tri.mem_maskedExtendedClosingPhases_of_extensions indexes ordered simple positive
      offset initial extensions
    let side := early t.closing (offset t.closing)
    let row := if side t then t.second else t.first
    let endpoint := if side t then t.x else t.y
    have carried : t.first = row ∨ t.second = row := by
      unfold row
      split_ifs <;> simp
    have base : t ∈ survivingPairShiftPatterns paths L initial (t.closing,row) :=
      mem_filter.mpr ⟨on,rfl,carried,⟨_,first⟩,⟨_,last⟩⟩
    have marked : t ∈ patternOrientedPairShiftPatterns paths L initial side (t.closing,row) :=
      mem_filter.mpr ⟨base,rfl⟩
    have used : (t.closing,row) ∈ maskedOrientedActivePairs paths initial early offset :=
      mem_filter.mpr ⟨mem_univ _, t, mem_filter.mpr ⟨marked,close⟩, cross, first,last⟩
    have contact := pattern_oriented_pair_contact (@unique) marked
    refine ⟨(t.closing,endpoint), mem_inter.mpr ⟨?_, mem_union_right _ ?_⟩⟩
    · unfold endpoint
      split_ifs <;> simp [t, SplitCyclicTriangle.shiftPattern,
        SplitCyclicTriangle.originalIncidences, tri.sameClosingRow]
    · exact mem_filter.mpr ⟨mem_univ _, _, used, contact⟩
  · obtain ⟨cell, on⟩ := not_disjoint_iff_nonempty_inter.mp prior
    exact ⟨cell, mem_inter.mpr ⟨(mem_inter.mp on).1, mem_union_left _ (mem_inter.mp on).2⟩⟩

/-- Average the chosen masked contacts with any sound conditional counts. -/
theorem exists_shifted_masked_pattern_contacts_of_conditional_caps
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) {L : ℕ} (positive : 0 < L)
    (enough : 3 ≤ Fintype.card I) (initial : Finset (I × V))
    (cutWeight contactWeight : ℕ)
    (early : I → Fin L → TriangleShiftPattern I V → Bool)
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
          contactWeight*(∑ i, ∑ phase : Fin L, ∑ v : V,
            contactCap (maskedOrientedPairPatterns paths initial phase (early i phase)) (i,v) phase) := by
  classical
  let active := maskedOrientedActivePairs paths initial early
  let patterns (i : I) (phase : Fin L) := maskedOrientedPairPatterns paths initial phase (early i phase)
  let cap (cell : I × V) (phase : Fin L) := contactCap (patterns cell.1 phase) cell phase
  have paid : (∑ cell : I × V, ∑ phase, cap cell phase) =
      ∑ i, ∑ phase : Fin L, ∑ v : V, contactCap (patterns i phase) (i,v) phase := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    exact sum_comm
  have bound (cell : I × V) (phase : Fin L) :=
    capSound cell phase (patterns cell.1 phase) active
      (fun pair t on => by
        have original := (mem_filter.mp (mem_filter.mp on).1).1
        obtain ⟨triangle, row, leg, _, _⟩ := mem_filter.mp original
        have distinct := (mem_filter.mp triangle).2
        exact ⟨row, distinct.1, distinct.2.1, distinct.2.2.1, leg⟩)
      (fun offset fixed pair assigned inside => by
        have row := pairClosingContact_fst (mem_filter.mp assigned).2
        obtain ⟨_, t, on, phases⟩ := mem_filter.mp inside
        refine ⟨t, ?_, phases⟩
        simpa only [patterns, row, fixed] using on)
  obtain ⟨offset, score⟩ := exists_shifted_offsets_with_conditional_caps positive enough
    (fun i => (paths i).length) cutWeight contactWeight
    (fun offset => activeClosingContactCells paths (active offset)) Prod.fst cap bound
  exact ⟨offset, activeClosingContactCells paths (active offset),
    masked_oriented_active_cells_hit_repeats indexes ordered simple (@unique) free positive offset initial early,
    score.trans_eq (congrArg (fun n => _ + contactWeight*n) paid)⟩

theorem exists_shifted_masked_pattern_contacts_with_weighted_budget
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) {L : ℕ} (positive : 0 < L)
    (enough : 3 ≤ Fintype.card I) (initial : Finset (I × V))
    (cutWeight contactWeight : ℕ) :
    ∃ offset : I → Fin L, ∃ added : Finset (I × V),
      let cuts := shiftedRankCuts (fun i => (paths i).length) offset
      let pieces := packedPathPiece indexes cuts
      HitsSixStepRepeats paths pieces (·.fst)
        (liftOriginalIncidenceMask pieces (·.fst) (initial ∪ added)) ∧
      L^3*(cutWeight*cuts.card+contactWeight*added.card) ≤
        L^2*(cutWeight*(∑ i, if L < (paths i).length then (paths i).length-1 else 0)) +
          contactWeight*maskedPatternPhaseContactCharge paths L initial := by
  classical
  choose early optimal using fun i (phase : Fin L) => exists_maskedOrientedRowMinimum paths initial i phase
  obtain ⟨offset, added, hits, paid⟩ := exists_shifted_masked_pattern_contacts_of_conditional_caps
    indexes ordered simple (@unique) free positive enough initial cutWeight contactWeight early
    (conditionalContactShiftCharge paths)
    (fun cell phase patterns active roles events =>
      conditional_contact_active_phase_count_le paths enough cell phase patterns active
        (fun pair t on => let h := roles pair t on; ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩) events)
  have same : (∑ i, ∑ phase : Fin L, ∑ v : V, conditionalContactShiftCharge paths
        (maskedOrientedPairPatterns paths initial phase (early i phase)) (i,v) phase) =
      maskedPatternPhaseContactCharge paths L initial := by
    unfold maskedPatternPhaseContactCharge
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun phase _ => optimal i phase))
  exact ⟨offset, added, hits, paid.trans_eq (congrArg (fun k => _ + contactWeight*k) same)⟩

omit [LinearOrder I] [Fintype I] [Fintype V] in
private theorem conditional_pair_shift_charge_mono (paths : I → List V) {L : ℕ}
    (phase : Fin L) {small large : Finset (TriangleShiftPattern I V)} (sub : small ⊆ large) :
    conditionalPairShiftCharge paths small phase ≤ conditionalPairShiftCharge paths large phase := by
  classical
  unfold conditionalPairShiftCharge
  apply min_le_min
  · by_cases inside : phase ∈ pairShiftEventPhases paths L small
    · obtain ⟨t,on,allowed⟩ := mem_biUnion.mp inside
      have insideLarge : phase ∈ pairShiftEventPhases paths L large :=
        mem_biUnion.mpr ⟨t,sub on,allowed⟩
      rw [ite_eq_left inside, ite_eq_left insideLarge]
    · simp [inside]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro t on
      obtain ⟨listed, fit⟩ := mem_filter.mp on
      exact mem_filter.mpr ⟨sub listed,fit⟩
    · exact fun _ _ _ => Nat.zero_le _

omit [Fintype V] in
private theorem conditional_contact_shift_charge_mono (paths : I → List V) {L : ℕ}
    (cell : I × V) (phase : Fin L)
    {small large : I × I → Finset (TriangleShiftPattern I V)}
    (sub : ∀ pair ∈ contactsPairGroup paths cell, small pair ⊆ large pair) :
    conditionalContactShiftCharge paths small cell phase ≤ conditionalContactShiftCharge paths large cell phase := by
  classical
  change min (if phase ∈ contactPhaseEnvelopeFor paths (fun pair => pairShiftEventPhases paths L (small pair)) cell
      then L^2 else 0) _ ≤
    min (if phase ∈ contactPhaseEnvelopeFor paths (fun pair => pairShiftEventPhases paths L (large pair)) cell
      then L^2 else 0) _
  apply min_le_min
  · by_cases inside : phase ∈ contactPhaseEnvelopeFor paths (fun pair => pairShiftEventPhases paths L (small pair)) cell
    · obtain ⟨pair,assigned,allowed⟩ := mem_biUnion.mp inside
      obtain ⟨t,listed,close⟩ := mem_biUnion.mp allowed
      have largeInside : phase ∈ contactPhaseEnvelopeFor paths
          (fun pair => pairShiftEventPhases paths L (large pair)) cell :=
        mem_biUnion.mpr ⟨pair,assigned,mem_biUnion.mpr ⟨t,sub pair assigned listed,close⟩⟩
      rw [ite_eq_left inside, ite_eq_left largeInside]
    · simp [inside]
  · exact sum_le_sum (fun pair assigned => conditional_pair_shift_charge_mono paths phase (sub pair assigned))

/-- Filtering the closing phases can only decrease the earlier orientation budget. -/
theorem maskedPatternPhaseContactCharge_le_pattern (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) :
    maskedPatternPhaseContactCharge paths L initial ≤ patternPhaseContactCharge paths L initial := by
  classical
  unfold maskedPatternPhaseContactCharge patternPhaseContactCharge
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro phase _
  obtain ⟨early, minimum⟩ := exists_patternOrientedRowMinimum paths initial i phase
  refine (maskedOrientedRowMinimum_le paths initial i phase early).trans ?_
  rw [← minimum]
  apply sum_le_sum
  intro v _
  exact conditional_contact_shift_charge_mono paths (i,v) phase (fun _ _ => filter_subset _ _)

private theorem sum_conditional_contacts_le_of_supported_labels {paths : I → List V} {L : ℕ}
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (i : I) (phase : Fin L)
    (labels : Finset V)
    (supported : ∀ v, ∀ pair ∈ contactsPairGroup paths (i,v), ∀ t ∈ patterns pair,
      phase ∈ t.closingPhases paths L → v ∈ labels) :
    (∑ v : V, conditionalContactShiftCharge paths patterns (i,v) phase) ≤ L^2 * labels.card := by
  classical
  calc
    _ ≤ ∑ v : V, if v ∈ labels then L^2 else 0 := by
      apply sum_le_sum
      intro v _
      by_cases hv : v ∈ labels
      · rw [ite_eq_left hv]
        exact (min_le_left _ _).trans (by split <;> simp)
      · rw [ite_eq_right hv]
        have noPhase : phase ∉ contactPhaseEnvelopeFor paths
            (fun pair => pairShiftEventPhases paths L (patterns pair)) (i,v) := by
          intro present
          obtain ⟨pair, group, phaseOn⟩ := mem_biUnion.mp present
          obtain ⟨t, on, close⟩ := mem_biUnion.mp phaseOn
          exact hv (supported v pair group t on close)
        exact (min_le_left _ _).trans (by exact (ite_eq_right noPhase).le)
    _ = _ := by rw [← sum_filter]; simp [Nat.mul_comm]

theorem maskedPatternPhaseContactCharge_le_of_endpoint_covers {paths : I → List V}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {L : ℕ} (initial : Finset (I × V)) (cover : I → Fin L → Finset V)
    (hits : CoversMaskedExtendedClosingPhases paths initial cover) :
    maskedPatternPhaseContactCharge paths L initial ≤ L^2 * ∑ i, ∑ phase, (cover i phase).card := by
  classical
  unfold maskedPatternPhaseContactCharge
  simp only [mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro phase _
  let early (t : TriangleShiftPattern I V) : Bool := decide (t.x ∈ cover i phase)
  refine (maskedOrientedRowMinimum_le paths initial i phase early).trans ?_
  apply sum_conditional_contacts_le_of_supported_labels
  intro v pair group t entry _
  obtain ⟨on,allowed⟩ := mem_filter.mp entry
  have contact := pattern_oriented_pair_contact (@unique) on
  have groupContact : pairClosingContact paths pair = some (i,v) := (mem_filter.mp group).2
  have cell := Option.some.inj (groupContact.symm.trans contact)
  obtain ⟨survives, _⟩ := mem_filter.mp on
  obtain ⟨listed, _, _, first, last⟩ := mem_filter.mp survives
  have h := hits t listed phase allowed first last
  have rowEq : t.closing = i := (congrArg Prod.fst cell).symm
  rw [rowEq] at h
  change (i,v).2 ∈ cover i phase
  rw [congrArg Prod.snd cell]
  unfold early
  split
  · simpa using ‹decide (t.x ∈ cover i phase) = true›
  · exact h.resolve_left (by simpa using ‹¬decide (t.x ∈ cover i phase) = true›)

theorem regularization_list_frozen_full_seven_of_masked_pattern_contact_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (budget : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+maskedPatternPhaseContactCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_weighted_repeat_phase_budget paths simple
    (@unique) free hn hp dense long initial (fun L => maskedPatternPhaseContactCharge paths L initial) ?_ budget
  dsimp only
  intro positive enough
  exact exists_shifted_masked_pattern_contacts_with_weighted_budget
    (originalPackedPathRanksOfUnique paths simple (@unique)) (fun _ _ => rfl)
    simple (@unique) free positive enough initial (62*(∑ i, (paths i).length)) (117*p)

theorem regularization_literal_frozen_full_seven_of_masked_pattern_contact_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (initial : Finset (Fin p × Fin n))
    (budget : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+maskedPatternPhaseContactCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_masked_pattern_contact_budget paths simple (@unique)
        free hn hp dense long initial budget

end OnlineReachabilityPreservers
