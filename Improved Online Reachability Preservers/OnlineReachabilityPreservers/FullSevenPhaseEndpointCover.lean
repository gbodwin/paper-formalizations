import OnlineReachabilityPreservers.FullSevenComparisonOrientation

/-! Certify the cutoff-seven orientation budget by covers of the closing
edges at each proposed phase. A partial cover leaves residual events to
be counted with their original shifts. -/

namespace OnlineReachabilityPreservers

open Finset

variable {I V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]

/-- The contact selected by a triangle's endpoint decision is precisely
that endpoint on the closing row. -/
private theorem pattern_oriented_pair_contact {paths : I → List V}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {L : ℕ} {initial : Finset (I × V)} {startSide : TriangleShiftPattern I V → Bool}
    {pair : I × I} {t : TriangleShiftPattern I V}
    (on : t ∈ patternOrientedPairShiftPatterns paths L initial startSide pair) :
    pairClosingContact paths pair = some (t.closing, if startSide t then t.x else t.y) := by
  classical
  obtain ⟨on, side⟩ := mem_filter.mp on
  obtain ⟨on, row, _, _, _⟩ := mem_filter.mp on
  obtain ⟨_, firstDifferent, lastDifferent, _, close, first, last⟩ := mem_filter.mp on
  split_ifs at side ⊢ with earlier
  · have contact := pairClosingContact_eq_of_shared (@unique) lastDifferent
      (mem_erasePieceIncidences.mp close.1).1 (mem_erasePieceIncidences.mp last.2.1).1
    have eq : pair = (t.closing,t.second) := Prod.ext row.symm side
    simpa only [eq] using contact
  · have contact := pairClosingContact_eq_of_shared (@unique) firstDifferent
      (mem_erasePieceIncidences.mp close.2.1).1 (mem_erasePieceIncidences.mp first.1).1
    have eq : pair = (t.closing,t.first) := Prod.ext row.symm side
    simpa only [eq] using contact

/-- A cover of eligible closing edges bounds the phase charge by its number of labels. -/
theorem patternOrientedRowMinimum_le_of_endpoint_cover {paths : I → List V}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {L : ℕ} (initial : Finset (I × V)) (i : I) (phase : Fin L)
    (cover : Finset V)
    (hits : ∀ t ∈ survivingTriangleShiftPatterns paths initial,
      t.closing = i → phase ∈ t.closingPhases paths L →
      (t.firstPhases paths L).Nonempty → (t.secondPhases paths L).Nonempty →
      t.x ∈ cover ∨ t.y ∈ cover) :
    patternOrientedRowMinimum paths initial i phase ≤ L^2 * cover.card := by
  classical
  let side (t : TriangleShiftPattern I V) := decide (t.x ∈ cover)
  refine (patternOrientedRowMinimum_le paths initial i phase side).trans ?_
  unfold patternOrientedRowCharge
  calc
    _ ≤ ∑ v : V, if v ∈ cover then L^2 else 0 := by
      apply sum_le_sum
      intro v _
      by_cases hv : v ∈ cover
      · rw [ite_eq_left hv]
        apply (min_le_left _ _).trans
        split <;> simp
      · rw [ite_eq_right hv]
        have noPhase : phase ∉ contactPhaseEnvelopeFor paths
            (fun pair => pairShiftEventPhases paths L
              (patternOrientedPairShiftPatterns paths L initial side pair)) (i, v) := by
          intro present
          obtain ⟨pair, group, phaseOn⟩ := mem_biUnion.mp present
          obtain ⟨t, on, close⟩ := mem_biUnion.mp phaseOn
          have contact := pattern_oriented_pair_contact (@unique) on
          have groupContact : pairClosingContact paths pair = some (i, v) :=
            (mem_filter.mp group).2
          have cell := Option.some.inj (groupContact.symm.trans contact)
          obtain ⟨survives, _⟩ := mem_filter.mp on
          obtain ⟨listed, _, _, first, last⟩ := mem_filter.mp survives
          have hit := hits t listed (congrArg Prod.fst cell).symm close first last
          apply hv
          change (i, v).2 ∈ cover
          rw [congrArg Prod.snd cell]
          unfold side
          split
          · simpa using ‹decide (t.x ∈ cover) = true›
          · exact hit.resolve_left (by simpa using ‹¬decide (t.x ∈ cover) = true›)
        unfold conditionalContactShiftCharge
        exact (min_le_left _ _).trans (by exact (ite_eq_right noPhase).le)
    _ = _ := by rw [← sum_filter]; simp [Nat.mul_comm]

/-- Independent endpoint covers on the closing rows and phases provide a total budget. -/
theorem patternPhaseContactCharge_le_of_endpoint_covers {paths : I → List V}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {L : ℕ} (initial : Finset (I × V)) (cover : I → Fin L → Finset V)
    (hits : ∀ i phase, ∀ t ∈ survivingTriangleShiftPatterns paths initial,
      t.closing = i → phase ∈ t.closingPhases paths L →
      (t.firstPhases paths L).Nonempty → (t.secondPhases paths L).Nonempty →
      t.x ∈ cover i phase ∨ t.y ∈ cover i phase) :
    patternPhaseContactCharge paths L initial ≤ L^2 * ∑ i, ∑ phase, (cover i phase).card := by
  classical
  unfold patternPhaseContactCharge
  simp only [mul_sum]
  exact sum_le_sum (fun i _ => sum_le_sum (fun phase _ =>
    patternOrientedRowMinimum_le_of_endpoint_cover (@unique) initial i phase
      (cover i phase) (hits i phase)))

local notation "Before" => SourceAudit.BeforeIn

/-- The sum of supplied cover sizes can be used directly in the frozen caps criterion. -/
theorem regularization_list_frozen_full_seven_of_phase_endpoint_covers {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → ∃ cover : Fin p → Fin L → Finset (Fin n),
        (∀ i phase, ∀ t ∈ survivingTriangleShiftPatterns paths initial,
          t.closing = i → phase ∈ t.closingPhases paths L →
          (t.firstPhases paths L).Nonempty → (t.secondPhases paths L).Nonempty →
          t.x ∈ cover i phase ∨ t.y ∈ cover i phase) ∧
        3*(L*initial.card+∑ i, ∑ phase, (cover i phase).card) ≤ L*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_full_seven_of_pattern_contact_budget paths simple (@unique)
    free hn hp dense long initial
  dsimp only [id]
  intro large
  obtain ⟨cover, hits, budget⟩ := span large
  have paid := patternPhaseContactCharge_le_of_endpoint_covers (@unique) initial cover hits
  refine Nat.mul_le_mul_left _ (Nat.add_le_add_left paid _) |>.trans ?_
  convert Nat.mul_le_mul_left ((4*(∑ i, (paths i).length)/p)^2) budget using 1 <;> ring

omit [Fintype V] in
private theorem conditional_contact_charge_congr_on_group {paths : I → List V}
    {L : ℕ} (a b : I × I → Finset (TriangleShiftPattern I V))
    (cell : I × V) (phase : Fin L)
    (same : ∀ pair ∈ contactsPairGroup paths cell, a pair = b pair) :
    conditionalContactShiftCharge paths a cell phase = conditionalContactShiftCharge paths b cell phase := by
  classical
  have envelope : contactPhaseEnvelopeFor paths (fun pair => pairShiftEventPhases paths L (a pair)) cell =
      contactPhaseEnvelopeFor paths (fun pair => pairShiftEventPhases paths L (b pair)) cell :=
    biUnion_congr rfl (fun pair on => congrArg (pairShiftEventPhases paths L) (same pair on))
  have costs : (∑ pair ∈ contactsPairGroup paths cell, conditionalPairShiftCharge paths (a pair) phase) =
      ∑ pair ∈ contactsPairGroup paths cell, conditionalPairShiftCharge paths (b pair) phase :=
    sum_congr rfl (fun pair on => by rw [same pair on])
  change min (if phase ∈ contactPhaseEnvelopeFor paths (fun pair => pairShiftEventPhases paths L (a pair)) cell
      then L^2 else 0) _ =
    min (if phase ∈ contactPhaseEnvelopeFor paths (fun pair => pairShiftEventPhases paths L (b pair)) cell
      then L^2 else 0) _
  rw [envelope, costs]

private theorem surviving_pattern_with_extra_closing_mask {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) {initial : Finset (I × V)}
    {t : TriangleShiftPattern I V} (on : t ∈ survivingTriangleShiftPatterns paths initial)
    {cover : Finset V} (notX : t.x ∉ cover) (notY : t.y ∉ cover) :
    t ∈ survivingTriangleShiftPatterns paths (initial ∪ ({t.closing} : Finset I).product cover) := by
  classical
  obtain ⟨_, firstDifferent, lastDifferent, legs, close, first, last⟩ := mem_filter.mp on
  have retain {r : I} {x y : V} (step : Before (erasePieceIncidences paths initial) r x y)
      (xOff : r ≠ t.closing ∨ x ∉ cover) (yOff : r ≠ t.closing ∨ y ∉ cover) :
      Before (erasePieceIncidences paths (initial ∪ ({t.closing} : Finset I).product cover)) r x y := by
    have survive {v : V} (old : (r, v) ∉ initial) (off : r ≠ t.closing ∨ v ∉ cover) :
        (r, v) ∉ initial ∪ ({t.closing} : Finset I).product cover := by
      intro member
      rcases mem_union.mp member with on | on
      · exact old on
      · obtain ⟨row, label⟩ := mem_product.mp on
        exact off.elim (fun different => different (mem_singleton.mp row)) (fun absent => absent label)
    obtain ⟨original, xOld, yOld⟩ := (before_erase_iff_surviving_endpoints (simple r)).mp step
    exact (before_erase_iff_surviving_endpoints (simple r)).mpr
      ⟨original, survive xOld xOff, survive yOld yOff⟩
  exact mem_filter.mpr ⟨mem_univ _, firstDifferent, lastDifferent, legs,
    retain close (.inr notX) (.inr notY),
    retain first (.inl firstDifferent.symm) (.inl firstDifferent.symm),
    retain last (.inl lastDifferent.symm) (.inl lastDifferent.symm)⟩

/-- Pay for the selected labels and charge the triangles with both endpoints left. -/
theorem patternOrientedRowMinimum_le_of_partial_endpoint_cover {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {L : ℕ} (initial : Finset (I × V)) (i : I) (phase : Fin L) (cover : Finset V) :
    patternOrientedRowMinimum paths initial i phase ≤ L^2 * cover.card +
      patternOrientedRowMinimum paths (initial ∪ ({i} : Finset I).product cover) i phase := by
  classical
  let remaining := initial ∪ ({i} : Finset I).product cover
  obtain ⟨residualSide, minimal⟩ := exists_patternOrientedRowMinimum paths remaining i phase
  let side (t : TriangleShiftPattern I V) : Bool :=
    if t.x ∈ cover then true else if t.y ∈ cover then false else residualSide t
  refine (patternOrientedRowMinimum_le paths initial i phase side).trans ?_
  unfold patternOrientedRowCharge
  calc
    _ ≤ ∑ v : V, ((if v ∈ cover then L^2 else 0) +
        conditionalContactShiftCharge paths (patternOrientedPairShiftPatterns paths L remaining residualSide)
          (i, v) phase) := by
      apply sum_le_sum
      intro v _
      by_cases hv : v ∈ cover
      · rw [ite_eq_left hv]
        refine le_trans (min_le_left _ _) ?_
        split <;> omega
      · rw [ite_eq_right hv, zero_add]
        apply le_of_eq
        apply conditional_contact_charge_congr_on_group
        intro pair group
        have groupContact : pairClosingContact paths pair = some (i, v) := (mem_filter.mp group).2
        have row := pairClosingContact_fst groupContact
        ext t
        constructor
        · intro on
          obtain ⟨present, direction⟩ := mem_filter.mp on
          obtain ⟨triangle, closing, fits⟩ := mem_filter.mp present
          have iEq := closing.trans row
          have contact := pattern_oriented_pair_contact (@unique) on
          have selected : v = if side t then t.x else t.y := congrArg Prod.snd
            (Option.some.inj (groupContact.symm.trans contact))
          have notX : t.x ∉ cover := by
            intro onX
            have : v = t.x := by simpa [side, onX] using selected
            exact hv (this.symm ▸ onX)
          have notY : t.y ∉ cover := by
            intro onY
            have : v = t.y := by simpa [side, notX, onY] using selected
            exact hv (this.symm ▸ onY)
          have survives := surviving_pattern_with_extra_closing_mask simple triangle notX notY
          rw [iEq] at survives
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨survives, closing, fits⟩, ?_⟩
          simpa [side, notX, notY] using direction
        · intro on
          obtain ⟨present, direction⟩ := mem_filter.mp on
          obtain ⟨triangle, closing, _, _, _⟩ := mem_filter.mp present
          obtain ⟨_, _, _, _, step, _, _⟩ := mem_filter.mp triangle
          have iEq := closing.trans row
          have off {w : V} (keep : (t.closing,w) ∉ remaining) : w ∉ cover := by
            intro onW
            exact keep (mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr iEq, onW⟩))
          have notX := off (mem_erasePieceIncidences.mp step.1).2
          have notY := off (mem_erasePieceIncidences.mp step.2.1).2
          refine mem_filter.mpr ⟨survivingPairShiftPatterns_subset_of_mask_subset simple L
            subset_union_left pair present, ?_⟩
          simpa [side, notX, notY] using direction
    _ = _ := by
      rw [sum_add_distrib, ← patternOrientedRowCharge, minimal, ← sum_filter]
      simp [remaining, Nat.mul_comm]

/-- A phase-specific purchase can be combined with a residual orientation bound. -/
theorem patternPhaseContactCharge_le_of_partial_endpoint_covers {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {L : ℕ} (initial : Finset (I × V)) (cover : I → Fin L → Finset V) :
    patternPhaseContactCharge paths L initial ≤ L^2 * (∑ i, ∑ phase, (cover i phase).card) +
      ∑ i, ∑ phase, patternOrientedRowMinimum paths
        (initial ∪ ({i} : Finset I).product (cover i phase)) i phase := by
  classical
  unfold patternPhaseContactCharge
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum (fun i _ => sum_le_sum (fun phase _ =>
    patternOrientedRowMinimum_le_of_partial_endpoint_cover simple (@unique) initial i phase
      (cover i phase)))

end OnlineReachabilityPreservers
