import OnlineReachabilityPreservers.FullSevenContactPhaseRepair

/-! Erase the contacts actually reached by shifted cuts and count
each contact only once, across all ordered pairs it can serve. -/

namespace OnlineReachabilityPreservers

open Finset

/-- Bound the number of assignments activating any item in one group by
both a shared single-row phase set and the sum of its item bounds. -/
theorem shifted_group_active_phase_count_le {I A : Type*} [DecidableEq I] [Fintype I]
    [DecidableEq A] {L : ℕ} (enough : 3 ≤ Fintype.card I)
    (row : I) (envelope : Finset (Fin L)) (group : Finset A)
    (active : (I → Fin L) → Finset A) (cap : A → ℕ)
    (covered : ∀ offset : I → Fin L, ∀ a ∈ group, a ∈ active offset → offset row ∈ envelope)
    (bounds : ∀ a ∈ group, ((univ : Finset (I → Fin L)).filter (fun offset => a ∈ active offset)).card ≤
      L^(Fintype.card I-3)*cap a) :
    (by classical exact ((univ : Finset (I → Fin L)).filter (fun offset => ∃ a ∈ group, a ∈ active offset)).card) ≤
      L^(Fintype.card I-3) * min (L^2*envelope.card) (∑ a ∈ group, cap a) := by
  classical
  let phasesOn (a : A) := (univ : Finset (I → Fin L)).filter fun offset => a ∈ active offset
  let any := group.biUnion phasesOn
  have anyEq : any = (univ : Finset (I → Fin L)).filter (fun offset => ∃ a ∈ group, a ∈ active offset) := by
    ext offset
    simp [any, phasesOn]
  have contained : any ⊆ (univ : Finset (I → Fin L)).filter (fun offset => offset row ∈ envelope) := by
    intro offset on
    obtain ⟨a, assigned, present⟩ := mem_biUnion.mp on
    exact mem_filter.mpr ⟨mem_univ _, covered offset a assigned (mem_filter.mp present).2⟩
  have factor : L^(Fintype.card I-1) = L^(Fintype.card I-3)*L^2 := by
    rw [← pow_add]; congr 1; omega
  rw [← anyEq]
  have byEnvelope : any.card ≤ L^(Fintype.card I-3)*(L^2*envelope.card) := by
    calc
      _ ≤ ((univ : Finset (I → Fin L)).filter (fun offset => offset row ∈ envelope)).card :=
        card_le_card contained
      _ = _ := by rw [shifted_offsets_single_row_card, factor, Nat.mul_assoc]
  have byItems : any.card ≤ L^(Fintype.card I-3)*(∑ a ∈ group, cap a) := by
    calc
      _ ≤ ∑ a ∈ group, (phasesOn a).card := card_biUnion_le
      _ ≤ _ := by rw [mul_sum]; exact sum_le_sum (fun a present => bounds a present)
  rcases le_total (L^2*envelope.card) (∑ a ∈ group, cap a) with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

open scoped Sigma.Lex

variable {I V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]

omit [LinearOrder I] [Fintype I] [Fintype V] in
theorem pairClosingContact_fst {paths : I → List V} {pair : I × I} {cell : I × V}
    (assigned : pairClosingContact paths pair = some cell) : pair.1 = cell.1 := by
  classical
  unfold pairClosingContact at assigned
  split_ifs at assigned
  exact congrArg Prod.fst (Option.some.inj assigned)

noncomputable def activeClosingContactCells (paths : I → List V)
    (active : Finset (I × I)) : Finset (I × V) := by
  classical
  exact univ.filter fun cell => ∃ pair ∈ active, pairClosingContact paths pair = some cell

noncomputable def contactsPairGroup (paths : I → List V) (cell : I × V) : Finset (I × I) :=
  univ.filter fun pair => pairClosingContact paths pair = some cell

/-- The possible phases of a closing row for one family of triangle events. -/
noncomputable def pairShiftEventPhases (paths : I → List V) (L : ℕ)
    (patterns : Finset (TriangleShiftPattern I V)) : Finset (Fin L) :=
  patterns.biUnion fun t => t.closingPhases paths L

/-- Pay by a closing-row phase count or by the sum of the joint event counts. -/
noncomputable def pairShiftEventCharge (paths : I → List V) (L : ℕ)
    (patterns : Finset (TriangleShiftPattern I V)) : ℕ :=
  min (L^2*(pairShiftEventPhases paths L patterns).card)
    (∑ t ∈ patterns, (t.closingPhases paths L).card*(t.firstPhases paths L).card*(t.secondPhases paths L).card)

noncomputable def contactPhaseEnvelopeFor (paths : I → List V) {L : ℕ}
    (phases : I × I → Finset (Fin L)) (cell : I × V) : Finset (Fin L) :=
  (contactsPairGroup paths cell).biUnion phases

/-- Cap a contact's charge by its phase union and the sum of its pair caps. -/
noncomputable def contactPhaseCostFor (paths : I → List V) {L : ℕ}
    (phases : I × I → Finset (Fin L)) (cap : I × I → ℕ) (cell : I × V) : ℕ :=
  min (L^2*(contactPhaseEnvelopeFor paths phases cell).card)
    (∑ pair ∈ contactsPairGroup paths cell, cap pair)

/-- Sum the caps for original closing contacts across all rows. -/
noncomputable def contactPhaseChargeFor (paths : I → List V) {L : ℕ}
    (phases : I × I → Finset (Fin L)) (cap : I × I → ℕ) : ℕ :=
  ∑ cell : I × V, contactPhaseCostFor paths phases cap cell

omit [LinearOrder I] [Fintype I] [Fintype V] in
theorem pairShiftEventPhases_mono (paths : I → List V) (L : ℕ)
    {narrow wide : Finset (TriangleShiftPattern I V)} (subset : narrow ⊆ wide) :
    pairShiftEventPhases paths L narrow ⊆ pairShiftEventPhases paths L wide := by
  intro offset on
  obtain ⟨t, member, phase⟩ := mem_biUnion.mp on
  exact mem_biUnion.mpr ⟨t,subset member,phase⟩

omit [LinearOrder I] [Fintype I] [Fintype V] in
theorem pairShiftEventCharge_mono (paths : I → List V) (L : ℕ)
    {narrow wide : Finset (TriangleShiftPattern I V)} (subset : narrow ⊆ wide) :
    pairShiftEventCharge paths L narrow ≤ pairShiftEventCharge paths L wide := by
  classical
  unfold pairShiftEventCharge
  exact min_le_min (Nat.mul_le_mul_left _ (card_le_card (pairShiftEventPhases_mono paths L subset)))
    (sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _))

omit [Fintype V] in
theorem contactPhaseCostFor_congr_row (paths : I → List V) {L : ℕ}
    {left right : I × I → Finset (Fin L)} {costLeft costRight : I × I → ℕ}
    (cell : I × V)
    (phases : ∀ pair, pair.1 = cell.1 → left pair = right pair)
    (caps : ∀ pair, pair.1 = cell.1 → costLeft pair = costRight pair) :
    contactPhaseCostFor paths left costLeft cell = contactPhaseCostFor paths right costRight cell := by
  classical
  let group := contactsPairGroup paths cell
  have envelope : group.biUnion left = group.biUnion right :=
    biUnion_congr rfl (fun pair on => phases pair (pairClosingContact_fst (mem_filter.mp on).2))
  have charge : ∑ pair ∈ group, costLeft pair = ∑ pair ∈ group, costRight pair :=
    sum_congr rfl (fun pair on => caps pair (pairClosingContact_fst (mem_filter.mp on).2))
  change min (L^2*(group.biUnion left).card) (∑ pair ∈ group, costLeft pair) =
    min (L^2*(group.biUnion right).card) (∑ pair ∈ group, costRight pair)
  rw [envelope, charge]

omit [Fintype V] in
theorem contactPhaseCostFor_mono (paths : I → List V) {L : ℕ}
    {left right : I × I → Finset (Fin L)} {costLeft costRight : I × I → ℕ}
    (phases : ∀ pair, left pair ⊆ right pair) (caps : ∀ pair, costLeft pair ≤ costRight pair)
    (cell : I × V) :
    contactPhaseCostFor paths left costLeft cell ≤ contactPhaseCostFor paths right costRight cell := by
  classical
  let group := contactsPairGroup paths cell
  change min (L^2*(group.biUnion left).card) (∑ pair ∈ group, costLeft pair) ≤
    min (L^2*(group.biUnion right).card) (∑ pair ∈ group, costRight pair)
  have envelope : group.biUnion left ⊆ group.biUnion right := by
    intro offset on
    obtain ⟨pair, present, allowed⟩ := mem_biUnion.mp on
    exact mem_biUnion.mpr ⟨pair,present,phases pair allowed⟩
  exact min_le_min (Nat.mul_le_mul_left _ (card_le_card envelope)) (sum_le_sum (fun pair _ => caps pair))

/-- For each contact, cap the chance of any of its ordered pairs
appearing by the union of their allowed closing phases. -/
noncomputable def activeContactJointPhaseCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) : ℕ :=
  contactPhaseChargeFor paths (survivingPairClosingPhases paths L initial)
    (survivingPairJointPhaseCost paths L initial)

/-- The phase cap for a realized contact is bounded by the charge
for choosing its deletion in advance. -/
theorem activeContactJointPhaseCharge_le_capped (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) :
    activeContactJointPhaseCharge paths L initial ≤ contactCappedJointPhaseCharge paths L initial := by
  unfold activeContactJointPhaseCharge contactPhaseChargeFor contactPhaseCostFor contactCappedJointPhaseCharge
  apply sum_le_sum
  intro cell _
  have width : (contactPhaseEnvelopeFor paths (survivingPairClosingPhases paths L initial) cell).card ≤ L :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  refine min_le_min ?_ le_rfl
  calc
    _ ≤ L^2*L := Nat.mul_le_mul_left _ width
    _ = _ := by ring

theorem exists_shifted_offsets_with_contact_bounds {paths : I → List V} {L : ℕ}
    (positive : 0 < L) (enough : 3 ≤ Fintype.card I)
    (phases : I × I → Finset (Fin L)) (cap : I × I → ℕ)
    (active : (I → Fin L) → Finset (I × I)) (cutWeight contactWeight : ℕ)
    (covered : ∀ offset pair, pair ∈ active offset →
      offset pair.1 ∈ phases pair)
    (bounds : ∀ pair, ((univ : Finset (I → Fin L)).filter (fun offset => pair ∈ active offset)).card ≤
      L^(Fintype.card I-3)*cap pair) :
    ∃ offset : I → Fin L,
      L^3*(cutWeight*(shiftedRankCuts (fun i => (paths i).length) offset).card+
        contactWeight*(activeClosingContactCells paths (active offset)).card) ≤
      L^2*(cutWeight*(∑ i, if L < (paths i).length then (paths i).length-1 else 0)) +
        contactWeight*contactPhaseChargeFor paths phases cap := by
  classical
  apply exists_shifted_offsets_with_pair_count_caps positive enough (fun i => (paths i).length)
    cutWeight contactWeight (fun offset => activeClosingContactCells paths (active offset))
  intro cell
  refine (card_le_card ?_).trans (shifted_group_active_phase_count_le enough cell.1
    (contactPhaseEnvelopeFor paths phases cell) (contactsPairGroup paths cell) active
    cap ?_ (fun pair _ => bounds pair))
  · intro offset on
    obtain ⟨_, present⟩ := mem_filter.mp on
    obtain ⟨_, pair, inside, assigned⟩ := mem_filter.mp present
    exact mem_filter.mpr ⟨mem_univ _, pair, mem_filter.mpr ⟨mem_univ _, assigned⟩, inside⟩
  · intro offset pair inGroup inside
    have row := pairClosingContact_fst (mem_filter.mp inGroup).2
    exact mem_biUnion.mpr ⟨pair,inGroup,row ▸ covered offset pair inside⟩

theorem exists_shifted_offsets_with_closing_contact_budget {paths : I → List V} {L : ℕ}
    (positive : 0 < L) (enough : 3 ≤ Fintype.card I) (initial : Finset (I × V))
    (active : (I → Fin L) → Finset (I × I)) (cutWeight contactWeight : ℕ)
    (covered : ∀ offset pair, pair ∈ active offset →
      offset pair.1 ∈ survivingPairClosingPhases paths L initial pair)
    (bounds : ∀ pair, ((univ : Finset (I → Fin L)).filter (fun offset => pair ∈ active offset)).card ≤
      L^(Fintype.card I-3)*survivingPairJointPhaseCost paths L initial pair) :
    ∃ offset : I → Fin L,
      L^3*(cutWeight*(shiftedRankCuts (fun i => (paths i).length) offset).card+
        contactWeight*(activeClosingContactCells paths (active offset)).card) ≤
      L^2*(cutWeight*(∑ i, if L < (paths i).length then (paths i).length-1 else 0)) +
        contactWeight*activeContactJointPhaseCharge paths L initial :=
  exists_shifted_offsets_with_contact_bounds positive enough (survivingPairClosingPhases paths L initial)
    (survivingPairJointPhaseCost paths L initial) active cutWeight contactWeight covered bounds

local notation "Before" => SourceAudit.BeforeIn

variable {J : Type*} [Fintype J]

omit [LinearOrder I] [Fintype I] [Fintype V] in
theorem pairClosingContact_eq_of_shared {paths : I → List V}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y) {i j : I} {x : V}
    (different : i ≠ j) (first : x ∈ paths i) (last : x ∈ paths j) :
    pairClosingContact paths (i,j) = some (i,x) := by
  classical
  have common : ∃ v, v ∈ paths i ∧ v ∈ paths j := ⟨x, first, last⟩
  have chosen := Classical.choose_spec common
  rw [pairClosingContact, dite_eq_left common]
  exact congrArg (fun v => some (i,v)) (unique different chosen.1 chosen.2 first last)

/-- Erase the closing contact cells of the surviving split triangles. -/
theorem active_closing_contact_cells_cover_split_triangles
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y) (initial : Finset (I × V)) :
    let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces parent initial)
    let active := splitCyclicTriangleRowPairs paths kept parent
    ∀ tri : SplitCyclicTriangle paths pieces parent,
      (tri.originalIncidences ∩ (initial ∪ activeClosingContactCells paths active)).Nonempty := by
  classical
  dsimp only
  intro tri
  by_cases prior : Disjoint tri.originalIncidences initial
  · let survivor := tri.retain_of_disjoint_mask contiguous simple initial prior
    obtain ⟨closing, first, _⟩ := survivor.comparisons_in_erased_original contiguous simple initial
    have contact := pairClosingContact_eq_of_shared (@unique) survivor.firstDifferent
      (mem_erasePieceIncidences.mp closing.2.1).1 (mem_erasePieceIncidences.mp first.1).1
    have onPair : (parent tri.closingEndPiece, parent tri.firstPiece) ∈
        splitCyclicTriangleRowPairs paths (erasePieceIncidences pieces (liftOriginalIncidenceMask pieces parent initial)) parent :=
      mem_filter.mpr ⟨mem_univ _, survivor, rfl, Or.inl rfl⟩
    refine ⟨(parent tri.closingEndPiece, tri.y), mem_inter.mpr ⟨?_, ?_⟩⟩
    · simp [SplitCyclicTriangle.originalIncidences]
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, _, onPair, contact⟩)
  · obtain ⟨cell, on⟩ := not_disjoint_iff_nonempty_inter.mp prior
    exact ⟨cell, mem_inter.mpr ⟨(mem_inter.mp on).1, mem_union_left _ (mem_inter.mp on).2⟩⟩

private noncomputable def shiftedResidualPairs (paths : I → List V) (indexes : PackedPathRanks paths)
    (initial : Finset (I × V)) {L : ℕ} (offset : I → Fin L) : Finset (I × I) :=
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  let pieces := packedPathPiece indexes cuts
  let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
  splitCyclicTriangleRowPairs paths kept (·.fst)

private theorem shifted_residual_pair_active_event {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L) (initial : Finset (I × V))
    (offset : I → Fin L) (pair : I × I) (inside : pair ∈ shiftedResidualPairs paths indexes initial offset) :
    ∃ t ∈ survivingPairShiftPatterns paths L initial pair,
      offset t.closing ∈ t.closingPhases paths L ∧ offset t.first ∈ t.firstPhases paths L ∧
        offset t.second ∈ t.secondPhases paths L := by
  classical
  obtain ⟨_, tri, row, other⟩ := mem_filter.mp inside
  let t : TriangleShiftPattern I V :=
    ⟨tri.closingEndPiece.fst, tri.firstPiece.fst, tri.secondPiece.fst, tri.x, tri.y, tri.z⟩
  obtain ⟨on, closes, first, last⟩ := mem_filter.mp
    (tri.to_active_shift_pattern indexes ordered simple positive offset initial)
  have carried : t.first = pair.2 ∨ t.second = pair.2 := other.elim
    (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  exact ⟨t, mem_filter.mpr ⟨on,row.symm,carried,⟨_,first⟩,⟨_,last⟩⟩, closes, first, last⟩

/-- Choose shifted cuts using any sound family of triangle events for each
ordered pair, and count the realized closing contacts. -/
theorem exists_shifted_offsets_with_contact_patterns {paths : I → List V} {L : ℕ}
    (positive : 0 < L) (enough : 3 ≤ Fintype.card I)
    (patterns : I × I → Finset (TriangleShiftPattern I V))
    (active : (I → Fin L) → Finset (I × I)) (cutWeight contactWeight : ℕ)
    (permitted : ∀ pair t, t ∈ patterns pair → t.closing = pair.1 ∧
      t.closing ≠ t.first ∧ t.closing ≠ t.second ∧ t.first ≠ t.second)
    (events : ∀ offset pair, pair ∈ active offset →
      ∃ t ∈ patterns pair, offset t.closing ∈ t.closingPhases paths L ∧
        offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L) :
    ∃ offset : I → Fin L,
      L^3*(cutWeight*(shiftedRankCuts (fun i => (paths i).length) offset).card+
        contactWeight*(activeClosingContactCells paths (active offset)).card) ≤
      L^2*(cutWeight*(∑ i, if L < (paths i).length then (paths i).length-1 else 0)) +
        contactWeight*contactPhaseChargeFor paths (fun pair => pairShiftEventPhases paths L (patterns pair))
          (fun pair => pairShiftEventCharge paths L (patterns pair)) := by
  classical
  have supported (pair : I × I) (t : TriangleShiftPattern I V) (on : t ∈ patterns pair)
      (offset : I → Fin L) (h : offset t.closing ∈ t.closingPhases paths L) :
      offset pair.1 ∈ pairShiftEventPhases paths L (patterns pair) := by
    exact mem_biUnion.mpr ⟨t,on,(permitted pair t on).1 ▸ h⟩
  have count (pair : I × I) : ((univ : Finset (I → Fin L)).filter (fun offset => pair ∈ active offset)).card ≤
      L^(Fintype.card I-3)*pairShiftEventCharge paths L (patterns pair) := by
    let family := patterns pair
    refine (card_le_card ?_).trans (shifted_pair_active_phase_count_le enough pair.1
      (pairShiftEventPhases paths L (patterns pair)) family TriangleShiftPattern.closing
      TriangleShiftPattern.first TriangleShiftPattern.second (fun t => t.closingPhases paths L)
      (fun t => t.firstPhases paths L) (fun t => t.secondPhases paths L) ?_
      (fun t on offset h _ _ => supported pair t on offset h))
    · intro offset inside
      exact mem_filter.mpr ⟨mem_univ _, events offset pair (mem_filter.mp inside).2⟩
    · intro t inside
      exact (permitted pair t inside).2
  exact exists_shifted_offsets_with_contact_bounds positive enough
    (fun pair => pairShiftEventPhases paths L (patterns pair))
    (fun pair => pairShiftEventCharge paths L (patterns pair)) active cutWeight contactWeight (fun offset pair inside => by
      obtain ⟨t, on, h, _, _⟩ := events offset pair inside
      exact supported pair t on offset h) count

theorem exists_shifted_realized_contact_cover_with_weighted_budget
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {L : ℕ} (positive : 0 < L) (enough : 3 ≤ Fintype.card I) (initial : Finset (I × V))
    (cutWeight contactWeight : ℕ) :
    ∃ offset : I → Fin L, ∃ added : Finset (I × V),
      let cuts := shiftedRankCuts (fun i => (paths i).length) offset
      let pieces := packedPathPiece indexes cuts
      (∀ tri : SplitCyclicTriangle paths pieces (·.fst), (tri.originalIncidences ∩ (initial ∪ added)).Nonempty) ∧
      L^3*(cutWeight*cuts.card+contactWeight*added.card) ≤
        L^2*(cutWeight*(∑ i, if L < (paths i).length then (paths i).length-1 else 0)) +
          contactWeight*activeContactJointPhaseCharge paths L initial := by
  classical
  let active := shiftedResidualPairs paths indexes initial (L := L)
  have events := shifted_residual_pair_active_event indexes ordered simple positive initial
  obtain ⟨offset, bound⟩ := exists_shifted_offsets_with_contact_patterns positive enough
    (survivingPairShiftPatterns paths L initial) active cutWeight contactWeight
    (fun pair t on => by
      obtain ⟨pattern, row, _⟩ := mem_filter.mp on
      have distinct := (mem_filter.mp pattern).2
      exact ⟨row,distinct.1,distinct.2.1,distinct.2.2.1⟩) events
  let contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes ordered
    (shiftedRankCuts (fun i => (paths i).length) offset)
  exact ⟨offset, activeClosingContactCells paths (active offset),
    active_closing_contact_cells_cover_split_triangles contiguous simple (@unique) initial, bound⟩

theorem regularization_list_frozen_full_seven_of_weighted_repeat_phase_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (charge : ℕ → ℕ)
    (select : let M := ∑ i, (paths i).length; let L := 4*M/p
      0 < L → 3 ≤ Fintype.card (Fin p) →
      let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
      ∃ offset : Fin p → Fin L, ∃ added : Finset (Fin p × Fin n),
        let cuts := shiftedRankCuts (fun i => (paths i).length) offset
        let pieces := packedPathPiece indexes cuts
        HitsSixStepRepeats paths pieces (·.fst)
          (liftOriginalIncidenceMask pieces (·.fst) (initial ∪ added)) ∧
        L^3*(62*M*cuts.card+117*p*added.card) ≤
          L^2*(62*M*(∑ i, if L < (paths i).length then (paths i).length-1 else 0))+117*p*charge L)
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+charge L) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,legal,cleanFree,keep,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free.halfFree (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,legal,cleanFree,by omega,upper,caps⟩
  have high := Nat.lt_of_not_ge low
  have enoughP : 8*p ≤ M := by
    have largest := Nat.le_max_right n p
    omega
  have enoughN : 8*n ≤ M := by
    have largest := Nat.le_max_left n p
    omega
  have three : 3 ≤ Fintype.card (Fin p) := by
    rw [Fintype.card_fin]
    by_contra! small
    have capacity : M ≤ p*n := calc
      _ ≤ ∑ _ : Fin p, n := sum_le_sum (fun i _ => by
        rw [← List.toFinset_card_of_nodup (simple i)]
        exact (card_le_univ _).trans_eq (Fintype.card_fin _))
      _ = _ := by simp
    have limit : p*n ≤ 8*n := Nat.mul_le_mul_right n (by omega)
    have largest := Nat.le_max_left n p
    omega
  have positive : 0 < L := (four_average_width hp long).1
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  obtain ⟨offset, added, hits, avg⟩ := select positive three
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  let Q := added.card
  let W := charge L
  have cutAverage : (∑ i, (if L < (paths i).length then (paths i).length-1 else 0)) ≤ M :=
    sum_le_sum (fun i _ => by split <;> omega)
  have floor : 31*M ≤ 8*(L*p) := by
    have wide := four_average_width_product hp (M := M)
    change 31*M ≤ 8*((4*M/p)*p)
    omega
  have cutPay : L^2*(62*M*M) ≤ 16*p*L^3*M := by
    have scaled := Nat.mul_le_mul_right (2*M*L^2) floor
    convert scaled using 1 <;> ring
  have spanPay : 117*p*(L^3*initial.card+W) ≤ 39*p*L^3*M := by
    have scaled := Nat.mul_le_mul_left (39*p) (span high)
    convert scaled using 1 <;> ring
  have budget : L^3*(62*M*cuts.card+117*p*(initial.card+Q)) ≤ L^3*(55*p*M) := by
    calc
      _ = L^3*(62*M*cuts.card+117*p*Q)+117*p*L^3*initial.card := by ring
      _ ≤ (L^2*(62*M*M)+117*p*W)+117*p*L^3*initial.card :=
        Nat.add_le_add_right (avg.trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cutAverage)) _)) _
      _ = L^2*(62*M*M)+117*p*(L^3*initial.card+W) := by ring
      _ ≤ 16*p*L^3*M+39*p*L^3*M := Nat.add_le_add cutPay spanPay
      _ = _ := by ring
  have pay := Nat.le_of_mul_le_mul_left budget (pow_pos positive 3)
  have totalPay : 62*M*cuts.card+117*p*(initial ∪ added).card ≤ 55*p*M :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_union_le initial added)) _).trans pay
  exact regularization_list_frozen_full_seven_of_weighted_repeat_hits paths simple (@unique)
    free hn hp enoughN long (initial ∪ added) cuts (packedPathPiece_shifted_length simple indexes positive offset)
    hits totalPay

theorem regularization_list_frozen_full_seven_of_weighted_extended_triangle_phase_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (charge : ℕ → ℕ)
    (select : let M := ∑ i, (paths i).length; let L := 4*M/p
      0 < L → 3 ≤ Fintype.card (Fin p) →
      let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
      ∃ offset : Fin p → Fin L, ∃ added : Finset (Fin p × Fin n),
        let cuts := shiftedRankCuts (fun i => (paths i).length) offset
        let pieces := packedPathPiece indexes cuts
        (∀ tri : SplitCyclicTriangle paths pieces (·.fst), tri.HasClosingExtensions →
          (tri.originalIncidences ∩ (initial ∪ added)).Nonempty) ∧
        L^3*(62*M*cuts.card+117*p*added.card) ≤
          L^2*(62*M*(∑ i, if L < (paths i).length then (paths i).length-1 else 0))+117*p*charge L)
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+charge L) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_seven_of_weighted_repeat_phase_budget paths simple (@unique)
    free hn hp dense long initial charge (fun positive three => by
      obtain ⟨offset, added, covers, pay⟩ := select positive three
      let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
      have contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes
        (fun _ _ => rfl) (shiftedRankCuts (fun i => (paths i).length) offset)
      exact ⟨offset, added, hitsSixStepRepeats_of_cover_extended_split_triangles contiguous simple
        (@unique) free (initial ∪ added) covers, pay⟩) span

theorem regularization_list_frozen_full_seven_of_weighted_contact_phase_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (charge : ℕ → ℕ)
    (select : ∀ {L : ℕ}, 0 < L → 3 ≤ Fintype.card (Fin p) →
      let M := ∑ i, (paths i).length
      let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
      ∃ offset : Fin p → Fin L, ∃ added : Finset (Fin p × Fin n),
        let cuts := shiftedRankCuts (fun i => (paths i).length) offset
        let pieces := packedPathPiece indexes cuts
        (∀ tri : SplitCyclicTriangle paths pieces (·.fst), (tri.originalIncidences ∩ (initial ∪ added)).Nonempty) ∧
        L^3*(62*M*cuts.card+117*p*added.card) ≤
          L^2*(62*M*(∑ i, if L < (paths i).length then (paths i).length-1 else 0))+117*p*charge L)
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+charge L) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_seven_of_weighted_extended_triangle_phase_budget paths simple
    (@unique) free hn hp dense long initial charge
    (fun positive three => by
      obtain ⟨offset, added, covers, cost⟩ := select positive three
      exact ⟨offset, added, fun tri _ => covers tri, cost⟩)
    span

theorem regularization_list_frozen_full_seven_of_active_contact_phase_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+activeContactJointPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_seven_of_weighted_contact_phase_budget paths simple (@unique)
    free hn hp dense long initial (fun L => activeContactJointPhaseCharge paths L initial)
    (fun {_} positive three => exists_shifted_realized_contact_cover_with_weighted_budget
      (originalPackedPathRanksOfUnique paths simple (@unique)) (fun _ _ => rfl) simple (@unique)
      positive three initial (62*(∑ i, (paths i).length)) (117*p))
    span

theorem regularization_literal_frozen_full_seven_of_active_contact_phase_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+activeContactJointPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_active_contact_phase_budget paths simple (@unique)
        free hn hp dense long initial span

end OnlineReachabilityPreservers
