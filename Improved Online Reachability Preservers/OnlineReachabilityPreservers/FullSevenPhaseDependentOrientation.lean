import OnlineReachabilityPreservers.FullSevenOrientedContactPhases

/-! The orientation for a closing row can depend on that row's own
phase. Count the cover by first fixing this phase and then averaging
over the independent phases on the other rows. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]

/-- With the closing phase fixed, only the two leg phases remain to pay for. -/
noncomputable def conditionalPairShiftCharge (paths : I → List V) {L : ℕ}
    (patterns : Finset (TriangleShiftPattern I V)) (phase : Fin L) : ℕ := by
  classical
  exact min (if phase ∈ pairShiftEventPhases paths L patterns then L^2 else 0)
    (∑ t ∈ patterns.filter (fun t => phase ∈ t.closingPhases paths L),
      (t.firstPhases paths L).card*(t.secondPhases paths L).card)

omit [LinearOrder I] [Fintype I] [Fintype V] in
theorem sum_conditionalPairShiftCharge_le (paths : I → List V) {L : ℕ}
    (patterns : Finset (TriangleShiftPattern I V)) :
    (∑ phase : Fin L, conditionalPairShiftCharge paths patterns phase) ≤ pairShiftEventCharge paths L patterns := by
  classical
  unfold pairShiftEventCharge
  apply le_min
  · calc
      _ ≤ ∑ phase : Fin L, if phase ∈ pairShiftEventPhases paths L patterns then L^2 else 0 :=
        sum_le_sum (fun _ _ => min_le_left _ _)
      _ = _ := by
        rw [← sum_filter]
        simp [Nat.mul_comm]
  · calc
      _ ≤ ∑ phase : Fin L, ∑ t ∈ patterns.filter (fun t => phase ∈ t.closingPhases paths L),
          (t.firstPhases paths L).card*(t.secondPhases paths L).card :=
        sum_le_sum (fun _ _ => min_le_right _ _)
      _ = _ := by
        simp only [sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        rw [← sum_filter]
        have same : ((univ : Finset (Fin L)).filter (fun phase => phase ∈ t.closingPhases paths L)) =
            t.closingPhases paths L := by ext phase; simp
        rw [same, sum_const]
        simp [Nat.mul_assoc]

omit [Fintype V] in
/-- Count the shifts realizing a pair with its closing phase fixed. -/
theorem conditional_pair_active_phase_count_le (paths : I → List V) {L : ℕ}
    (enough : 3 ≤ Fintype.card I) (row : I) (patterns : Finset (TriangleShiftPattern I V))
    (roles : ∀ t ∈ patterns, t.closing = row ∧ t.closing ≠ t.first ∧ t.closing ≠ t.second ∧ t.first ≠ t.second)
    (phase : Fin L) :
    (by classical exact ((univ : Finset (I → Fin L)).filter (fun offset => offset row = phase ∧
      ∃ t ∈ patterns, offset t.closing ∈ t.closingPhases paths L ∧
        offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L)).card) ≤
      L^(Fintype.card I-3)*conditionalPairShiftCharge paths patterns phase := by
  classical
  let restricted := patterns.filter (fun t => phase ∈ t.closingPhases paths L)
  let together (t : TriangleShiftPattern I V) := (univ : Finset (I → Fin L)).filter fun offset =>
    offset t.closing ∈ ({phase} : Finset (Fin L)) ∧ offset t.first ∈ t.firstPhases paths L ∧
      offset t.second ∈ t.secondPhases paths L
  let selected := (univ : Finset (I → Fin L)).filter (fun offset => offset row = phase ∧
    ∃ t ∈ patterns, offset t.closing ∈ t.closingPhases paths L ∧
      offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L)
  have selectedEq : selected = restricted.biUnion together := by
    ext offset
    constructor
    · intro on
      obtain ⟨_, atPhase, t, present, close, first, last⟩ := mem_filter.mp on
      have rowEq := (roles t present).1
      refine mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨present, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_, first,last⟩⟩
      · rwa [rowEq, atPhase] at close
      · exact mem_singleton.mpr (rowEq ▸ atPhase)
    · intro on
      obtain ⟨t,inRestricted,inTogether⟩ := mem_biUnion.mp on
      obtain ⟨present,allowed⟩ := mem_filter.mp inRestricted
      obtain ⟨_, fixed, first, last⟩ := mem_filter.mp inTogether
      have rowEq := (roles t present).1
      have atPhase := mem_singleton.mp fixed
      exact mem_filter.mpr ⟨mem_univ _, rowEq ▸ atPhase, t, present, atPhase.symm ▸ allowed, first,last⟩
  let power := L^(Fintype.card I-3)
  let payEnvelope := if phase ∈ pairShiftEventPhases paths L patterns then L^2 else 0
  let payEvents := ∑ t ∈ restricted, (t.firstPhases paths L).card*(t.secondPhases paths L).card
  have byEnvelope : selected.card ≤ power*payEnvelope := by
    by_cases allowed : phase ∈ pairShiftEventPhases paths L patterns
    · have subset : selected ⊆ (univ : Finset (I → Fin L)).filter (fun offset => offset row ∈ ({phase} : Finset (Fin L))) := by
        intro offset on
        exact mem_filter.mpr ⟨mem_univ _, mem_singleton.mpr (mem_filter.mp on).2.1⟩
      have factor : L^(Fintype.card I-1) = power*L^2 := by
        unfold power
        rw [← pow_add]; congr 1; omega
      exact (card_le_card subset).trans_eq (by
        dsimp only [payEnvelope]
        rw [shifted_offsets_single_row_card, card_singleton, Nat.mul_one, factor, ite_eq_left allowed])
    · have empty : selected = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro offset on
        obtain ⟨_, fixed, t, present, close, _, _⟩ := mem_filter.mp on
        rw [(roles t present).1, fixed] at close
        exact allowed (mem_biUnion.mpr ⟨t,present,close⟩)
      simp [empty]
  have byEvents : selected.card ≤ power*payEvents := by
    rw [selectedEq]
    dsimp only [payEvents]
    rw [mul_sum]
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro t present
    obtain ⟨_, one, two, three⟩ := roles t (mem_filter.mp present).1
    have count := shifted_offsets_three_rows_card one two three
      ({phase} : Finset (Fin L)) (t.firstPhases paths L) (t.secondPhases paths L)
    rw [card_singleton, Nat.one_mul] at count
    exact count.le.trans_eq (by unfold power; ac_rfl)
  change selected.card ≤ power*min payEnvelope payEvents
  rcases le_total payEnvelope payEvents with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

private noncomputable def conditionalContactClosingPhases (paths : I → List V) {L : ℕ}
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (cell : I × V) : Finset (Fin L) :=
  contactPhaseEnvelopeFor paths (fun pair => pairShiftEventPhases paths L (patterns pair)) cell

/-- Charge a shared contact among the shifts with its closing phase fixed. -/
noncomputable def conditionalContactShiftCharge (paths : I → List V) {L : ℕ}
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (cell : I × V) (phase : Fin L) : ℕ := by
  classical
  exact min (if phase ∈ conditionalContactClosingPhases paths patterns cell then L^2 else 0)
    (∑ pair ∈ contactsPairGroup paths cell, conditionalPairShiftCharge paths (patterns pair) phase)

omit [Fintype V] in
theorem sum_conditionalContactShiftCharge_le (paths : I → List V) (L : ℕ)
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (cell : I × V) :
    (∑ phase : Fin L, conditionalContactShiftCharge paths patterns cell phase) ≤ contactPhaseCostFor paths
      (fun pair => pairShiftEventPhases paths L (patterns pair))
      (fun pair => pairShiftEventCharge paths L (patterns pair)) cell := by
  classical
  change _ ≤ min (L^2*(conditionalContactClosingPhases paths patterns cell : Finset (Fin L)).card)
    (∑ pair ∈ contactsPairGroup paths cell, pairShiftEventCharge paths L (patterns pair))
  apply le_min
  · calc
      _ ≤ ∑ phase : Fin L, if phase ∈ conditionalContactClosingPhases paths patterns cell then L^2 else 0 :=
        sum_le_sum (fun _ _ => min_le_left _ _)
      _ = _ := by rw [← sum_filter]; simp [Nat.mul_comm]
  · calc
      _ ≤ ∑ phase : Fin L, ∑ pair ∈ contactsPairGroup paths cell,
          conditionalPairShiftCharge paths (patterns pair) phase := sum_le_sum (fun _ _ => min_le_right _ _)
      _ ≤ _ := by
        rw [sum_comm]
        exact sum_le_sum (fun pair _ => sum_conditionalPairShiftCharge_le paths (patterns pair))

/-- Count realized contacts using a sound conditional cap for each pair. -/
theorem conditional_contact_active_phase_count_le_of_pair_caps (paths : I → List V) {L : ℕ}
    (enough : 3 ≤ Fintype.card I) (cell : I × V) (phase : Fin L)
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (active : (I → Fin L) → Finset (I × I))
    (cap : I × I → ℕ)
    (permitted : ∀ pair t, t ∈ patterns pair → t.closing = pair.1)
    (pairBound : ∀ pair ∈ contactsPairGroup paths cell,
      ((univ : Finset (I → Fin L)).filter (fun offset => offset cell.1 = phase ∧
        pair ∈ active offset)).card ≤ L^(Fintype.card I-3)*cap pair)
    (events : ∀ offset : I → Fin L, offset cell.1 = phase → ∀ pair ∈ contactsPairGroup paths cell,
      pair ∈ active offset →
        ∃ t ∈ patterns pair, offset t.closing ∈ t.closingPhases paths L ∧
          offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L) :
    (by classical exact ((univ : Finset (I → Fin L)).filter (fun offset =>
      offset cell.1 = phase ∧ cell ∈ activeClosingContactCells paths (active offset))).card) ≤
      L^(Fintype.card I-3)*min
        (if phase ∈ contactPhaseEnvelopeFor paths (fun pair => pairShiftEventPhases paths L (patterns pair)) cell
          then L^2 else 0)
        (∑ pair ∈ contactsPairGroup paths cell, cap pair) := by
  classical
  let group := contactsPairGroup paths cell
  let onPair (pair : I × I) := (univ : Finset (I → Fin L)).filter fun offset =>
    offset cell.1 = phase ∧ pair ∈ active offset
  let selected := (univ : Finset (I → Fin L)).filter fun offset =>
    offset cell.1 = phase ∧ cell ∈ activeClosingContactCells paths (active offset)
  have same : selected = group.biUnion onPair := by
    ext offset
    constructor
    · intro present
      obtain ⟨_, shifted, close⟩ := mem_filter.mp present
      obtain ⟨_, pair, inPair, label⟩ := mem_filter.mp close
      exact mem_biUnion.mpr ⟨pair,mem_filter.mpr ⟨mem_univ _, label⟩,mem_filter.mpr ⟨mem_univ _, shifted, inPair⟩⟩
    · intro present
      obtain ⟨pair,label,inPair⟩ := mem_biUnion.mp present
      obtain ⟨_, shifted, contains⟩ := mem_filter.mp inPair
      exact mem_filter.mpr ⟨mem_univ _, shifted, mem_filter.mpr ⟨mem_univ _, pair, contains, (mem_filter.mp label).2⟩⟩
  let power := L^(Fintype.card I-3)
  let payEnvelope := if phase ∈ conditionalContactClosingPhases paths patterns cell then L^2 else 0
  let payPairs := ∑ pair ∈ group, cap pair
  have byEnvelope : selected.card ≤ power*payEnvelope := by
    by_cases allowed : phase ∈ conditionalContactClosingPhases paths patterns cell
    · have subset : selected ⊆ (univ : Finset (I → Fin L)).filter
          (fun offset => offset cell.1 ∈ ({phase} : Finset (Fin L))) := by
        intro offset on
        exact mem_filter.mpr ⟨mem_univ _, mem_singleton.mpr (mem_filter.mp on).2.1⟩
      have factor : L^(Fintype.card I-1) = power*L^2 := by
        unfold power
        rw [← pow_add]; congr 1; omega
      exact (card_le_card subset).trans_eq (by
        dsimp only [payEnvelope]
        rw [shifted_offsets_single_row_card, card_singleton, Nat.mul_one, factor, ite_eq_left allowed])
    · have empty : selected = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro offset on
        obtain ⟨_, fixed, close⟩ := mem_filter.mp on
        obtain ⟨_, pair, inPair, label⟩ := mem_filter.mp close
        have member : pair ∈ group := mem_filter.mpr ⟨mem_univ _,label⟩
        obtain ⟨t, present, phaseOn, _, _⟩ := events offset fixed pair member inPair
        rw [permitted pair t present, pairClosingContact_fst label, fixed] at phaseOn
        exact allowed (mem_biUnion.mpr ⟨pair,member,mem_biUnion.mpr ⟨t,present,phaseOn⟩⟩)
      simp [empty]
  have byPairs : selected.card ≤ power*payPairs := by
    rw [same]
    dsimp only [payPairs]
    rw [mul_sum]
    refine card_biUnion_le.trans (sum_le_sum ?_)
    exact pairBound
  change selected.card ≤ power*min payEnvelope payPairs
  rcases le_total payEnvelope payPairs with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- Count active contacts conditionally by unioning the pair events. -/
theorem conditional_contact_active_phase_count_le (paths : I → List V) {L : ℕ}
    (enough : 3 ≤ Fintype.card I) (cell : I × V) (phase : Fin L)
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (active : (I → Fin L) → Finset (I × I))
    (permitted : ∀ pair t, t ∈ patterns pair → t.closing = pair.1 ∧
      t.closing ≠ t.first ∧ t.closing ≠ t.second ∧ t.first ≠ t.second)
    (events : ∀ offset : I → Fin L, offset cell.1 = phase → ∀ pair ∈ contactsPairGroup paths cell,
      pair ∈ active offset →
        ∃ t ∈ patterns pair, offset t.closing ∈ t.closingPhases paths L ∧
          offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L) :
    (by classical exact ((univ : Finset (I → Fin L)).filter (fun offset =>
      offset cell.1 = phase ∧ cell ∈ activeClosingContactCells paths (active offset))).card) ≤
      L^(Fintype.card I-3)*conditionalContactShiftCharge paths patterns cell phase := by
  classical
  refine conditional_contact_active_phase_count_le_of_pair_caps paths enough cell phase patterns active
    (fun pair => conditionalPairShiftCharge paths (patterns pair) phase) (fun pair t on => (permitted pair t on).1)
    ?_ events
  intro pair assigned
  have row := pairClosingContact_fst (mem_filter.mp assigned).2
  refine (card_le_card ?_).trans (conditional_pair_active_phase_count_le paths enough cell.1 (patterns pair)
    (fun t on => let h := permitted pair t on; ⟨h.1.trans row,h.2⟩) phase)
  intro offset on
  obtain ⟨_,fixed,inPair⟩ := mem_filter.mp on
  exact mem_filter.mpr ⟨mem_univ _,fixed,events offset fixed pair assigned inPair⟩

/-- Partition the active assignments by one row's phase. -/
theorem active_assignment_card_eq_sum_fixed_phase {L : ℕ} {A : Type*} [DecidableEq A]
    (active : (I → Fin L) → Finset A) (row : I) (item : A) :
    ((univ : Finset (I → Fin L)).filter (fun offset => item ∈ active offset)).card =
      ∑ phase : Fin L, ((univ : Finset (I → Fin L)).filter
        (fun offset => offset row = phase ∧ item ∈ active offset)).card := by
  classical
  let selected := (univ : Finset (I → Fin L)).filter (fun offset => item ∈ active offset)
  have fibers (phase : Fin L) : selected.filter (fun offset => offset row = phase) =
      (univ : Finset (I → Fin L)).filter (fun offset => offset row = phase ∧ item ∈ active offset) := by
    ext offset
    simp [selected, and_comm]
  simp only [← fibers, card_eq_sum_ones]
  exact (sum_fiberwise_of_maps_to (s := selected) (t := (univ : Finset (Fin L)))
    (g := fun offset : I → Fin L => offset row) (fun _ _ => mem_univ _) (fun _ => (1 : ℕ))).symm

theorem exists_shifted_offsets_with_conditional_caps {L : ℕ} {A : Type*} [DecidableEq A] [Fintype A]
    (positive : 0 < L) (enough : 3 ≤ Fintype.card I) (length : I → ℕ)
    (cutWeight itemWeight : ℕ) (active : (I → Fin L) → Finset A) (row : A → I) (cap : A → Fin L → ℕ)
    (bounded : ∀ item phase, ((univ : Finset (I → Fin L)).filter
      (fun offset => offset (row item) = phase ∧ item ∈ active offset)).card ≤ L^(Fintype.card I-3)*cap item phase) :
    ∃ offset : I → Fin L,
      L^3*(cutWeight*(shiftedRankCuts length offset).card+itemWeight*(active offset).card) ≤
        L^2*(cutWeight*(∑ i, if L < length i then length i-1 else 0))+itemWeight*(∑ item, ∑ phase, cap item phase) := by
  apply exists_shifted_offsets_with_pair_count_caps positive enough length cutWeight itemWeight active
    (fun item => ∑ phase, cap item phase)
  intro item
  rw [active_assignment_card_eq_sum_fixed_phase active (row item), mul_sum]
  exact sum_le_sum (fun phase _ => bounded item phase)

/-- The conditional charge of one row, with its phase and side fixed. -/
noncomputable def conditionalOrientedRowCharge (paths : I → List V) {L : ℕ}
    (initial : Finset (I × V)) (i : I) (phase : Fin L) (side : Bool) : ℕ :=
  ∑ v : V, conditionalContactShiftCharge paths (orientedPairShiftPatterns paths L initial (fun _ => side)) (i,v) phase

/-- Choose the cheaper closing side separately at each phase of each row. -/
noncomputable def phaseOrientedContactCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) : ℕ :=
  ∑ i, ∑ phase : Fin L, min (conditionalOrientedRowCharge paths initial i phase true)
    (conditionalOrientedRowCharge paths initial i phase false)

theorem phaseOrientedContactCharge_le_fixed (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) :
    phaseOrientedContactCharge paths L initial ≤ optimizedOrientedContactPhaseCharge paths L initial := by
  classical
  unfold phaseOrientedContactCharge optimizedOrientedContactPhaseCharge
  apply sum_le_sum
  intro i _
  have fixed (side : Bool) : (∑ phase : Fin L, conditionalOrientedRowCharge paths initial i phase side) ≤
      orientedRowContactCharge paths L initial i side := by
    unfold conditionalOrientedRowCharge orientedRowContactCharge
    rw [sum_comm]
    exact sum_le_sum (fun v _ => sum_conditionalContactShiftCharge_le paths L
      (orientedPairShiftPatterns paths L initial (fun _ => side)) (i,v))
  exact le_min ((sum_le_sum (fun _ _ => min_le_left _ _)).trans (fixed true))
    ((sum_le_sum (fun _ _ => min_le_right _ _)).trans (fixed false))

open scoped Sigma.Lex

theorem exists_shifted_phase_oriented_contact_cover_with_weighted_budget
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
          contactWeight*phaseOrientedContactCharge paths L initial := by
  classical
  let chooseSide (i : I) (phase : Fin L) : Bool := decide
    (conditionalOrientedRowCharge paths initial i phase true ≤ conditionalOrientedRowCharge paths initial i phase false)
  let active (offset : I → Fin L) :=
    let cuts := shiftedRankCuts (fun i => (paths i).length) offset
    let pieces := packedPathPiece indexes cuts
    let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
    orientedSplitCyclicTriangleRowPairs paths kept (·.fst) (fun i => chooseSide i (offset i))
  let cap (cell : I × V) (phase : Fin L) :=
    conditionalContactShiftCharge paths (orientedPairShiftPatterns paths L initial (fun _ => chooseSide cell.1 phase)) cell phase
  have paid : (∑ cell : I × V, ∑ phase, cap cell phase) = phaseOrientedContactCharge paths L initial := by
    unfold phaseOrientedContactCharge
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro phase _
    change conditionalOrientedRowCharge paths initial i phase (chooseSide i phase) = _
    by_cases better : conditionalOrientedRowCharge paths initial i phase true ≤
        conditionalOrientedRowCharge paths initial i phase false
    · simp [chooseSide, better]
    · simp [chooseSide, better, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge better))]
  have bound (cell : I × V) (phase : Fin L) :=
    conditional_contact_active_phase_count_le paths enough cell phase
      (orientedPairShiftPatterns paths L initial (fun _ => chooseSide cell.1 phase)) active
      (fun pair t on => by
        obtain ⟨pattern, row, _⟩ := mem_filter.mp (mem_filter.mp on).1
        have distinct := (mem_filter.mp pattern).2
        exact ⟨row,distinct.1,distinct.2.1,distinct.2.2.1⟩)
      (fun offset fixed pair assigned inside => by
        have row := pairClosingContact_fst (mem_filter.mp assigned).2
        obtain ⟨t,on,closes,first,second⟩ := oriented_shifted_residual_pair_active_event indexes ordered simple
          positive initial (fun i => chooseSide i (offset i)) offset pair inside
        refine ⟨t, ?_, closes, first,second⟩
        simpa only [orientedPairShiftPatterns, row, fixed] using on)
  obtain ⟨offset, score⟩ := exists_shifted_offsets_with_conditional_caps positive enough
    (fun i => (paths i).length) cutWeight contactWeight
    (fun offset => activeClosingContactCells paths (active offset)) Prod.fst cap bound
  let contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes ordered
    (shiftedRankCuts (fun i => (paths i).length) offset)
  exact ⟨offset, activeClosingContactCells paths (active offset),
    oriented_closing_contact_cells_cover_split_triangles contiguous simple (@unique) initial
      (fun i => chooseSide i (offset i)),
    score.trans_eq (congrArg (fun n => _ + contactWeight*n) paid)⟩

theorem regularization_list_frozen_full_seven_of_phase_dependent_contact_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+phaseOrientedContactCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_seven_of_weighted_contact_phase_budget paths simple (@unique)
    free hn hp dense long initial (fun L => phaseOrientedContactCharge paths L initial)
    (fun {_} positive three => exists_shifted_phase_oriented_contact_cover_with_weighted_budget
      (originalPackedPathRanksOfUnique paths simple (@unique)) (fun _ _ => rfl) simple (@unique)
      positive three initial (62*(∑ i, (paths i).length)) (117*p))
    span

theorem regularization_literal_frozen_full_seven_of_phase_dependent_contact_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+phaseOrientedContactCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_phase_dependent_contact_budget paths simple (@unique)
        free hn hp dense long initial span

end OnlineReachabilityPreservers
