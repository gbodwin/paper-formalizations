import OnlineReachabilityPreservers.FullSevenJointTrianglePhases

/-! Bound joint shifted-cut repair by capping the phase count of each
individual ordered row pair. -/

namespace OnlineReachabilityPreservers

open Finset

theorem shifted_offsets_single_row_card {I : Type*} [DecidableEq I] [Fintype I] {L : ℕ}
    (i : I) (phases : Finset (Fin L)) :
    ((univ : Finset (I → Fin L)).filter (fun offset => offset i ∈ phases)).card =
      L^(Fintype.card I-1)*phases.card := by
  classical
  simp only [card_eq_sum_ones, sum_filter]
  rw [shifted_offsets_sum_single_row i (fun t => if t ∈ phases then 1 else 0)]
  rw [← sum_filter]
  congr 1
  congr 1
  ext t
  simp

/-- Count the phases of a pair by the smaller of its enclosing interval
and the sum over the events that can realize it. -/
theorem shifted_pair_active_phase_count_le {I A : Type*} [DecidableEq I] [Fintype I] {L : ℕ}
    (enough : 3 ≤ Fintype.card I) (row : I) (envelope : Finset (Fin L))
    (events : Finset A) (i j k : A → I) (first second third : A → Finset (Fin L))
    (distinct : ∀ a ∈ events, i a ≠ j a ∧ i a ≠ k a ∧ j a ≠ k a)
    (covered : ∀ a ∈ events, ∀ offset : I → Fin L,
      offset (i a) ∈ first a → offset (j a) ∈ second a → offset (k a) ∈ third a → offset row ∈ envelope) :
    (by classical exact ((univ : Finset (I → Fin L)).filter (fun offset => ∃ a ∈ events,
      offset (i a) ∈ first a ∧ offset (j a) ∈ second a ∧ offset (k a) ∈ third a)).card) ≤
      L^(Fintype.card I-3) * min (L^2*envelope.card)
        (∑ a ∈ events, (first a).card*(second a).card*(third a).card) := by
  classical
  let phasesOn (a : A) := (univ : Finset (I → Fin L)).filter fun offset =>
    offset (i a) ∈ first a ∧ offset (j a) ∈ second a ∧ offset (k a) ∈ third a
  let all := events.biUnion phasesOn
  have allEq : all = (univ : Finset (I → Fin L)).filter (fun offset => ∃ a ∈ events,
      offset (i a) ∈ first a ∧ offset (j a) ∈ second a ∧ offset (k a) ∈ third a) := by
    ext offset
    simp [all, phasesOn]
  have whole : all ⊆ (univ : Finset (I → Fin L)).filter (fun offset => offset row ∈ envelope) := by
    intro offset inside
    obtain ⟨a, listed, on⟩ := mem_biUnion.mp inside
    obtain ⟨_, h₁, h₂, h₃⟩ := mem_filter.mp on
    exact mem_filter.mpr ⟨mem_univ _, covered a listed offset h₁ h₂ h₃⟩
  have factor : L^(Fintype.card I-1) = L^(Fintype.card I-3)*L^2 := by
    rw [← pow_add]; congr 1; omega
  rw [← allEq]
  have byEnvelope : all.card ≤ L^(Fintype.card I-3)*(L^2*envelope.card) := by
    calc
      _ ≤ ((univ : Finset (I → Fin L)).filter (fun offset => offset row ∈ envelope)).card := card_le_card whole
      _ = _ := by rw [shifted_offsets_single_row_card, factor, Nat.mul_assoc]
  have byEvents : all.card ≤ L^(Fintype.card I-3)*
      (∑ a ∈ events, (first a).card*(second a).card*(third a).card) := by
    calc
      _ ≤ ∑ a ∈ events, (phasesOn a).card := card_biUnion_le
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a listed
        obtain ⟨ij, ik, jk⟩ := distinct a listed
        change ((univ : Finset (I → Fin L)).filter (fun offset =>
          offset (i a) ∈ first a ∧ offset (j a) ∈ second a ∧ offset (k a) ∈ third a)).card = _
        rw [shifted_offsets_three_rows_card ij ik jk]
        ac_rfl
  rcases le_total (L^2*envelope.card) (∑ a ∈ events, (first a).card*(second a).card*(third a).card) with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- Individual expected-count caps combine with the exact average cut count. -/
theorem exists_shifted_offsets_with_pair_count_caps {I A : Type*} [DecidableEq I] [Fintype I]
    [DecidableEq A] [Fintype A] {L : ℕ} (positive : 0 < L) (enough : 3 ≤ Fintype.card I)
    (length : I → ℕ) (cutWeight pairWeight : ℕ)
    (active : (I → Fin L) → Finset A) (cap : A → ℕ)
    (bounds : ∀ a, ((univ : Finset (I → Fin L)).filter (fun offset => a ∈ active offset)).card ≤
      L^(Fintype.card I-3)*cap a) :
    ∃ offset, L^3*(cutWeight*(shiftedRankCuts length offset).card+pairWeight*(active offset).card) ≤
      L^2*(cutWeight*(∑ i, if L < length i then length i-1 else 0)) + pairWeight*(∑ a, cap a) := by
  classical
  let U := ∑ r, if L < length r then length r-1 else 0
  let W := ∑ a, cap a
  let cost (offset : I → Fin L) := L^3*(cutWeight*(shiftedRankCuts length offset).card+pairWeight*(active offset).card)
  let budget := L^2*(cutWeight*U)+pairWeight*W
  have obs : ∑ offset : I → Fin L, (active offset).card ≤ L^(Fintype.card I-3)*W := by
    calc
      _ = ∑ a : A, ((univ : Finset (I → Fin L)).filter fun offset => a ∈ active offset).card := by
        have univFilter (offset : I → Fin L) : (univ.filter fun a => a ∈ active offset) = active offset := by
          ext a
          simp
        rw [show (∑ offset : I → Fin L, (active offset).card) =
            ∑ offset : I → Fin L, (univ.filter fun a => a ∈ active offset).card from
          sum_congr rfl (fun offset _ => congrArg Finset.card (univFilter offset).symm)]
        simp only [card_eq_sum_ones, sum_filter]
        exact sum_comm
      _ ≤ _ := by rw [mul_sum]; exact sum_le_sum (fun a _ => bounds a)
  have countOffsets : Fintype.card (I → Fin L) = L^(Fintype.card I) := by simp [Fintype.card_pi]
  have cutsFactor : L^(Fintype.card I-1) = L^(Fintype.card I-3)*L^2 := by
    rw [← pow_add]; congr 1; omega
  have totalFactor : L^(Fintype.card I-3)*L^3 = L^(Fintype.card I) := by
    rw [← pow_add]; congr 1; omega
  have total : ∑ offset : I → Fin L, cost offset ≤ ∑ _ : I → Fin L, budget := by
    simp only [cost, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_add_distrib,
      shifted_offsets_sum_cuts positive length]
    change L^3*(cutWeight*(L^(Fintype.card I-1)*U)+pairWeight*(∑ offset : I → Fin L, (active offset).card)) ≤
      Fintype.card (I → Fin L)*(L^2*(cutWeight*U)+pairWeight*W)
    calc
      _ ≤ L^3*(cutWeight*(L^(Fintype.card I-1)*U)+pairWeight*(L^(Fintype.card I-3)*W)) := by
        gcongr
      _ = _ := by rw [countOffsets, cutsFactor, ← totalFactor]; ring
  have nonempty : (univ : Finset (I → Fin L)).Nonempty :=
    ⟨fun _ => ⟨0,positive⟩, mem_univ _⟩
  obtain ⟨offset, _, good⟩ := exists_le_of_sum_le nonempty total
  exact ⟨offset, good⟩

local notation "Before" => SourceAudit.BeforeIn
open scoped Sigma.Lex

variable {I V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]

/-- A pair can be realized only by a surviving triangle in which both
non-closing comparisons can fit their pieces at some phase. -/
noncomputable def survivingPairShiftPatterns (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) (pair : I × I) : Finset (TriangleShiftPattern I V) := by
  classical
  exact (survivingTriangleShiftPatterns paths initial).filter fun t =>
    t.closing = pair.1 ∧ (t.first = pair.2 ∨ t.second = pair.2) ∧
      (t.firstPhases paths L).Nonempty ∧ (t.secondPhases paths L).Nonempty

noncomputable def survivingPairClosingPhases (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) (pair : I × I) : Finset (Fin L) :=
  (survivingPairShiftPatterns paths L initial pair).biUnion fun t => t.closingPhases paths L

/-- Each pair is charged by the smaller of its closing phase support
and the sum of the three-phase counts of its realizing triangles. -/
noncomputable def survivingPairJointPhaseCost (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) (pair : I × I) : ℕ :=
  min (L^2*(survivingPairClosingPhases paths L initial pair).card)
    (∑ t ∈ survivingPairShiftPatterns paths L initial pair,
      (t.closingPhases paths L).card*(t.firstPhases paths L).card*(t.secondPhases paths L).card)

/-- Sum the separate phase caps of the ordered row pairs. -/
noncomputable def survivingPairJointPhaseCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) : ℕ :=
  ∑ pair : I × I, survivingPairJointPhaseCost paths L initial pair

/-- Dropping the individual caps and counting each triangle's two pairs
recovers the preceding joint triangle charge. -/
theorem survivingPairJointPhaseCharge_le_triangle (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) :
    survivingPairJointPhaseCharge paths L initial ≤ 2*survivingTriangleJointPhaseCharge paths L initial := by
  classical
  let events := survivingTriangleShiftPatterns paths initial
  let carries (pair : I × I) (t : TriangleShiftPattern I V) :=
    t.closing = pair.1 ∧ (t.first = pair.2 ∨ t.second = pair.2) ∧
      (t.firstPhases paths L).Nonempty ∧ (t.secondPhases paths L).Nonempty
  let cost (t : TriangleShiftPattern I V) :=
    (t.closingPhases paths L).card*(t.firstPhases paths L).card*(t.secondPhases paths L).card
  calc
    _ ≤ ∑ pair : I × I, ∑ t ∈ events.filter (carries pair), cost t :=
      sum_le_sum (fun _ _ => min_le_right _ _)
    _ = ∑ t ∈ events, ((univ : Finset (I × I)).filter (fun pair => carries pair t)).card * cost t := by
      simp only [sum_filter, card_eq_sum_ones]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [sum_mul]
      apply sum_congr rfl
      intro pair _
      by_cases on : carries pair t <;> simp [on]
    _ ≤ _ := by
      rw [survivingTriangleJointPhaseCharge, mul_sum]
      apply sum_le_sum
      intro t _
      apply Nat.mul_le_mul_right
      have fits : ((univ : Finset (I × I)).filter (fun pair => carries pair t)) ⊆
          ({(t.closing,t.first), (t.closing,t.second)} : Finset (I × I)) := by
        intro pair on
        obtain ⟨_, row, other, _⟩ := mem_filter.mp on
        simp only [mem_insert, mem_singleton]
        exact other.elim (fun eq => Or.inl (Prod.ext row.symm eq.symm))
          (fun eq => Or.inr (Prod.ext row.symm eq.symm))
      exact (card_le_card fits).trans ((card_insert_le _ _).trans (by simp))

private theorem together_phase_nonempty_gap {L len a b : ℕ} (positive : 0 < L)
    (ordered : a ≤ b) (inside : b < len) (nonempty : (shiftedTogetherPhases L len a b).Nonempty) :
    b-a < L := by
  have count := nonempty.card_pos
  rw [shiftedTogetherPhases_card positive ordered] at count
  split_ifs at count <;> omega

theorem survivingPairJointPhaseCharge_le_width_feasible {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L) (initial : Finset (I × V)) :
    survivingPairJointPhaseCharge paths L initial ≤ L^2*widthFeasibleClosingRankSpanCharge paths L initial := by
  classical
  have envelope := width_feasible_closing_phase_card_sum_le simple positive initial
    (survivingPairClosingPhases paths L initial) ?_
  · calc
      _ ≤ ∑ pair, L^2*(survivingPairClosingPhases paths L initial pair).card :=
        sum_le_sum (fun _ _ => min_le_left _ _)
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ envelope
  · intro pair offset inside
    obtain ⟨t, retained, crosses⟩ := mem_biUnion.mp inside
    obtain ⟨on, row, other, firstNonempty, lastNonempty⟩ := mem_filter.mp retained
    obtain ⟨_, firstDifferent, lastDifferent, legsDifferent, close, first, last⟩ := mem_filter.mp on
    have gap {i x y} (step : Before (erasePieceIncidences paths initial) i x y)
        (nonempty : (shiftedTogetherPhases L (paths i).length ((paths i).idxOf x) ((paths i).idxOf y)).Nonempty) :
        (paths i).idxOf y - (paths i).idxOf x < L := by
      have forward := listBefore_of_sublist (simple i) (erasePieceIncidences_sublist paths initial i) step
      exact together_phase_nonempty_gap positive forward.2.2.le (List.idxOf_lt_length_of_mem forward.2.1) nonempty
    have firstGap := gap first firstNonempty
    have lastGap := gap last lastNonempty
    have step : WidthFeasibleClosingStep paths initial L pair.1 pair.2 t.x t.y := by
      rw [← row]
      rcases other with h | h
      · rw [← h]
        exact ⟨firstDifferent, close, _, _, lastDifferent.symm, legsDifferent.symm,
          Or.inl ⟨first,firstGap,last,lastGap⟩⟩
      · rw [← h]
        exact ⟨lastDifferent, close, _, _, firstDifferent.symm, legsDifferent,
          Or.inr ⟨first,firstGap,last,lastGap⟩⟩
    unfold TriangleShiftPattern.closingPhases shiftedCrossingPhases at crosses
    split_ifs at crosses with long
    · exact ⟨by simpa only [row] using long, t.x, t.y, step,
        by simpa only [row] using (mem_filter.mp crosses).2⟩
    · exact (notMem_empty _ crosses).elim

theorem exists_shifted_residual_pairs_with_joint_pair_budget
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L) (enough : 3 ≤ Fintype.card I)
    (cutWeight pairWeight : ℕ) (initial : Finset (I × V)) :
    ∃ offset : I → Fin L,
      let cuts := shiftedRankCuts (fun i => (paths i).length) offset
      let pieces := packedPathPiece indexes cuts
      let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
      L^3*(cutWeight*cuts.card+pairWeight*(splitCyclicTriangleRowPairs paths kept (·.fst)).card) ≤
        L^2*(cutWeight*(∑ i, if L < (paths i).length then (paths i).length-1 else 0))+
          pairWeight*survivingPairJointPhaseCharge paths L initial := by
  classical
  let active (offset : I → Fin L) :=
    let cuts := shiftedRankCuts (fun i => (paths i).length) offset
    let pieces := packedPathPiece indexes cuts
    let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
    splitCyclicTriangleRowPairs paths kept (·.fst)
  let cap := survivingPairJointPhaseCost paths L initial
  apply exists_shifted_offsets_with_pair_count_caps positive enough (fun i => (paths i).length)
    cutWeight pairWeight active cap
  intro pair
  let events := survivingPairShiftPatterns paths L initial pair
  have covered (t : TriangleShiftPattern I V) (on : t ∈ events) (offset : I → Fin L)
      (closing : offset t.closing ∈ t.closingPhases paths L) :
      offset pair.1 ∈ survivingPairClosingPhases paths L initial pair := by
    have row := (mem_filter.mp on).2.1
    exact mem_biUnion.mpr ⟨t,on,row ▸ closing⟩
  have distinct (t : TriangleShiftPattern I V) (on : t ∈ events) :
      t.closing ≠ t.first ∧ t.closing ≠ t.second ∧ t.first ≠ t.second := by
    have h := (mem_filter.mp (mem_filter.mp on).1).2
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  refine (card_le_card ?_).trans (shifted_pair_active_phase_count_le enough pair.1
    (survivingPairClosingPhases paths L initial pair) events TriangleShiftPattern.closing
    TriangleShiftPattern.first TriangleShiftPattern.second (fun t => t.closingPhases paths L)
    (fun t => t.firstPhases paths L) (fun t => t.secondPhases paths L) distinct
    (fun t on offset h _ _ => covered t on offset h))
  intro offset inside
  obtain ⟨_, tri, row, other⟩ := mem_filter.mp (mem_filter.mp inside).2
  let t : TriangleShiftPattern I V :=
    ⟨tri.closingEndPiece.fst, tri.firstPiece.fst, tri.secondPiece.fst, tri.x, tri.y, tri.z⟩
  obtain ⟨on, closes, first, last⟩ := mem_filter.mp
    (tri.to_active_shift_pattern indexes ordered simple positive offset initial)
  have carried : t.first = pair.2 ∨ t.second = pair.2 := other.elim
    (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  exact mem_filter.mpr ⟨mem_univ _, t,
    mem_filter.mpr ⟨on,row.symm,carried,⟨_,first⟩,⟨_,last⟩⟩, closes, first, last⟩

theorem regularization_list_frozen_full_seven_of_joint_pair_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+survivingPairJointPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_seven_of_scaled_pair_budget paths simple (@unique)
    free hn hp dense long initial (fun L => survivingPairJointPhaseCharge paths L initial)
    (fun {_} positive three => exists_shifted_residual_pairs_with_joint_pair_budget
      (originalPackedPathRanksOfUnique paths simple (@unique)) (fun _ _ => rfl) simple positive three
      (62*(∑ i, (paths i).length)) (117*p) initial)
    span

theorem regularization_literal_frozen_full_seven_of_joint_pair_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+survivingPairJointPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_joint_pair_budget paths simple (@unique)
        free hn hp dense long initial span

end OnlineReachabilityPreservers
