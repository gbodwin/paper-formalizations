import OnlineReachabilityPreservers.FullSevenExactSharedLegUnion

/-! Use the exact shared-leg pair count in the masked contact budget. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]

private noncomputable def boundedExactSharedLegPairCharge (paths : I → List V) {L : ℕ}
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (cell : I × V)
    (phase : Fin L) (pair : I × I) : ℕ :=
  min (conditionalSharedLegPairCharge paths (patterns pair) pair.2 phase)
    (exactSharedLegPairCharge paths (patterns pair) cell.1 pair.2 phase)

noncomputable def conditionalExactSharedLegContactCharge (paths : I → List V) {L : ℕ}
    (patterns : I × I → Finset (TriangleShiftPattern I V))
    (cell : I × V) (phase : Fin L) : ℕ := by
  classical
  exact min (if phase ∈ contactPhaseEnvelopeFor paths
      (fun pair => pairShiftEventPhases paths L (patterns pair)) cell then L^2 else 0)
    (∑ pair ∈ contactsPairGroup paths cell, boundedExactSharedLegPairCharge paths patterns cell phase pair)

omit [Fintype V] in
theorem conditionalExactSharedLegContactCharge_le (paths : I → List V) {L : ℕ}
    (patterns : I × I → Finset (TriangleShiftPattern I V)) (cell : I × V) (phase : Fin L) :
    conditionalExactSharedLegContactCharge paths patterns cell phase ≤
      conditionalSharedLegContactCharge paths patterns cell phase := by
  classical
  unfold conditionalExactSharedLegContactCharge
  apply min_le_min le_rfl
  exact sum_le_sum (fun _ _ => min_le_left _ _)

theorem conditional_contact_active_phase_count_le_with_exact_shared_leg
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
      L^(Fintype.card I-3) * conditionalExactSharedLegContactCharge paths patterns cell phase := by
  classical
  refine conditional_contact_active_phase_count_le_of_pair_caps paths enough cell phase patterns active
    (boundedExactSharedLegPairCharge paths patterns cell phase) (fun pair t on => (roles pair t on).1) ?_ events
  intro pair assigned
  have row := pairClosingContact_fst (mem_filter.mp assigned).2
  let onPair := (univ : Finset (I → Fin L)).filter fun offset =>
    offset cell.1 = phase ∧ pair ∈ active offset
  by_cases different : cell.1 ≠ pair.2
  · let realized := (univ : Finset (I → Fin L)).filter fun offset =>
      offset cell.1 = phase ∧ ∃ t ∈ patterns pair,
        offset t.closing ∈ t.closingPhases paths L ∧
        offset t.first ∈ t.firstPhases paths L ∧ offset t.second ∈ t.secondPhases paths L
    have contained : onPair ⊆ realized := by
      intro offset on
      obtain ⟨_,fixed,inPair⟩ := mem_filter.mp on
      exact mem_filter.mpr ⟨mem_univ _,fixed,events offset fixed pair assigned inPair⟩
    have realizedRoles (t : TriangleShiftPattern I V) (on : t ∈ patterns pair) :
        t.closing = cell.1 ∧ cell.1 ≠ t.first ∧ cell.1 ≠ t.second ∧
          t.first ≠ t.second ∧ (t.first = pair.2 ∨ t.second = pair.2) := by
      obtain ⟨closes, first, last, distinct, leg⟩ := roles pair t on
      have into := closes.trans row
      exact ⟨into,into ▸ first,into ▸ last,distinct,leg⟩
    have earlier : realized.card ≤ L^(Fintype.card I-3)*
        conditionalSharedLegPairCharge paths (patterns pair) pair.2 phase :=
      conditional_pair_active_phase_count_le_with_shared_leg paths enough different (patterns pair)
        (fun t on => let h := realizedRoles t on;
          ⟨h.1,h.1.symm ▸ h.2.1,h.1.symm ▸ h.2.2.1,h.2.2.2.1⟩)
        (fun t on => (realizedRoles t on).2.2.2.2) phase
    have tighter : realized.card ≤ L^(Fintype.card I-3)*
        exactSharedLegPairCharge paths (patterns pair) cell.1 pair.2 phase := calc
      _ = _ := card_shared_leg_active_at_fixed_closing_phase paths different phase (patterns pair) realizedRoles
      _ ≤ _ := exactSharedLegConditionalCount_le_scaled_charge paths positive (patterns pair) cell.1 pair.2 phase
    change onPair.card ≤ _
    unfold boundedExactSharedLegPairCharge
    rw [mul_min]
    exact (card_le_card contained).trans (le_min earlier tighter)
  · have none : onPair = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro offset on
      obtain ⟨_,fixed,inPair⟩ := mem_filter.mp on
      obtain ⟨t,listed,_⟩ := events offset fixed pair assigned inPair
      obtain ⟨atRow,first,last,_,leg⟩ := roles pair t listed
      have same := atRow.trans (row.trans (not_ne_iff.mp different))
      exact leg.elim (fun eq => first (same.trans eq.symm)) (fun eq => last (same.trans eq.symm))
    change onPair.card ≤ _
    rw [none, card_empty]
    exact Nat.zero_le _

noncomputable def maskedExactSharedLegPhaseCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) : ℕ :=
  maskedPhaseChargeFromContactCaps paths (conditionalExactSharedLegContactCharge (L := L) paths) initial

theorem maskedExactSharedLegPhaseCharge_le_maskedSharedLeg (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) :
    maskedExactSharedLegPhaseCharge paths L initial ≤ maskedSharedLegPhaseCharge paths L initial :=
  maskedPhaseChargeFromContactCaps_mono paths _ _ initial
    (fun i phase _ v => conditionalExactSharedLegContactCharge_le paths _ (i,v) phase)

theorem regularization_list_frozen_full_seven_of_masked_exact_shared_leg_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (budget : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+maskedExactSharedLegPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_weighted_repeat_phase_budget paths simple
    (@unique) free hn hp dense long initial (fun L => maskedExactSharedLegPhaseCharge paths L initial) ?_ budget
  dsimp only
  intro positive enough
  exact exists_shifted_masked_contacts_with_minimized_conditional_caps
    (originalPackedPathRanksOfUnique paths simple (@unique)) (fun _ _ => rfl)
    simple (@unique) free positive enough initial (62*(∑ i, (paths i).length)) (117*p)
    (conditionalExactSharedLegContactCharge paths)
    (fun cell phase patterns active roles events =>
      conditional_contact_active_phase_count_le_with_exact_shared_leg paths positive enough cell phase
        patterns active roles events)

theorem regularization_literal_frozen_full_seven_of_masked_exact_shared_leg_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (initial : Finset (Fin p × Fin n))
    (budget : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+maskedExactSharedLegPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_masked_exact_shared_leg_budget paths simple (@unique)
        free hn hp dense long initial budget

end OnlineReachabilityPreservers
