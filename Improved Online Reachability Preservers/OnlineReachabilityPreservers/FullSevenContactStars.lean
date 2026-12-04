import OnlineReachabilityPreservers.FullContiguousWalkNormalForms
import OnlineReachabilityPreservers.FullSevenExactContactUnion

/-! At a fixed contact, distinct supporting centers use disjoint phase
coordinates. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [DecidableEq V] {paths : I → List V}

private theorem no_competing_two_step (short : NoShortOtherRowWalk paths 3)
    {r a b : I} {x y z : V} (aOff : a ≠ r) (bOff : b ≠ r)
    (river : Before paths r x z) (first : Before paths a x y)
    (second : Before paths b y z) : False := by
  have walk : OtherRowWalk paths r x z 2 :=
    ⟨fun j => [x, y, z].getD j z, fun j => [a, b].getD j b, rfl, rfl, by
      intro j bound
      interval_cases j
      · exact ⟨aOff, first⟩
      · exact ⟨bOff, second⟩⟩
  exact (short (by decide) river).false walk

/-- A triangle with a specified closing contact, normalized so that
the center is the supporting row through the selected contact. -/
structure ContactTriangleWitness (paths : I → List V) (h : I) (v : V) where
  center : I
  leaf : I
  other : V
  corner : V
  hCenter : h ≠ center
  hLeaf : h ≠ leaf
  legDistinct : center ≠ leaf
  steps : (Before paths h v other ∧ Before paths leaf other corner ∧ Before paths center corner v) ∨
    (Before paths h other v ∧ Before paths center v corner ∧ Before paths leaf corner other)

variable {h : I} {v : V}

private theorem ContactTriangleWitness.center_at_contact (t : ContactTriangleWitness paths h v) :
    v ∈ paths h ∧ v ∈ paths t.center :=
  t.steps.elim (fun s => ⟨s.1.1,s.2.2.2.1⟩) (fun s => ⟨s.1.2.1,s.2.1.1⟩)

private theorem ContactTriangleWitness.leaf_at_other (t : ContactTriangleWitness paths h v) :
    t.other ∈ paths h ∧ t.other ∈ paths t.leaf ∧ t.other ≠ v :=
  t.steps.elim (fun s => ⟨s.1.2.1,s.2.1.1,(listBefore_ne s.1).symm⟩)
    (fun s => ⟨s.1.1,s.2.2.2.1,listBefore_ne s.1⟩)

private theorem ContactTriangleWitness.center_ne_other_leaf
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (t u : ContactTriangleWitness paths h v) : t.center ≠ u.leaf := by
  intro same
  obtain ⟨onH, onCenter⟩ := t.center_at_contact
  obtain ⟨onH', onLeaf, apart⟩ := u.leaf_at_other
  exact apart (unique u.hLeaf onH' onLeaf onH (same ▸ onCenter))

/-- Distinct centers at a fixed contact have no shared supporting
row. A common leaf would give a competing two-step comparison. -/
theorem ContactTriangleWitness.disjoint_supports
    [DecidableEq I]
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 3) (t u : ContactTriangleWitness paths h v)
    (separate : t.center ≠ u.center) :
    Disjoint ({t.center, t.leaf} : Finset I) {u.center, u.leaf} := by
  apply disjoint_left.mpr
  intro row onT onU
  have tCases : row = t.center ∨ row = t.leaf := by simpa only [mem_insert, mem_singleton] using onT
  have uCases : row = u.center ∨ row = u.leaf := by simpa only [mem_insert, mem_singleton] using onU
  rcases tCases with m | m <;> rcases uCases with n | n
  · exact separate (m.symm.trans n)
  · exact t.center_ne_other_leaf (@unique) u (m.symm.trans n)
  · exact u.center_ne_other_leaf (@unique) t (n.symm.trans m)
  have same := m.symm.trans n
  have short := noShortOtherRowWalk_of_fullFree_unique_le_six paths (@unique) free (by decide)
  obtain ⟨tH, tLeaf, _⟩ := t.leaf_at_other
  obtain ⟨uH, uLeaf, _⟩ := u.leaf_at_other
  have equalOther := unique t.hLeaf tH tLeaf uH (same.symm ▸ uLeaf)
  rcases t.steps with ⟨tClose, tLeg, tCenter⟩ | ⟨tClose, tCenter, tLeg⟩ <;>
    rcases u.steps with ⟨uClose, uLeg, uCenter⟩ | ⟨uClose, uCenter, uLeg⟩
  · have different : t.corner ≠ u.corner := by
      intro equal
      exact listBefore_ne tCenter
        (unique separate tCenter.1 (equal ▸ uCenter.1) tCenter.2.1 uCenter.2.1)
    rcases listBefore_total tLeg.2.1 (same.symm ▸ uLeg.2.1) different with before | after
    · exact no_competing_two_step short t.legDistinct.symm separate.symm tCenter before uCenter
    · exact no_competing_two_step short u.legDistinct.symm separate uCenter (same ▸ after) tCenter
  · rw [← equalOther] at uClose
    exact lt_asymm tClose.2.2 uClose.2.2
  · rw [← equalOther] at uClose
    exact lt_asymm tClose.2.2 uClose.2.2
  · have different : t.corner ≠ u.corner := by
      intro equal
      exact listBefore_ne tCenter
        (unique separate tCenter.1 uCenter.1 tCenter.2.1 (equal ▸ uCenter.2.1))
    rcases listBefore_total tLeg.1 (same.symm ▸ uLeg.1) different with before | after
    · exact no_competing_two_step short separate (same.symm ▸ u.legDistinct.symm) uCenter tCenter before
    · exact no_competing_two_step short separate.symm (same ▸ t.legDistinct.symm) tCenter uCenter (same ▸ after)

section Masked

variable [LinearOrder I] [Fintype I] [Fintype V]

/-- The row used as the key of an oriented pair is exactly the
supporting row at the selected contact. -/
theorem exists_contactTriangleWitness_of_masked_pair
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {L : ℕ} {initial : Finset (I × V)} {phase : Fin L} {early : TriangleShiftPattern I V → Bool}
    {cell : I × V} {pair : I × I} {t : TriangleShiftPattern I V}
    (inGroup : pair ∈ contactsPairGroup paths cell)
    (on : t ∈ maskedOrientedPairPatterns paths initial phase early pair) :
    ∃ w : ContactTriangleWitness paths cell.1 cell.2, w.center = pair.2 ∧
      ({w.center, w.leaf} : Finset I) = {t.first, t.second} := by
  classical
  have oriented := (mem_filter.mp on).1
  have contact := pattern_oriented_pair_contact (@unique) oriented
  have same := Option.some.inj ((mem_filter.mp inGroup).2.symm.trans contact)
  obtain ⟨row, value⟩ := Prod.mk.inj same
  obtain ⟨core, side⟩ := mem_filter.mp oriented
  obtain ⟨survives, _, _, _, _⟩ := mem_filter.mp core
  obtain ⟨_, first, second, different, close, left, right⟩ := mem_filter.mp survives
  have lift {i : I} {x y : V} (step : Before (erasePieceIncidences paths initial) i x y) :
      Before paths i x y :=
    listBefore_of_sublist (simple i) (erasePieceIncidences_sublist paths initial i) step
  by_cases start : early t
  · simp only [ite_eq_left start] at side value
    rw [row, value]
    refine ⟨⟨t.second, t.first, t.y, t.z, second, first, different.symm,
      Or.inl ⟨lift close,lift left,lift right⟩⟩, side.symm, ?_⟩
    exact pair_comm _ _
  · simp only [ite_eq_right start] at side value
    rw [row, value]
    exact ⟨⟨t.first, t.second, t.x, t.z, first, second, different,
      Or.inr ⟨lift close,lift left,lift right⟩⟩, side.symm, rfl⟩

/-- At a fixed original contact, each pair is the center of a separate
star in the graph of supporting rows. The phase groups can therefore
be chosen by the actual pair. -/
theorem exists_grouping_by_center_of_masked_contacts
    (paths : I → List V)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 3)
    {L : ℕ} (initial : Finset (I × V)) (phase : Fin L)
    (early : TriangleShiftPattern I V → Bool) (cell : I × V) :
    ∃ key : I → I, ∀ pair ∈ contactsPairGroup paths cell,
      ∀ t ∈ maskedOrientedPairPatterns paths initial phase early pair,
        key t.first = pair.2 ∧ key t.second = pair.2 := by
  classical
  let uses (r center : I) := ∃ pair ∈ contactsPairGroup paths cell,
    ∃ t ∈ maskedOrientedPairPatterns paths initial phase early pair,
      pair.2 = center ∧ r ∈ ({t.first, t.second} : Finset I)
  have uniqueCenter {r c c' : I} (one : uses r c) (two : uses r c') : c = c' := by
    obtain ⟨a, inGroup, t, on, atC, used⟩ := one
    obtain ⟨b, inGroup', t', on', atC', used'⟩ := two
    obtain ⟨u, center, support⟩ := exists_contactTriangleWitness_of_masked_pair simple (@unique) inGroup on
    obtain ⟨w, center', support'⟩ := exists_contactTriangleWitness_of_masked_pair simple (@unique) inGroup' on'
    by_contra different
    have separate : u.center ≠ w.center := by simpa only [center, center', atC, atC'] using different
    exact (disjoint_left.mp (ContactTriangleWitness.disjoint_supports (@unique) free u w separate))
      (support ▸ used) (support' ▸ used')
  let key (r : I) : I := if yes : ∃ c, uses r c then Classical.choose yes else r
  have identifies {r center : I} (chosen : uses r center) : key r = center := by
    have one : ∃ c, uses r c := ⟨center, chosen⟩
    change (if yes : ∃ c, uses r c then Classical.choose yes else r) = center
    rw [dite_eq_left one]
    exact uniqueCenter (Classical.choose_spec one) chosen
  refine ⟨key, ?_⟩
  intro pair inGroup t on
  exact ⟨identifies ⟨pair, inGroup, t, on, rfl, by simp⟩, identifies ⟨pair, inGroup, t, on, rfl, by simp⟩⟩

/-- The exact masked contact count factors over the independent
groups indexed by their supporting centers. -/
theorem masked_exact_contact_count_factors_by_supporting_centers
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 3)
    {L : ℕ} (initial : Finset (I × V)) (phase : Fin L)
    (early : TriangleShiftPattern I V → Bool) (cell : I × V) :
    let patterns := maskedOrientedPairPatterns paths initial phase early
    ∃ key : I → I,
      ∃ together : ∀ t ∈ contactShiftPatterns paths patterns cell, key t.first = key t.second,
      (∀ pair ∈ contactsPairGroup paths cell,
        ∀ t ∈ patterns pair, key t.first = pair.2 ∧ key t.second = pair.2) ∧
      exactContactConditionalCount paths patterns cell phase =
        (univ.filter (fun offset : I → Fin L => offset cell.1 = phase)).card -
          ∏ c : I, (trianglePhaseAvoidanceInGroup paths key cell.1 phase
            (contactShiftPatterns paths patterns cell) together c).card := by
  classical
  let patterns := maskedOrientedPairPatterns paths initial phase early
  obtain ⟨key, centered⟩ :=
    exists_grouping_by_center_of_masked_contacts paths simple (@unique) free initial phase early cell
  have together (t : TriangleShiftPattern I V) (on : t ∈ contactShiftPatterns paths patterns cell) :
      key t.first = key t.second := by
    obtain ⟨pair, inGroup, listed⟩ := mem_biUnion.mp on
    exact (centered pair inGroup t listed).1.trans (centered pair inGroup t listed).2.symm
  refine ⟨key, together, centered, exactContactConditionalCount_eq_groups paths key patterns cell phase ?_ together⟩
  intro pair t on
  exact (mem_filter.mp (mem_filter.mp (mem_filter.mp on).1).1).2.1

end Masked

end OnlineReachabilityPreservers
