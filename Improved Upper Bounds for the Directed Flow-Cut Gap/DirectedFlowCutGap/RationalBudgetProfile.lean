import DirectedFlowCutGap.RationalStrictBudget

/-! Compress a finite union of upward budget tests to one rational cutover.
At equal cutovers, either inclusive test makes the union inclusive. -/
namespace DirectedFlowCutGap.RationalBudgetProfile

open RationalStrictBudget (Threshold)

private def join (left right : Threshold) : Threshold :=
  if left.value < right.value then left
  else if right.value < left.value then right
  else ⟨left.value, left.includesEndpoint || right.includesEndpoint⟩

private theorem admits_mono_endpoint {left right : Threshold} {W : ℝ}
    (earlier : left.value < right.value) (can : right.admits W) : left.admits W := by
  have ordered : (left.value : ℝ) < (right.value : ℝ) := by exact_mod_cast earlier
  exact Or.inl (ordered.trans_le (can.elim le_of_lt (fun equal => equal.2.le)))

private theorem join_admits (left right : Threshold) (W : ℝ) :
    (join left right).admits W ↔ left.admits W ∨ right.admits W := by
  by_cases earlier : left.value < right.value
  · rw [join, ite_eq_left earlier]
    exact ⟨Or.inl, fun h => h.elim id (admits_mono_endpoint earlier)⟩
  · by_cases later : right.value < left.value
    · rw [join, ite_eq_right earlier, ite_eq_left later]
      exact ⟨Or.inr, fun h => h.elim (admits_mono_endpoint later) id⟩
    · have equal : left.value = right.value := le_antisymm (le_of_not_gt later) (le_of_not_gt earlier)
      rw [join, ite_eq_right earlier, ite_eq_right later]
      simp only [Threshold.admits, Bool.or_eq_true, ← equal]
      tauto

def least : List Threshold → Option Threshold
  | [] => none
  | head :: rest => some ((least rest).elim head (join head))

theorem least_admits (records : List Threshold) (W : ℝ) :
    (∃ found, least records = some found ∧ found.admits W) ↔ ∃ t ∈ records, t.admits W := by
  induction records with
  | nil => simp [least]
  | cons head rest ih =>
    cases reduced : least rest with
    | none =>
      have absent : ¬ ∃ t ∈ rest, t.admits W := fun h => by
        obtain ⟨t, eq, _⟩ := ih.mpr h
        simp [reduced] at eq
      simp [least, reduced, List.mem_cons, absent]
    | some tail =>
      have same : tail.admits W ↔ ∃ t ∈ rest, t.admits W := by simpa only [reduced, Option.some.injEq,
        exists_eq_left'] using ih
      simp only [least, reduced, Option.elim_some, Option.some.injEq, exists_eq_left', join_admits, same]
      constructor
      · rintro (can | ⟨t, member, can⟩)
        · exact ⟨head, List.mem_cons_self, can⟩
        · exact ⟨t, List.mem_cons_of_mem _ member, can⟩
      · rintro ⟨t, member, can⟩
        rcases List.mem_cons.mp member with rfl | present
        · exact Or.inl can
        · exact Or.inr ⟨t, present, can⟩

def admitsRational (record : Option Threshold) (W : ℚ) : Bool :=
  record.elim false fun t => decide (t.value < W ∨ t.includesEndpoint = true ∧ t.value = W)

theorem admitsRational_spec (record : Option Threshold) (W : ℚ) :
    admitsRational record W = true ↔ ∃ t, record = some t ∧ t.admits (W : ℝ) := by
  cases record with
  | none => simp [admitsRational]
  | some t =>
    simp only [admitsRational, Option.elim_some, decide_eq_true_eq, Option.some.injEq, exists_eq_left', Threshold.admits]
    exact_mod_cast Iff.rfl

theorem least_value_mem {records : List Threshold} {t : Threshold} (found : least records = some t) :
    ∃ s ∈ records, s.value = t.value := by
  induction records generalizing t with
  | nil => simp [least] at found
  | cons head rest ih =>
    cases reduced : least rest with
    | none =>
      have same : head = t := by simpa only [least, reduced, Option.elim_none, Option.some.injEq] using found
      exact ⟨head, List.mem_cons_self, congrArg Threshold.value same⟩
    | some tail =>
      have same : join head tail = t := by simpa only [least, reduced, Option.elim_some, Option.some.injEq] using found
      rw [← same]
      unfold join
      split
      · exact ⟨head, List.mem_cons_self, rfl⟩
      · split
        · obtain ⟨s, listed, eq⟩ := ih reduced
          exact ⟨s, List.mem_cons_of_mem _ listed, eq⟩
        · exact ⟨head, List.mem_cons_self, rfl⟩

private theorem value_le_of_subset {left right : Threshold} (lo : 0 ≤ left.value) (hi : 0 ≤ right.value)
    (subset : ∀ W : ℚ, 0 ≤ W → admitsRational (some left) W = true → admitsRational (some right) W = true) :
    right.value ≤ left.value := by
  by_contra! reversed
  let W := (left.value + right.value) / 2
  have nonnegative : 0 ≤ W := by dsimp [W]; linarith only [lo, hi]
  have after : left.value < W := by dsimp [W]; linarith
  have before : W < right.value := by dsimp [W]; linarith
  have yes : admitsRational (some left) W = true := by simp [admitsRational, after]
  have no : admitsRational (some right) W = false := by
    simp [admitsRational, not_lt_of_ge before.le, before.ne']
  have accepted := subset W nonnegative yes
  rw [no] at accepted
  exact Bool.false_ne_true accepted

theorem eq_of_admitsRational {left right : Option Threshold}
    (leftNonnegative : ∀ t ∈ left, 0 ≤ t.value) (rightNonnegative : ∀ t ∈ right, 0 ≤ t.value)
    (agree : ∀ W : ℚ, 0 ≤ W → admitsRational left W = admitsRational right W) : left = right := by
  cases left with
  | none =>
    cases right with
    | none => rfl
    | some t =>
      have sign := rightNonnegative t (by simp)
      have same := agree (t.value + 1) (by positivity)
      have after : t.value < t.value + 1 := by linarith
      simp [admitsRational, after] at same
  | some l =>
    cases right with
    | none =>
      have sign := leftNonnegative l (by simp)
      have same := agree (l.value + 1) (by positivity)
      have after : l.value < l.value + 1 := by linarith
      simp [admitsRational, after] at same
    | some r =>
      have lo := leftNonnegative l (by simp)
      have hi := rightNonnegative r (by simp)
      have value : r.value = l.value := le_antisymm
        (value_le_of_subset lo hi fun W nonnegative test => (agree W nonnegative).symm.trans test)
        (value_le_of_subset hi lo fun W nonnegative test => (agree W nonnegative).trans test)
      have accepts := agree l.value lo
      have flag : l.includesEndpoint = r.includesEndpoint := by
        cases p : l.includesEndpoint <;> cases q : r.includesEndpoint <;>
          simp [admitsRational, value, p, q] at accepts ⊢
      congr 1
      cases l
      cases r
      cases value
      cases flag
      rfl

end DirectedFlowCutGap.RationalBudgetProfile
