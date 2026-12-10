import OnlineReachabilityPreservers.HalfFiveMaximalOppositeMarks
import OnlineReachabilityPreservers.HalfFiveProtectedDynamicRepair

/-! The canonical marks suffice for the protected-mass regularization test. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

/-- The canonical assignment leaves a sublist of the incidences left
unmarked by any compatible assignment. -/
theorem unmarkedOppositeRows_maximal_sublist {rows : Fin p → List V}
    {marks : Fin p → V → Option (Fin p)} (matched : MarkedOppositeCohorts rows marks) (i : Fin p) :
    (unmarkedOppositeRows rows (maximalCompatibleOppositeMarks rows) i).Sublist
      (unmarkedOppositeRows rows marks i) := by
  let canonical := maximalCompatibleOppositeMarks rows
  have wasUnmarked {x : V} (h : canonical i x = Option.none) : marks i x = Option.none := by
    by_contra marked
    exact maximalCompatibleOppositeMarks_marks_of_compatible matched marked h
  have filter : (rows i).filter (fun x => decide (canonical i x = none)) =
      ((rows i).filter (fun x => decide (marks i x = none))).filter (fun x => decide (canonical i x = none)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases unmarked : canonical i x = Option.none
    · simp [unmarked,wasUnmarked unmarked]
    · simp [unmarked]
  change ((rows i).filter (fun x => decide (canonical i x = none))).Sublist _
  rw [filter]
  exact List.filter_sublist

omit [Fintype V] in
private theorem orderedOppositePairs_mono_of_sublist {rows kept : Fin p → List V}
    (simple : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i)) :
    orderedOppositePairs kept ⊆ orderedOppositePairs rows := by
  intro a on
  obtain ⟨x,early,y,steps⟩ := mem_orderedOppositePairs.mp on
  have lift {i v w} (h : Before kept i v w) : Before rows i v w := listBefore_of_sublist (simple i) (sub i) h
  exact mem_orderedOppositePairs.mpr ⟨x,early,y,steps.imp
    (fun h => ⟨lift h.1,lift h.2⟩) (fun h => ⟨lift h.1,lift h.2⟩)⟩

/-- Adding protection cannot increase the opposite overlap lengths in
the unmarked sublists. -/
theorem unmarkedOppositeRows_maximal_short {rows : Fin p → List V}
    (simple : ∀ i, (rows i).Nodup) {marks : Fin p → V → Option (Fin p)}
    (matched : MarkedOppositeCohorts rows marks) {q : ℕ}
    (short : ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
      ((unmarkedOppositeRows rows marks a.1).toFinset ∩ (unmarkedOppositeRows rows marks a.2).toFinset).card ≤ q) :
    ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows (maximalCompatibleOppositeMarks rows)),
      ((unmarkedOppositeRows rows (maximalCompatibleOppositeMarks rows) a.1).toFinset ∩
        (unmarkedOppositeRows rows (maximalCompatibleOppositeMarks rows) a.2).toFinset).card ≤ q := by
  intro a on
  have residualSimple (i : Fin p) : (unmarkedOppositeRows rows marks i).Nodup :=
    List.filter_sublist.nodup (simple i)
  have sub := unmarkedOppositeRows_maximal_sublist matched
  have incl (i : Fin p) : (unmarkedOppositeRows rows (maximalCompatibleOppositeMarks rows) i).toFinset ⊆
      (unmarkedOppositeRows rows marks i).toFinset := by
    intro x on
    exact List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp on))
  exact (card_le_card (inter_subset_inter (incl a.1) (incl a.2))).trans
    (short a (orderedOppositePairs_mono_of_sublist residualSimple sub on))

/-- The protected-mass test is feasible for some assignment exactly
when it passes for the canonical compatible marking. -/
theorem exists_protected_mass_budget_iff_maximal_marks (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) :
    let M := ∑ i, (rows i).length
    let pays := fun marks : Fin p → V → Option (Fin p) =>
      let P := protectedIncidenceCount rows marks
      19*M ≤ 100*P ∨ ∃ q : ℕ, 38*q*M ≤ 5*M+200*(q+2)*P ∧
        ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
          ((unmarkedOppositeRows rows marks a.1).toFinset ∩ (unmarkedOppositeRows rows marks a.2).toFinset).card ≤ q+2
    (∃ marks, MarkedOppositeCohorts rows marks ∧ pays marks) ↔ pays (maximalCompatibleOppositeMarks rows) := by
  dsimp only
  constructor
  · rintro ⟨marks,matched,budget⟩
    have more := protectedIncidenceCount_le_maximalCompatibleOppositeMarks matched
    rcases budget with enough | ⟨q,paid,short⟩
    · exact Or.inl (enough.trans (Nat.mul_le_mul_left _ more))
    · exact Or.inr ⟨q,paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ more) _),
        unmarkedOppositeRows_maximal_short simple matched short⟩
  · intro paid
    exact ⟨_,maximalCompatibleOppositeMarks_compatible rows,paid⟩


omit [Fintype V] in
private theorem sum_orderedOppositePairs_overlapWeight_le_of_sublist {rows kept : Fin p → List V}
    (simple : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (weight : ℕ → ℕ) (mono : Monotone weight) :
    (∑ a ∈ orderedOppositePairs kept, weight (((kept a.1).toFinset ∩ (kept a.2).toFinset).card)) ≤
      ∑ a ∈ orderedOppositePairs rows, weight (((rows a.1).toFinset ∩ (rows a.2).toFinset).card) := by
  have incl (i : Fin p) : (kept i).toFinset ⊆ (rows i).toFinset := by
    intro x on
    exact List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp on))
  calc
    _ ≤ ∑ a ∈ orderedOppositePairs kept, weight (((rows a.1).toFinset ∩ (rows a.2).toFinset).card) := by
      apply sum_le_sum
      intro a _
      exact mono (card_le_card (inter_subset_inter (incl a.1) (incl a.2)))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (orderedOppositePairs_mono_of_sublist simple sub) (fun _ _ _ => Nat.zero_le _)

omit [Fintype V] in
/-- Restricting ordered rows can only decrease the amount of opposite
shared-label excess beyond two. -/
theorem oppositePairOverlapExcess_le_of_sublist {rows kept : Fin p → List V}
    (simple : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i)) :
    oppositePairOverlapExcess kept ≤ oppositePairOverlapExcess rows :=
  sum_orderedOppositePairs_overlapWeight_le_of_sublist simple sub (· - 2) (fun _ _ le =>
    Nat.sub_le_sub_right le 2)

/-- The canonical compatible marking also minimizes the amount of
unmarked opposite overlap excess that the budget must pay for. -/
theorem exists_unmarked_overlap_excess_budget_iff_maximal_marks (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) :
    let M := ∑ i, (rows i).length
    let pays := fun marks : Fin p → V → Option (Fin p) =>
      20*oppositePairOverlapExcess (unmarkedOppositeRows rows marks) ≤ M+80*protectedIncidenceCount rows marks
    (∃ marks, MarkedOppositeCohorts rows marks ∧ pays marks) ↔ pays (maximalCompatibleOppositeMarks rows) := by
  dsimp only
  constructor
  · rintro ⟨marks,matched,paid⟩
    have residualSimple (i : Fin p) : (unmarkedOppositeRows rows marks i).Nodup :=
      List.filter_sublist.nodup (simple i)
    have less := oppositePairOverlapExcess_le_of_sublist residualSimple (unmarkedOppositeRows_maximal_sublist matched)
    have more := protectedIncidenceCount_le_maximalCompatibleOppositeMarks matched
    exact (Nat.mul_le_mul_left 20 less).trans (paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 80 more) _))
  · intro paid
    exact ⟨_,maximalCompatibleOppositeMarks_compatible rows,paid⟩

omit [Fintype V] in
/-- When a row loses its last unmarked cell, the newly protected mass
on that row is enough to replace its nonempty-row credit. -/
theorem nonemptyCredit_le_of_more_marks (rows : Fin p → List V)
    (old new : Fin p → V → Option (Fin p))
    (more : ∀ i x, new i x = none → old i x = none) :
    4*protectedIncidenceCount rows old+3*unmarkedNonemptyRowCount rows old ≤
      4*protectedIncidenceCount rows new+3*unmarkedNonemptyRowCount rows new := by
  unfold protectedIncidenceCount unmarkedNonemptyRowCount
  rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let protectedHere (m : Fin p → V → Option (Fin p)) := (rows i).toFinset.filter fun x => m i x ≠ none
  have sub : protectedHere old ⊆ protectedHere new := by
    intro x on
    obtain ⟨mem,mark⟩ := mem_filter.mp on
    exact mem_filter.mpr ⟨mem,fun absent => mark (more i x absent)⟩
  have cardLe := card_le_card sub
  have live (m : Fin p → V → Option (Fin p)) :
      unmarkedOppositeRows rows m i ≠ [] ↔ ∃ x ∈ rows i, m i x = none := by
    have member (x : V) : x ∈ unmarkedOppositeRows rows m i ↔ x ∈ rows i ∧ m i x = none := by
      simp [unmarkedOppositeRows]
    constructor
    · intro nonempty
      cases h : unmarkedOppositeRows rows m i with
      | nil => exact (nonempty h).elim
      | cons x xs =>
        have on := (member x).mp (h.symm ▸ List.mem_cons_self)
        exact ⟨x,on.1,on.2⟩
    · rintro ⟨x,on,absent⟩ h
      have present := (member x).mpr ⟨on,absent⟩
      simp only [h,List.not_mem_nil] at present
  by_cases oldLive : unmarkedOppositeRows rows old i = [] <;>
    by_cases newLive : unmarkedOppositeRows rows new i = []
  · simp only [oldLive,newLive,ite_true,mul_zero,add_zero]
    exact Nat.mul_le_mul_left _ cardLe
  · simp only [oldLive,newLive,ite_true,ite_false,mul_zero,mul_one,add_zero]
    exact (Nat.mul_le_mul_left _ cardLe).trans (Nat.le_add_right _ _)
  · obtain ⟨x,on,absent⟩ := (live old).mp oldLive
    have next : x ∈ protectedHere new := mem_filter.mpr ⟨List.mem_toFinset.mpr on,
      fun no => ((live new).mpr ⟨x,on,no⟩) newLive⟩
    have prior : x ∉ protectedHere old := fun h => (mem_filter.mp h).2 absent
    have strict := card_lt_card (ssubset_of_subset_of_ne sub (fun h => prior (h.symm ▸ next)))
    simp only [oldLive,newLive,ite_true,ite_false,mul_zero,mul_one,add_zero]
    change 4*(protectedHere old).card+3 ≤ 4*(protectedHere new).card
    omega
  · simp only [oldLive,newLive,ite_false,mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ cardLe) _

/-- The canonical marks pay the nonempty-row credit budget whenever a
compatible marking pays it. -/
theorem exists_nonempty_credit_budget_iff_maximal_marks (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) :
    let M := ∑ i, (rows i).length
    let pays := fun marks : Fin p → V → Option (Fin p) =>
      20*oppositePairOverlapExcess (unmarkedOppositeRows rows marks) ≤
        M+80*protectedIncidenceCount rows marks+60*unmarkedNonemptyRowCount rows marks
    (∃ marks, MarkedOppositeCohorts rows marks ∧ pays marks) ↔ pays (maximalCompatibleOppositeMarks rows) := by
  dsimp only
  constructor
  · rintro ⟨marks,matched,paid⟩
    have residualSimple (i : Fin p) : (unmarkedOppositeRows rows marks i).Nodup :=
      List.filter_sublist.nodup (simple i)
    have less := oppositePairOverlapExcess_le_of_sublist residualSimple (unmarkedOppositeRows_maximal_sublist matched)
    have more := nonemptyCredit_le_of_more_marks rows marks (maximalCompatibleOppositeMarks rows)
      (fun i x none => by_contra fun present => maximalCompatibleOppositeMarks_marks_of_compatible matched present none)
    have comparison := Nat.mul_le_mul_left 20 more
    omega
  · intro paid
    exact ⟨_,maximalCompatibleOppositeMarks_compatible rows,paid⟩

omit [Fintype V] in
/-- Restricting ordered rows can only decrease the actual initial charge. -/
theorem oppositePairOverlapPotential_le_of_sublist {rows kept : Fin p → List V}
    (simple : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i)) :
    oppositePairOverlapPotential kept ≤ oppositePairOverlapPotential rows :=
  sum_orderedOppositePairs_overlapWeight_le_of_sublist simple sub (· - 1) (fun _ _ le =>
    Nat.sub_le_sub_right le 1)

/-- The canonical compatible marking pays the initial-charge test exactly
when some compatible marking pays it. -/
theorem exists_initial_potential_budget_iff_maximal_marks (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) :
    let M := ∑ i, (rows i).length
    let pays := fun marks : Fin p → V → Option (Fin p) =>
      let residual := unmarkedOppositeRows rows marks
      let F := oppositePairOverlapPotential residual
      let E := oppositePairOverlapExcess residual
      100*F ≤ 81*M ∨ 60*F+20*E ≤ 61*M+20*protectedIncidenceCount rows marks
    (∃ marks, MarkedOppositeCohorts rows marks ∧ pays marks) ↔ pays (maximalCompatibleOppositeMarks rows) := by
  dsimp only
  constructor
  · rintro ⟨marks,matched,paid⟩
    have residualSimple (i : Fin p) : (unmarkedOppositeRows rows marks i).Nodup :=
      List.filter_sublist.nodup (simple i)
    have sub := unmarkedOppositeRows_maximal_sublist matched
    have potential := oppositePairOverlapPotential_le_of_sublist residualSimple sub
    have excess := oppositePairOverlapExcess_le_of_sublist residualSimple sub
    have protectedMass := protectedIncidenceCount_le_maximalCompatibleOppositeMarks matched
    exact paid.imp (by omega) (by omega)
  · intro paid
    exact ⟨_,maximalCompatibleOppositeMarks_compatible rows,paid⟩

end OnlineReachabilityPreservers
