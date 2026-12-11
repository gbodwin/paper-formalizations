import DirectedFlowCutGap.MonotoneInventoryPruning

/-! A feasible prefix is the only possible minimal completion below that prefix. -/
namespace DirectedFlowCutGap.MinimalInventoryPruning

variable {α : Type} [DecidableEq α]

def completions (selected : Finset α) (remaining : List α) : List (Finset α) :=
  remaining.reverse.sublists.map fun xs => selected ∪ xs.toFinset

theorem completions_cons (selected : Finset α) (edge : α) (tail : List α) :
    completions selected (edge::tail) = completions selected tail ++ completions (insert edge selected) tail := by
  unfold completions
  simp only [List.reverse_cons,List.sublists_concat,List.map_append,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro xs _
  ext e
  simp only [Finset.mem_union,List.mem_toFinset,List.mem_append,List.mem_singleton,Finset.mem_insert]
  tauto

theorem accepted_only (minimum : Finset α → Bool) (selected : Finset α) (remaining : List α)
    (separate : Disjoint selected remaining.toFinset)
    (reject : ∀ X, selected ⊆ X → selected ≠ X → minimum X = false) :
    (completions selected remaining).filter minimum = if minimum selected then [selected] else [] := by
  induction remaining with
  | nil => simp [completions,List.filter_cons]
  | cons edge tail ih =>
    have headNew : edge ∉ selected := by
      intro seen
      exact Finset.disjoint_left.mp separate seen (List.mem_toFinset.mpr List.mem_cons_self)
    have tailSeparate : Disjoint selected tail.toFinset := by
      apply Finset.disjoint_left.mpr
      intro e seen listed
      exact Finset.disjoint_left.mp separate seen
        (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp listed)))
    have noIncluded : ((completions (insert edge selected) tail).filter minimum) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro X found
      obtain ⟨chosen,_,rfl⟩ := List.mem_map.mp found
      have subset : selected ⊆ insert edge selected ∪ chosen.toFinset := by
        intro e seen
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem seen)
      have distinct : selected ≠ insert edge selected ∪ chosen.toFinset := by
        intro same
        exact headNew (same ▸ Finset.mem_union_left chosen.toFinset (Finset.mem_insert_self edge selected))
      simp only [reject _ subset distinct,Bool.false_eq_true,not_false_eq_true]
    rw [completions_cons,List.filter_append,ih tailSeparate,noIncluded,List.append_nil]

def visit (check keep : Finset α → Bool) (selected : Finset α) : List α → Bool → Bool → List (Finset α)
  | _,_,false => []
  | _,true,true => if keep selected then [selected] else []
  | [],false,true => []
  | edge::tail,false,true =>
    visit check keep selected tail false (check (selected ∪ tail.toFinset)) ++
      visit check keep (insert edge selected) tail (check (insert edge selected)) true

theorem visit_value (check keep : Finset α → Bool)
    (upward : ∀ X Y : Finset α, X ⊆ Y → check X = true → check Y = true)
    (accepted : ∀ X, keep X = true → check X = true)
    (reject : ∀ X Y, X ⊆ Y → X ≠ Y → check X = true → keep Y = false)
    (selected : Finset α) (remaining : List α) (distinct : remaining.Nodup)
    (separate : Disjoint selected remaining.toFinset) :
    visit check keep selected remaining (check selected) (check (selected ∪ remaining.toFinset)) =
      (completions selected remaining).filter keep := by
  induction remaining generalizing selected with
  | nil =>
    cases selectedFlag : check selected
    · have dropped := Bool.eq_false_of_not_eq_true (fun h => by
        have impossible := accepted selected h
        simp [selectedFlag] at impossible)
      simp [visit,completions,selectedFlag,dropped]
    · simp [visit,completions,selectedFlag,List.filter_cons]
  | cons edge tail ih =>
    cases fullFlag : check (selected ∪ (edge::tail).toFinset)
    · rw [visit]
      symm
      apply List.filter_eq_nil_iff.mpr
      intro X found hkeep
      obtain ⟨chosen,present,rfl⟩ := List.mem_map.mp found
      have covered : chosen.toFinset ⊆ (edge::tail).toFinset := by
        intro e listed
        rw [List.mem_toFinset] at listed ⊢
        exact List.mem_reverse.mp ((List.mem_sublists.mp present).subset listed)
      have impossible : check (selected ∪ (edge::tail).toFinset) = true :=
        upward _ _ (Finset.union_subset_union (fun _ member => member) covered) (accepted _ hkeep)
      simp only [fullFlag,Bool.false_eq_true] at impossible
    · cases selectedFlag : check selected
      · obtain ⟨headAbsent,tailDistinct⟩ := List.nodup_cons.mp distinct
        have excludedSeparate : Disjoint selected tail.toFinset := by
          apply Finset.disjoint_left.mpr
          intro e seen listed
          exact Finset.disjoint_left.mp separate seen
            (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp listed)))
        have includedSeparate : Disjoint (insert edge selected) tail.toFinset := by
          apply Finset.disjoint_left.mpr
          intro e seen listed
          rcases Finset.mem_insert.mp seen with rfl | inSelected
          · exact headAbsent (List.mem_toFinset.mp listed)
          · exact Finset.disjoint_left.mp excludedSeparate inSelected listed
        have includedFlag : check (insert edge selected ∪ tail.toFinset) = true :=
          (congrArg check (MonotoneInventoryPruning.completion_cons selected edge tail)).trans fullFlag
        simp only [visit,completions_cons,List.filter_append]
        rw [← selectedFlag,ih selected tailDistinct excludedSeparate,← includedFlag,
          ih (insert edge selected) tailDistinct includedSeparate]
      · simp only [visit]
        exact (accepted_only keep selected (edge::tail) separate
          (fun X subset distinct => reject selected X subset distinct selectedFlag)).symm

end DirectedFlowCutGap.MinimalInventoryPruning
