import Mathlib.Data.List.Sublists
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Union

/-! Preserve the exhaustive include/exclude order while skipping a subtree
whose largest completion cannot pass an upward-closed test. -/
namespace DirectedFlowCutGap.MonotoneInventoryPruning

variable {α : Type} [DecidableEq α]

private def reference (selected : Finset α) (remaining : List α) : List (Finset α) :=
  remaining.reverse.sublists.map fun xs => selected ∪ xs.toFinset

private theorem reference_cons (selected : Finset α) (edge : α) (tail : List α) :
    reference selected (edge::tail) = reference selected tail ++ reference (insert edge selected) tail := by
  unfold reference
  simp only [List.reverse_cons,List.sublists_concat,List.map_append,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro xs _
  ext e
  simp only [Finset.mem_union,List.mem_toFinset,List.mem_append,List.mem_singleton,Finset.mem_insert]
  tauto

def visit (check : Finset α → Bool) (selected : Finset α) : List α → Bool → List (Finset α) × ℕ
  | _,false => ([],0)
  | [],true => ([selected],0)
  | edge::tail,true =>
    let excluded := visit check selected tail (check (selected ∪ tail.toFinset))
    let included := visit check (insert edge selected) tail true
    (excluded.1++included.1,excluded.2+included.2+1)

def run (check : Finset α → Bool) (selected : Finset α) (remaining : List α) : List (Finset α) × ℕ :=
  let found := visit check selected remaining (check (selected ∪ remaining.toFinset))
  (found.1,found.2+1)

theorem completion_cons (selected : Finset α) (edge : α) (tail : List α) :
    insert edge selected ∪ tail.toFinset = selected ∪ (edge::tail).toFinset := by
  ext e
  simp only [Finset.mem_union,Finset.mem_insert,List.mem_toFinset,List.mem_cons]
  tauto

private theorem impossible (check : Finset α → Bool)
    (upward : ∀ X Y : Finset α, X ⊆ Y → check X = true → check Y = true)
    (selected : Finset α) (remaining : List α) (failed : ¬ check (selected ∪ remaining.toFinset) = true) :
    ((reference selected remaining).filter check) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro X present
  obtain ⟨small,seen,rfl⟩ := List.mem_map.mp present
  intro accepted
  apply failed
  have contained : small.toFinset ⊆ remaining.toFinset := by
    intro edge listed
    rw [List.mem_toFinset] at listed ⊢
    exact List.mem_reverse.mp ((List.mem_sublists.mp seen).subset listed)
  exact upward _ _ (Finset.union_subset_union (fun _ seen => seen) contained) accepted

theorem run_value (check : Finset α → Bool)
    (upward : ∀ X Y : Finset α, X ⊆ Y → check X = true → check Y = true)
    (selected : Finset α) (remaining : List α) :
    (run check selected remaining).1 =
      (remaining.reverse.sublists.map fun small => selected ∪ small.toFinset).filter check := by
  change (visit check selected remaining (check (selected ∪ remaining.toFinset))).1 = (reference selected remaining).filter check
  induction remaining generalizing selected with
  | nil => cases evaluated : check selected <;> simp [reference,visit,evaluated]
  | cons edge tail ih =>
    by_cases accepted : check (selected ∪ (edge::tail).toFinset) = true
    · have included : check (insert edge selected ∪ tail.toFinset) = true :=
        (congrArg check (completion_cons selected edge tail)).trans accepted
      rw [accepted,reference_cons,List.filter_append]
      simp only [visit]
      rw [ih selected,← included,ih (insert edge selected)]
    · rw [Bool.eq_false_of_not_eq_true accepted,visit,impossible check upward selected (edge::tail) accepted]

private theorem visit_paid (check : Finset α → Bool) (selected : Finset α) (remaining : List α) (flag : Bool) :
    (visit check selected remaining flag).2+1 ≤ 2^remaining.length := by
  induction remaining generalizing selected flag with
  | nil => cases flag <;> simp [visit]
  | cons edge tail ih =>
    cases flag
    · simp only [visit,Nat.zero_add]
      exact Nat.two_pow_pos _
    · have left := ih selected (check (selected ∪ tail.toFinset))
      have right := ih (insert edge selected) true
      simp only [visit,List.length_cons,Nat.pow_succ]
      omega

theorem run_paid (check : Finset α → Bool) (selected : Finset α) (remaining : List α) :
    (run check selected remaining).2 ≤ 2^remaining.length :=
  visit_paid check selected remaining _

end DirectedFlowCutGap.MonotoneInventoryPruning
