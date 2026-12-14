import OnlineReachabilityPreservers.InclineOriented

/-! Peel points missing either of two chains. Points deleted for one
reason cannot contain a whole chain of that kind, even across rounds. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Incline
open Finset
variable {α : Type*} {r t : α → α → Prop} {h : ℕ} {S : Finset α}

def Chain (r : α → α → Prop) (C : Finset α) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → r x y ∨ r y x

def Through (r : α → α → Prop) (h : ℕ) (S : Finset α) (x : α) : Prop :=
  ∃ C ⊆ S, x ∈ C ∧ h ≤ C.card ∧ Chain r C

def Core (r t : α → α → Prop) (h : ℕ) (S : Finset α) : Prop :=
  ∀ x ∈ S, Through r h S x ∧ Through t h S x

def Short (r : α → α → Prop) (h : ℕ) (S : Finset α) : Prop :=
  ∀ C ⊆ S, Chain r C → C.card < h

theorem restore [DecidableEq α] {x : α} {A : Finset α} (part : A ⊆ S) (on : x ∈ S)
    (miss : ¬ Through r h S x) (old : Short r h A) : Short r h (insert x A) := by
  intro C sub line
  by_cases hit : x ∈ C
  · exact lt_of_not_ge fun big => miss ⟨C,sub.trans (insert_subset on part),hit,big,line⟩
  exact old C (fun y m => (mem_insert.mp (sub m)).resolve_left
    (fun eq => hit (eq ▸ m))) line

theorem peel [DecidableEq α] (r t : α → α → Prop) (pos : 0 < h) (S : Finset α) :
    ∃ U ⊆ S, Core r t h U ∧ ∃ A ⊆ S, ∃ B ⊆ S, Short r h A ∧ Short t h B ∧ S ⊆ U ∪ A ∪ B := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ok : Core r t h S
    · have small (f : α → α → Prop) : Short f h ∅ := by
        intro C m _
        rwa [subset_empty.mp m,card_empty]
      exact ⟨S,Subset.rfl,ok,∅,empty_subset _,∅,empty_subset _,small r,small t,by simp⟩
    unfold Core at ok
    push Not at ok
    obtain ⟨x,on,fail⟩ := ok
    obtain ⟨U,u,yes,A,a,B,b,first,second,cov⟩ := ih _ (erase_ssubset on)
    have left := a.trans (erase_subset x S)
    have right := b.trans (erase_subset x S)
    refine ⟨U,u.trans (erase_subset _ _),yes,?_⟩
    have sub : S ⊆ insert x (U ∪ A ∪ B) := by
      rw [← insert_erase on]
      exact insert_subset_insert x cov
    by_cases hit : Through r h S x
    · exact ⟨A,left,insert x B,insert_subset on right,first,restore right on (fail hit) second,
        by simpa only [union_insert] using sub⟩
    exact ⟨insert x A,insert_subset on left,B,right,restore left on hit first,second,
      by simpa only [union_insert,insert_union] using sub⟩

end OnlineReachabilityPreservers.Incline
