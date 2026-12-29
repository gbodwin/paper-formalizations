import Spanning.LevelReady
import Spanning.PairGrow

namespace Spanning.Levels
variable {n : ℕ}

abbrev Scratch (n : ℕ) := Vertex n → Vertex n

/-- Reverse-order writes ensure that the first neighbor of each label
remains in scratch. A subsequent read is made only for a touched label.
There is no clearing cost between rows. -/
def stamp (a : Labels n) (u : Scratch n) : List (Vertex n) → Memory.CPU.Task (Scratch n)
| [] => ⟨u,1⟩
| w::ws =>
  let q := stamp a u ws
  match a w with
  | none => ⟨q.val,q.steps+8⟩
  | some c => ⟨Function.update q.val c w,q.steps+11⟩

theorem stamp_steps (a : Labels n) (u : Scratch n) (xs : List (Vertex n)) :
    (stamp a u xs).steps ≤ 11*xs.length+1 := by
  induction xs with
  | nil => exact le_rfl
  | cons w ws ih =>
    rw [stamp,List.length_cons]
    split <;> dsimp only <;> omega

def firstWith (a : Labels n) (c : Vertex n) (xs : List (Vertex n)) :=
  xs.find? fun w => decide (a w = some c)

theorem stamp_eq (a : Labels n) (u : Scratch n) (xs : List (Vertex n)) (c : Vertex n) :
    (stamp a u xs).val c = (firstWith a c xs).getD (u c) := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    rw [stamp]
    cases h : a w with
    | none =>
      simp only [firstWith,List.find?_cons,h,reduceCtorEq,decide_false]
      exact ih
    | some d =>
      by_cases e : c = d
      · subst d; simp [firstWith,h]
      · simp only [firstWith,List.find?_cons,h,Option.some.injEq,Ne.symm e,decide_false,
          Function.update_of_ne e]
        exact ih

def requests (a : Labels n) (v : Vertex n) (xs : List (Vertex n)) :=
  (xs.filterMap a).filter fun c => decide (a v ≠ some c)

theorem requested (a : Labels n) (v c : Vertex n) (xs : List (Vertex n)) :
    c ∈ requests a v xs ↔ a v ≠ some c ∧ ∃ w ∈ xs, a w = some c := by
  simp only [requests,List.mem_filter,List.mem_filterMap,decide_eq_true_eq,and_comm]

theorem request_count (a : Labels n) (v : Vertex n) (xs : List (Vertex n)) :
    (requests a v xs).length ≤ xs.length :=
  (List.length_filter_le ..).trans (List.length_filterMap_le ..)

end Spanning.Levels
