import DirectedFlowCutGap.BinaryRational
import Mathlib.Data.List.Sort

/-! An executable merge counts each reached comparison and list cell.
Its output agrees with the standard stable merge. -/
namespace DirectedFlowCutGap.RecordedMerge

def merge {A : Type} (compare : A → A → Bool × Nat) : List A → List A → List A × Nat
  | [], right => (right,4)
  | left, [] => (left,4)
  | x :: xs, y :: ys =>
    let rank := compare x y
    if rank.1 then
      let next := merge compare xs (y :: ys)
      (x :: next.1,rank.2 + next.2 + 6)
    else
      let next := merge compare (x :: xs) ys
      (y :: next.1,rank.2 + next.2 + 6)
termination_by left right => left.length + right.length

theorem merge_spec {A : Type} (compare : A → A → Bool × Nat) (cap : Nat)
    (bounded : ∀ x y, (compare x y).2 ≤ cap) (left right : List A) :
    (merge compare left right).1 = left.merge right (fun x y => (compare x y).1) ∧
    (merge compare left right).2 ≤ (left.length + right.length)*(cap+6)+4 := by
  cases left with
  | nil => simp [merge]
  | cons x xs =>
    cases right with
    | nil => simp [merge,List.merge_right]
    | cons y ys =>
      have cost := bounded x y
      by_cases h : (compare x y).1 = true
      · have next := merge_spec compare cap bounded xs (y :: ys)
        rw [merge, List.merge]
        dsimp only
        simp only [ite_eq_left h, next.1, true_and, List.length_cons]
        rw [show xs.length + 1 + (ys.length + 1) = (xs.length + (ys.length + 1)) + 1 by omega,
          Nat.add_mul,Nat.one_mul]
        have paid := next.2
        simp only [List.length_cons] at paid
        omega
      · have next := merge_spec compare cap bounded (x :: xs) ys
        rw [merge, List.merge]
        dsimp only
        simp only [ite_eq_right h, next.1, true_and, List.length_cons]
        rw [show xs.length + 1 + (ys.length + 1) = (xs.length + 1 + ys.length) + 1 by omega,
          Nat.add_mul,Nat.one_mul]
        have paid := next.2
        simp only [List.length_cons] at paid
        omega
termination_by left.length + right.length

end DirectedFlowCutGap.RecordedMerge
