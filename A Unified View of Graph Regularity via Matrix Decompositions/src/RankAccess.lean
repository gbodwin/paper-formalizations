import RankState
namespace GraphRegularity.Gate.Rank
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w : ℕ} {A : QMat n} {d : Fin n → ℕ} {C D : Pair n} {e : Env}
variable (n : ℕ) (m : Store) (r best : Rows) (x : Store)
theorem turnT (l : Rows) :
    Within step (l.length+1) (.turn n m l r best x) (.next n m (l.reverse ++ r) best x) := by
  induction l generalizing r with
  | nil => exact .one rfl
  | cons v l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem clearT (t : Rows) :
    Within step (t.length+1) (.clean n m r best x t) (.next n m r best x) := by
  induction t with
  | nil => exact .one rfl
  | cons _ _ ih => exact .cons rfl ih
theorem takeT (a : Rows) (l : Tape) (hr : r = [] ∨ ∃ t, r = none::t) :
    Within step (l.length+1) (.take n m (l.map some ++ r) best x a)
      (.eval r best x (beginAt n m (l.reverse.map some ++ a))) := by
  induction l generalizing a with
  | nil => rcases hr with rfl|⟨_,rfl⟩ <;> exact .one rfl
  | cons v l ih =>
    simp only [List.length_cons,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem boundary (l : List (Pair n)) :
    (Level.masks l).reverse = [] ∨ ∃ t, (Level.masks l).reverse = none::t := by
  induction l with
  | nil => exact .inl rfl
  | cons c l ih =>
    rw [Level.masks,List.flatMap_cons,List.reverse_append,← Level.masks]
    right
    rcases ih with h|⟨t,h⟩
    · rw [h,List.nil_append,Level.encode,Gate.row,List.reverse_append]
      exact ⟨_,rfl⟩
    · rw [h]; exact ⟨_,rfl⟩
theorem size (C : Pair n) : (Level.encode C).length = 2*n+1 := by
  simp [Level.encode,Gate.row,two_mul,add_assoc]
theorem sizeList (l : List (Pair n)) : (Level.masks l).length = l.length*(2*n+1) := by
  induction l with
  | nil => simp [Level.masks]
  | cons c l ih =>
    rw [Level.masks,List.flatMap_cons,List.length_append,size,← Level.masks,ih,
      List.length_cons,Nat.succ_mul l.length,add_comm (2*n+1)]
theorem takeRow (C : Pair n) (l : List (Pair n)) :
    let y := (Level.masks l).reverse
    Within step (2*n+1+1) (.next n m ((Level.encode C).reverse ++ y) best x)
      (.eval y best x (beginAt n m (Level.encode C))) := by
  intro y
  let u := (List.finRange n).map C.1 ++ (List.finRange n).map C.2
  have h := takeT n m y best x [none] u.reverse (boundary n l)
  rw [List.reverse_reverse,List.length_reverse,show u.length=2*n by simp [u,two_mul]] at h
  rw [Level.encode,Gate.row,List.reverse_append,← List.map_reverse,List.append_assoc]
  exact .cons rfl h
end GraphRegularity.Gate.Rank
