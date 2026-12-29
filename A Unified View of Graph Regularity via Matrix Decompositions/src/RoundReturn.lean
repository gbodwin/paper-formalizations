import RoundPool
namespace GraphRegularity.Gate.Return
inductive State where
  | drop (d : Store) (t : Rows) (j : ℕ)
  | seek (t : Rows) (j : ℕ)
  | take (t : Rows) (a : Tape)
  | drain (t : Rows) (a : Tape)
  | emit (a b : Tape)
  | done (v : Tape)
deriving Repr

def step : State → Option State
  | .drop (_::d) t j => some (.drop d t j)
  | .drop [] t j => some (.seek t j)
  | .seek (some _::t) (j+1) => some (.seek t (j+1))
  | .seek (none::t) (j+1) => some (.seek t j)
  | .seek t 0 => some (.take t [])
  | .take (some b::t) a => some (.take t (b::a))
  | .take (none::t) a => some (.drain t a)
  | .drain (_::t) a => some (.drain t a)
  | .drain [] a => some (.emit a [])
  | .emit (b::a) c => some (.emit a (b::c))
  | .emit [] a => some (.done a)
  | _ => none

theorem dropT (d : Store) (t : Rows) (j : ℕ) :
    Trace step (d.length+1) (.drop d t j) (.seek t j) := by
  induction d with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih

theorem oneT (l : Tape) (t : Rows) (j : ℕ) :
    Trace step (l.length+1) (.seek (row l ++ t) (j+1)) (.seek t j) := by
  induction l with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih

theorem takeT (l : Tape) (t : Rows) (a : Tape) :
    Trace step (l.length+1) (.take (row l ++ t) a) (.drain t (l.reverse ++ a)) := by
  induction l generalizing a with
  | nil => exact .cons rfl (.refl _)
  | cons x l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)

theorem drainT (t : Rows) (a : Tape) :
    Trace step (t.length+1) (.drain t a) (.emit a []) := by
  induction t with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih

theorem emitT (a b : Tape) :
    Trace step (a.length+1) (.emit a b) (.done (a.reverse ++ b)) := by
  induction a generalizing b with
  | nil => exact .cons rfl (.refl _)
  | cons x a ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)

variable {V : Type} [DecidableEq V] (l : List V)
theorem pick (L : List (Finset V)) (j : ℕ) (h : j < L.length) :
    Trace step (L.length*(l.length+1)+l.length+3)
      (.seek (Pool.saved l L) j) (.done (mask l L[j])) := by
  induction L generalizing j with
  | nil => simp at h
  | cons x L ih =>
    have h1 : (mask l x).length = l.length := List.length_map _
    rw [Pool.saved,List.flatMap_cons,← Pool.saved,List.length_cons,Nat.succ_mul]
    cases j with
    | zero =>
      have a := takeT (mask l x) (Pool.saved l L) []
      have b := drainT (Pool.saved l L) (mask l x).reverse
      have c := emitT (mask l x).reverse []
      rw [List.append_nil,h1] at a
      rw [Pool.savedSize] at b
      rw [List.reverse_reverse,List.append_nil,List.length_reverse,h1] at c
      rw [show L.length*(l.length+1)+(l.length+1)+l.length+3 =
        (l.length+1+(L.length*(l.length+1)+1)+(l.length+1))+1 by omega]
      exact .cons (by simp [step]) ((a.trans b).trans c)
    | succ j =>
      have a := oneT (mask l x) (Pool.saved l L) j
      rw [h1] at a
      rw [show L.length*(l.length+1)+(l.length+1)+l.length+3 =
        (l.length+1)+(L.length*(l.length+1)+l.length+3) by omega]
      exact a.trans (ih j (by simpa using h))

end GraphRegularity.Gate.Return
