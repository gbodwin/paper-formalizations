import KeyNode
namespace GraphRegularity.Gate.Key.Turn
open Machine TableRun
inductive State where
  | drop (l : Rows)
  | next (l d : Rows)
  | bits (l d : Rows)
  | done (d : Rows)
def step : State → Option State
  | .drop (some _::l) => some (.drop l)
  | .drop (none::l) => some (.next l [])
  | .next [] d => some (.done d)
  | .next l d => some (.bits l (none::d))
  | .bits (some x::l) d => some (.bits l (some x::d))
  | .bits (none::l) d => some (.next l d)
  | _ => none
theorem dropT (x : Tape) (l : Rows) :
    Trace step (x.length+1) (.drop (row x ++ l)) (.next l []) := by
  induction x with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih
theorem bits (x : Tape) (l d : Rows) :
    Trace step (x.length+1) (.bits (row x ++ l) d) (.next l (x.reverse.map some ++ d)) := by
  induction x generalizing d with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [List.length_cons,List.reverse_cons,List.map_append,List.append_assoc]
    exact .cons rfl (ih _)
theorem turn (x : Tape) (l d : Rows) :
    Trace step (x.length+2) (.next (row x ++ l) d) (.next l (row x.reverse ++ d)) := by
  rw [show row x.reverse ++ d = x.reverse.map some ++ none::d by simp [row]]
  exact .cons (by cases x <;> rfl) (bits x l _)
variable {n r D : ℕ}
theorem allT (L : List (Finset (Fin n))) (d : Rows) :
    Trace step (L.length*(n+2)+1)
      (.next (Pool.saved (vs n) L) d) (.done (Pool.input (vs n) L ++ d)) := by
  induction L generalizing d with
  | nil => rw [List.length_nil,zero_mul]; exact .cons rfl (.refl _)
  | cons x l ih =>
    have q := turn (mask (vs n) x) (Pool.saved (vs n) l) d
    rw [show (mask (vs n) x).length = n by simp [mask,vs]] at q
    rw [Pool.inputCons,List.append_assoc,List.length_cons,Nat.succ_mul,
      Nat.add_comm (l.length * _),Nat.add_assoc]
    exact q.trans (ih _)
def time (n r D : ℕ) := n+1+(Join.cap n D r*(n+2)+1)
theorem convert (C : Fin r → Cut (Fin n)) (w : DistQ n) (D : ℕ) (t : Dynamic.Tree (Fin n)) :
    Within step (time n r D) (.drop (frame C w D t))
      (.done (Pool.input (vs n) (build w C D t).1)) := by
  have p := dropT (mask (vs n) (labels t)) (Pool.saved (vs n) (build w C D t).1)
  rw [show (mask (vs n) (labels t)).length = n by simp [mask,vs]] at p
  have q := allT (build w C D t).1 []
  rw [List.append_nil] at q
  exact (Within.exactT p).trans ((Within.exactT q).mono
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ (count C w D t))))
end GraphRegularity.Gate.Key.Turn
