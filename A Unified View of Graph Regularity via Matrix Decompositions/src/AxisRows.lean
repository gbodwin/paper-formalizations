import AxisWork
namespace GraphRegularity.Gate.Axis.Rows
open Machine Addr
abbrev Tape := List (Option Symbol)
def encode (x : Store) := x.map some ++ [none]
def rows {n : ℕ} (w : ℕ) (l : List (VecQ n)) := l.flatMap fun x => encode (vector w x)
def slot (n w : ℕ) := size n w + 1
theorem length {n : ℕ} (w : ℕ) (l : List (VecQ n)) :
    (rows w l).length = l.length * slot n w := by
  induction l with
  | nil => simp [rows]
  | cons x l ih =>
    rw [rows,List.flatMap_cons,List.length_append,← rows,ih,List.length_cons,Nat.succ_mul]
    simp [encode,lengthV,slot,size,add_comm]
inductive State where
  | take (l : Tape) (t : Store)
  | flip (l : Tape) (t x : Store)
  | push (x : Store) (l : Tape)
  | restore (l r : Tape)
  | out (l : Tape) (x : Store)
  | done (l : Tape)
def step : State → Option State
  | .take (some v::l) t => some (.take l (v::t))
  | .take (none::l) t => some (.flip l t [])
  | .flip l (v::t) x => some (.flip l t (v::x))
  | .flip l [] x => some (.out l x)
  | .push (v::x) l => some (.push x (some v::l))
  | .push [] l => some (.done (none::l))
  | .restore (v::l) r => some (.restore l (v::r))
  | .restore [] r => some (.done r)
  | _ => none
variable (l : Tape) (x t : Store)
theorem takeT :
    Trace step (x.length+1) (.take (encode x ++ l) t) (.flip l (x.reverse ++ t) []) := by
  induction x generalizing t with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem flipT :
    Trace step (t.length+1) (.flip l t x) (.out l (t.reverse ++ x)) := by
  induction t generalizing x with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem pop :
    Trace step (x.length+1+(x.length+1)) (.take (encode x ++ l) []) (.out l x) := by
  have u := takeT l x []
  have v := flipT l [] x.reverse
  rw [List.append_nil] at u
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at v
  exact u.trans v
theorem push :
    Trace step (x.length+1) (.push x l) (.done ((encode x).reverse ++ l)) := by
  simp only [encode,List.reverse_append,List.append_assoc]
  induction x generalizing l with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,List.reverse_nil] at ih ⊢
    exact .cons rfl (ih _)
theorem restore (r : Tape) :
    Trace step (l.length+1) (.restore l r) (.done (l.reverse ++ r)) := by
  induction l generalizing r with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
end GraphRegularity.Gate.Axis.Rows
