import PartMerge
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
inductive State where
  | flip (n : ℕ) (f : Tape) (x y : Rows)
  | skip (n : ℕ) (f : Tape) (x y : Rows)
  | emit (u k : ℕ) (f : Tape) (x y : Rows)
  | read (u k : ℕ) (f : Tape) (x y : Rows) (z : List (Bool × Bool))
  | back (u k : ℕ) (f : Tape) (x y : Rows) (z : List (Bool × Bool))
  | done (n : ℕ) (f : Tape) (y : Rows)
def step : State → Option State
  | .flip n f (a::x) y => some (.flip n f x (a::y))
  | .flip n f [] y => some (.skip n f y [])
  | .skip n f (some _::x) y => some (.skip n f x y)
  | .skip n f (none::x) y => some (.emit n 0 f x y)
  | .skip n f [] y => some (.done n f y)
  | .emit u k f x y => some (.read u k f x (none::y) [])
  | .read u k (true::f) (some a::x) y z => some (.read u k f x (some a::y) ((true,a)::z))
  | .read u (k+1) (false::f) x y z => some (.read u k f x (some true::y) ((false,true)::z))
  | .read u 0 (false::f) x y z => some (.read u 0 f x (some false::y) ((false,false)::z))
  | .read u k [] x y z => some (.back u k [] x y z)
  | .back u k f x y ((true,a)::z) => some (.back u k (true::f) (some a::x) y z)
  | .back u k f x y ((false,a)::z) => some (.back u (if a then k+1 else k) (false::f) x y z)
  | .back (u+1) k f x y [] => some (.emit u (k+1) f x y)
  | .back 0 k f x y [] => some (.skip k f x y)
  | _ => none
def push (l : Tape) (r : Rows) := (l.reverse.map some) ++ r
theorem readT (f t : Tape) (h : t.length=f.count true) (u k : ℕ) (x y : Rows)
    (z : List (Bool × Bool)) :
    Within step (2*f.length+1) (.read u k f (t.map some ++ x) y z)
      (.back u k f (t.map some ++ x) (push (spread f t k) y) z) := by
  induction f generalizing t k y z with
  | nil =>
    simp only [List.count_nil,List.length_eq_zero_iff] at h
    subst t; exact .one rfl
  | cons a f ih =>
    rw [List.length_cons,show 2*(f.length+1)+1=2*f.length+1+1+1 by omega]
    cases a
    · simp at h
      cases k <;> simp only [push,spread,List.reverse_cons,List.map_append,List.map_singleton,
        List.append_assoc,List.singleton_append] <;>
        exact .cons rfl ((ih t h _ _ _).trans (.one rfl))
    · cases t with
      | nil => simp at h
      | cons a t =>
        simp only [List.count_cons_self,List.length_cons,Nat.succ.injEq] at h
        simp only [push,spread,List.reverse_cons,List.map_append,
          List.append_assoc,List.map_cons,List.cons_append]
        exact .cons rfl ((ih t h _ _ _).trans (.one rfl))
end GraphRegularity.Gate.Trial.Partition.Looped
