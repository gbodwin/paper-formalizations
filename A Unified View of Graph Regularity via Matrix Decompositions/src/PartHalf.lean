import PartDepth
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
namespace Count
inductive State where
  | init (n r : ℕ) (x : Tape)
  | run (t : Depth.Unary.State)
  | half (x h : ℕ)
  | done (h : ℕ)
def parse : Box (ℕ × Tape) ℕ where
  S := State
  start x := .init x.1 0 x.2
  step
    | .init (n+1) r x => some (.init n (r+2) x)
    | .init 0 r x => some (.run (.go x 0 r))
    | .run s =>
      match stop Depth.Unary.step final s with
      | some z => some (.run z)
      | none => match s with
        | .skip k 4 => some (.half k 0)
        | _ => none
    | .half (x+2) h => some (.half x (h+1))
    | .half _ h => some (.done h)
    | _ => none
  out
    | .done h => some h
    | _ => none
theorem initT (n r : ℕ) (x : Tape) :
    Within parse.step (n+1) (State.init n r x) (.run (.go x 0 (r+2*n))) := by
  induction n generalizing r with
  | zero => rw [mul_zero];exact .one rfl
  | succ n ih => rw [show r+2*(n+1)=r+2+2*n by omega];exact .cons rfl (ih _)
theorem halfT (x h : ℕ) :
    Within parse.step (x/2+1) (State.half x h) (.done (h+x/2)) := by
  match x with
  | 0 | 1 => exact .one rfl
  | x+2 =>
    rw [show (x+2)/2=x/2+1 by omega,show h+(x/2+1)=h+1+x/2 by omega]
    exact .cons rfl (halfT x (h+1))
def ticks (n w : ℕ) := n+1+(cost n w+(n+1+1))
theorem parseT {w : ℕ} (n : ℕ) (h : k < 2^w) :
    parse.Runs (ticks n w) (n,(Gate.bits w k).reverse) (min n (k/2)) := by
  have t := (clipped n h).lift (g:=parse.step) State.run (by intro x y e;simp only [parse,e])
  have u := halfT (min k (2*n)) 0
  rw [zero_add,show min k (2*n)/2=min n (k/2) by omega] at u
  have s := initT n 0 (Gate.bits w k).reverse
  rw [zero_add] at s
  exact ⟨_,s.trans (t.trans (.cons rfl (u.mono (show min n (k/2)+1 ≤ n+1 by omega)))),rfl,rfl⟩
end Count
end GraphRegularity.Gate.Trial.Partition
