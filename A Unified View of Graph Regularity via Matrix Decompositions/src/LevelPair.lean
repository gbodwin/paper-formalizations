import AxisEliminate
import WSDense
namespace GraphRegularity.Gate.Level.Pair
open Machine
inductive State where
  | copy (m : Store) (i j a b c d e f : ℕ) (gt : Bool)
  | first (a b c d : ℕ) (gt : Bool) (s : Device)
  | second (a b : ℕ) (gt leq : Bool) (s : Device)
  | done (m : Store) (a b : ℕ) (leq later : Bool)
def step : State → Option State
  | .copy m (i+1) (j+1) a b c d e f z =>
    some (.copy m i j (a+1) (b+1) (c+1) (d+1) (e+1) (f+1) z)
  | .copy m (i+1) 0 a b c d e f z => some (.copy m i 0 (a+1) b (c+1) d (e+1) f z)
  | .copy m 0 (j+1) a b c d e f _ => some (.copy m 0 j a (b+1) c (d+1) e (f+1) true)
  | .copy m 0 0 a b c d e f z => some (.first a b c d z (Gate.start m e f))
  | .first a b c d z s =>
    match Gate.step s with
    | some t => some (.first a b c d z t)
    | none => match s with
      | .done m h => some (.second a b z h (Gate.start m d c))
      | _ => none
  | .second a b z p s =>
    match Gate.step s with
    | some t => some (.second a b z p t)
    | none => match s with
      | .done m h => some (.done m a b p (z && p && h))
      | _ => none
  | _ => none
def init (m : Store) (i j : ℕ) := State.copy m i j 0 0 0 0 0 0 false
theorem fork (m : Store) (i j a b : ℕ) (z : Bool) :
    let x := a+i
    let y := b+j
    Within step (i+j+1) (.copy m i j a b a b a b z)
      (.first x y x y (z || decide (i < j)) (Gate.start m x y)) := by
  induction i generalizing j a b z with
  | zero =>
    induction j generalizing b z with
    | zero => cases z <;> exact .one rfl
    | succ j ih =>
      dsimp only
      rw [zero_add,show b+(j+1) = b+1+j by omega,decide_eq_true (Nat.succ_pos _),Bool.or_true]
      have g := ih (b+1) true
      rw [zero_add] at g
      exact .cons rfl g
  | succ i ih =>
    dsimp only
    rw [show a+(i+1) = a+1+i by omega]
    cases j with
    | zero => exact .cons rfl (ih 0 (a+1) b z)
    | succ j =>
      have g := ih j (a+1) (b+1) z
      rw [show b+(j+1) = b+1+j by omega,show decide (i+1 < j+1) = decide (i < j) by simp]
      exact .cons rfl (g.mono (by omega))
end GraphRegularity.Gate.Level.Pair
