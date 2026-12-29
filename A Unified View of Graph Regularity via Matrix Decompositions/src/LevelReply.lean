import LevelOutput
namespace GraphRegularity.Gate.Level.Reply
open Machine PositiveSelector NotesBridge SelectorRun
inductive State where
  | input (n : ℕ) (o : Option Store)
  | run (s : Level.State)
  | done (n : ℕ) (o : Option Store) (d : Rows)
def step : State → Option State
  | .input k none => some (.done k none [])
  | .input k (some m) => some (.run (.copy m k 0 0))
  | .run s =>
    match Level.step s with
    | some t => some (.run t)
    | none => match s with
      | .done m k d => some (.done k (some m) d)
      | _ => none
  | _ => none
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
def received (w : ℕ) (x : Option (LP.Var n → ℚ)) :=
  x.map fun y => table w (0 :: (coordinates n).map y)

theorem extract (ha : LP.Input A b)
    (hs : LP.OutputBound (asLP L) (b+2*W d+1) s)
    {g : Guess n} (hg : g ∈ requests d) :
    let m := received (s+1) ((asLP L) (LP.program A d g))
    let C := PositiveSelector.branch (LP.adapter (asLP L)) A d g
    (Trace.advance step)^[time n s+1+1] (.input (2*n) m) = .done (2*n) m (masks C) := by
  dsimp only [received,PositiveSelector.branch,LP.adapter]
  cases h : asLP L (LP.program A d g) with
  | none =>
    exact ((Within.one (f := step) (x := .input (2*n) none) rfl).mono
      (Nat.le_add_left _ (time n s+1))).run rfl
  | some y =>
    have u := LP.output_size ha hs g hg (LP.unpack y) (by simp [LP.adapter,h])
    have z := (processed _ u).lift (g := step) State.run
      (by intro i j e; simp only [step,e])
    dsimp only [buffer] at z
    rw [LP.read_unpack] at z
    refine Within.run ?_ rfl
    exact .cons rfl (z.trans (.one rfl))
end GraphRegularity.Gate.Level.Reply
