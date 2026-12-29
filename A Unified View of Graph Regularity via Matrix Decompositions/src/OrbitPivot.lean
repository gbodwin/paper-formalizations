import OrbitGenerate
namespace GraphRegularity.Gate.Orbit.Pivot
open Machine Addr Cost
variable {n b : ℕ} {M : MatrixQ n} {u : DistQ n}
inductive State where
  | seed (m : Store) (s : Orbit.State)
  | run (s : Axis.Loop.State)
def step : State → Option State
  | .seed m s =>
    match Orbit.step s with
    | some t => some (.seed m t)
    | none => match s with
      | .done n p l => some (.run (.next ⟨n,p,m⟩ l))
      | _ => none
  | .run s => (Axis.Loop.step s).map .run
def budget (n b : ℕ) := time n (WL.pivotWidth n b) + (Axis.Loop.budget n b+1)
def beginWith (n : ℕ) (p m : Store) := State.seed m (start n p)
theorem execute (hm : WL.Sized b M) (hu : WL.Sized b u) :
    let w := WL.pivotWidth n b
    Within step (budget n b) (beginWith n (head w u) (mcode w M))
      (.run (Axis.Loop.result w M u (decideForm M u).1)) := by
  intro w
  have a := (generate (b+stored n b b) u).lift (g:=step) (.seed (mcode w M))
    (by intro x y h;simp only [step,h])
  have c := (Within.fromRun (Axis.Loop.pivots hm hu _ ord_nodup)).lift (g:=step) State.run
    (by intro x y h;simp only [step,h,Option.map_some])
  exact a.trans (.cons rfl c)
end GraphRegularity.Gate.Orbit.Pivot
