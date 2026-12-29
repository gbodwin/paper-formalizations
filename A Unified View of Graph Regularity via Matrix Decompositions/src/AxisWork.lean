import AxisAssemble
import AxisSign
namespace GraphRegularity.Gate.Axis.Work
open Addr Machine
inductive Job where
  | diag | cross | act (z : Bool)
def command : Job → Cmd
  | .diag => pair false false ⋉ .save
  | .cross => direction ⋉ .save
  | .act z => changed z
inductive State where
  | build (s : Axis.State)
  | exec (p m x y : Store) (s : S)
  | clear (e : Base) (x y out d : Store)
  | done (e : Base) (x y out : Store)
def step (a : Job) : State → Option State
  | .build s =>
    match Axis.step s with
    | some t => some (.build t)
    | none => match s with
      | .done e x y d => some (.exec e.head e.mat x y (.go [command a] (fresh e.n) ⟨d,[],[]⟩ []))
      | _ => none
  | .exec p m x y s =>
    match Addr.step s with
    | some t => some (.exec p m x y t)
    | none => match s with
      | .go [] r ⟨d,[],out⟩ [] => some (.clear ⟨r .size,p,m⟩ x y out d)
      | _ => none
  | .clear e x y out (_::d) => some (.clear e x y out d)
  | .clear e x y out [] => some (.done e x y out)
  | _ => none
theorem clearT (a : Job) (e : Base) (x y out d : Store) :
    Trace (step a) (d.length+1) (.clear e x y out d) (.done e x y out) := by
  induction d with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih
def cost (n w k : ℕ) := time n w + (k+1) + (Weak.memSize n w+1+1)
def begin (e : Base) (x y : Store) := State.build (Axis.start e x y)
def env {n : ℕ} (w : ℕ) (d : Data n) : Env := ⟨memory w d,[],[]⟩
variable {n w k : ℕ} {d : Data n}
theorem run (a : Job) (out : Store)
    (h : Runs (command a) k (fresh n) (env w d) [] (fresh n) (store (env w d) out) []) :
    let e := base w d.M d.u
    let x := vector w d.x
    let y := vector w d.y
    Within (step a) (cost n w k) (begin e x y) (.done e x y out) := by
  intro e x y
  have p := (assemble w d).lift (g := step a) State.build (by intro i j f; simp only [step,f])
  have q := (h []).lift (g := step a) (.exec e.head e.mat x y)
    (by intro i j f; simp only [step,f])
  rw [show store (env w d) out = ⟨memory w d,[],out⟩ by simp [store,env]] at q
  have z := clearT a e x y out (memory w d)
  rw [Weak.memLen] at z
  exact ((Within.exactT p).trans (.cons rfl q)).trans (.cons rfl (.exactT z))
end GraphRegularity.Gate.Axis.Work
