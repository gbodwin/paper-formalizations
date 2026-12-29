import AxisWork
namespace GraphRegularity.Gate.Axis.Test
open Addr Machine
def job (z : Bool) := if z then Work.Job.cross else Work.Job.diag
def body (z : Bool) := if z then direction else pair false false
def buildTime (n w : ℕ) (z : Bool) :=
  let p := pairTime n w
  if z then binTime p p else p
def time (n b : ℕ) (z : Bool) :=
  let w := precision n b
  Work.cost n w (buildTime n w z + saveTime w (adjOps n)+1)+(w+1+1)+1
inductive State where
  | work (s : Work.State)
  | read (e : Base) (x y : Store) (s : Sign.State)
  | done (e : Base) (x y : Store) (neg nz : Bool)
def step (z : Bool) : State → Option State
  | .work s =>
    match Work.step (job z) s with
    | some t => some (.work t)
    | none => match s with
      | .done e x y d => some (.read e x y (.scan d false))
      | _ => none
  | .read e x y s =>
    match Sign.step s with
    | some t => some (.read e x y t)
    | none => match s with
      | .done a b => some (.done e x y a b)
      | _ => none
  | _ => none
def start (e : Base) (x y : Store) := State.work (Work.begin e x y)
variable {n b : ℕ} {d : Data n}
def formula (d : Data n) (z : Bool) :=
  if z then sym d.M d.u d.x d.y else equation d.M d.u d.x d.x
theorem built (d : Data n) (z : Bool) (w : ℕ) :
    Builds (fresh n) (Work.env w d) w (body z) (buildTime n w z) (formula d z) := by
  cases z
  · exact pairT (loopReady n) (d := d) rfl false false
  · exact Builds.binT .plus (pairT (loopReady n) (d := d) rfl false true)
      (pairT (loopReady n) (d := d) rfl true false)
theorem small (hd : Sized b d) (z : Bool) :
    Expr.Small b (formula d z) ∧ (formula d z).ops ≤ adjOps n := by
  have a := equation_size d.M d.u d.x d.x hd.matrix hd.weights hd.left hd.left
  have h := equation_size d.M d.u d.x d.y hd.matrix hd.weights hd.left hd.right
  have f := equation_size d.M d.u d.y d.x hd.matrix hd.weights hd.right hd.left
  cases z
  · exact ⟨a.1,a.2.trans (by unfold adjOps; omega)⟩
  · refine ⟨⟨h.1,f.1⟩,?_⟩
    change (sym _ _ _ _).ops ≤ _
    rw [sym,Expr.ops,adjOps]; omega
theorem check (hd : Sized b d) (z : Bool) :
    let w := precision n b
    let e := base w d.M d.u
    let x := vector w d.x
    let y := vector w d.y
    let v := (formula d z).value
    Within (step z) (time n b z) (start e x y) (.done e x y (decide (v < 0)) (decide (v ≠ 0))) := by
  intro w e x y v
  obtain ⟨a,f⟩ := small hd z
  have p := commit (built d z w) a f
  rw [show body z ⋉ .save = Work.command (job z) by cases z <;> rfl] at p
  have t := (Work.run (job z) (d := d) (w := w) _ p).lift
    (g := step z) State.work (by intro i j h; simp only [step,h])
  have g : Fits w (rep v) := fits_bits ((Expr.valBits a).mono (by unfold Expr.width; gcongr))
  have u := (Sign.read g).lift (g := step z) (.read e x y) (by intro i j h; simp only [step,h])
  exact (t.trans (.cons rfl (.exactT u))).trans (.one rfl)
end GraphRegularity.Gate.Axis.Test
