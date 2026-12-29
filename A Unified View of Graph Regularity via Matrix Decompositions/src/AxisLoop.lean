import AxisProbe
namespace GraphRegularity.Gate.Axis.Loop
open Addr Machine
abbrev Queue := Axis.Rows.Tape
inductive State where
  | next (e : Base) (l : Queue)
  | pop (e : Base) (s : Rows.State)
  | clone (e : Base) (l : Queue) (s : Copy.State Symbol)
  | test (l : Queue) (s : Test.State)
  | drop (e : Base) (l : Queue) (x y : Store) (neg nz : Bool)
  | stop (e : Base) (l : Queue) (x : Store)
  | scan (z : Bool) (s : Scan.State)
  | done (e : Base) (v : Option Store)
def step : State → Option State
  | .next e [] => some (.done e none)
  | .next e l => some (.pop e (.take l []))
  | .pop e s =>
    match Rows.step s with
    | some t => some (.pop e t)
    | none => match s with
      | .out l x => some (.clone e l (.flip x [] []))
      | _ => none
  | .clone e l s =>
    match Copy.step s with
    | some t => some (.clone e l t)
    | none => match s with
      | .done x y => some (.test l (Test.start e x y))
      | _ => none
  | .test l s =>
    match Test.step false s with
    | some t => some (.test l t)
    | none => match s with
      | .done e x y neg nz => some (.drop e l x y neg nz)
      | _ => none
  | .drop e l x (_::y) a b => some (.drop e l x y a b)
  | .drop e l x [] a b => some (if a then .stop e l x else .scan (!b) (.next e x l []))
  | .stop e (_::l) x => some (.stop e l x)
  | .stop e [] x => some (.done e (some x))
  | .scan z s =>
    match Scan.step z s with
    | some t => some (.scan z t)
    | none => match s with
      | .again e l => some (.next e l)
      | .hit e v => some (.done e (some v))
      | _ => none
  | _ => none
theorem dropT (e : Base) (l : Queue) (x y : Store) (a b : Bool) :
    Trace step y.length (.drop e l x y a b) (.drop e l x [] a b) := by
  induction y with
  | nil => exact .refl _
  | cons _ _ ih => exact .cons rfl ih
theorem stopT (e : Base) (l : Queue) (x : Store) :
    Trace step (l.length+1) (.stop e l x) (.done e (some x)) := by
  induction l with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih

def diagTime (n b : ℕ) :=
  let w := precision n b
  Scan.popTime n w+(Copy.time (size n w)+1)+(Test.time n b false+1)+(size n w+1)
variable {n b : ℕ} {M : MatrixQ n} {u : DistQ n} {x : VecQ n}
theorem diag (hm : WL.Sized b M) (hu : WL.Sized b u) (hx : WL.Sized b x) (l : Queue) :
    let w := precision n b
    let e := base w M u
    let v := vector w x
    let q := (equation M u x x).value
    Within step (diagTime n b) (.next e (Rows.encode v ++ l))
      (.drop e l v [] (decide (q < 0)) (decide (q ≠ 0))) := by
  intro w e v q
  let d : Data n := ⟨M,u,x,x⟩
  have p := (Rows.pop l v).lift (g := step) (.pop e)
    (by intro i j h; simp only [step,h])
  have a := (Copy.clone v).lift (g := step) (.clone e l)
    (by intro i j h; simp only [step,h])
  have t := (Test.check (d := d) (b := b) ⟨hm,hu,hx,hx⟩ false).lift (g := step) (.test l)
    (by intro i j h; simp only [step,h])
  have r := dropT e l v v (decide (q < 0)) (decide (q ≠ 0))
  rw [lengthV] at p a r
  have init : Within step (Scan.popTime n w) (.next e (Rows.encode v ++ l)) (.pop e (.out l v)) :=
    .cons (by cases v <;> rfl) (.exactT p)
  exact ((init.trans (.cons rfl (.exactT a))).trans (.cons rfl t)).trans (.cons rfl (.exactT r))
end GraphRegularity.Gate.Axis.Loop
