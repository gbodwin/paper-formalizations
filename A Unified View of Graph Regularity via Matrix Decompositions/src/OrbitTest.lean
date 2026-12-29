import OrbitScale
namespace GraphRegularity.Gate.Orbit.Check
open Machine Addr Cost
variable {n j b d : ℕ} {P : ℚ} {p : DistQ n} {M : MatrixQ n}
inductive State where
  | scale (m : Store) (s : S)
  | test (p : Store) (s : Pivot.State)
  | clear (n : ℕ) (p m h : Store) (v : Option Store)
  | done (n : ℕ) (p m : Store) (v : Option Store)
def step : State → Option State
  | .scale m s =>
    match Addr.step s with
    | some t => some (.scale m t)
    | none => match s with
      | .go [] r ⟨p,[],h⟩ [] => some (.test p (Pivot.beginWith (r .size) h m))
      | _ => none
  | .test p s =>
    match Pivot.step s with
    | some t => some (.test p t)
    | none => match s with
      | .run (.done e v) => some (.clear e.n p e.mat e.head v)
      | _ => none
  | .clear n p m (_::h) v => some (.clear n p m h v)
  | .clear n p m [] v => some (.done n p m v)
  | _ => none
theorem clearT (n : ℕ) (p m h : Store) (v : Option Store) :
    Within step (h.length+1) (.clear n p m h v) (.done n p m v) := by
  induction h with
  | nil => exact .one rfl
  | cons _ _ ih => exact .cons rfl ih
def beginWith (n : ℕ) (p m : Store) := State.scale m (.go [scaleCode] (fresh n) ⟨p,[],[]⟩ [])
def time (n d : ℕ) :=
  let w := WL.pivotWidth n d
  scaleCost n w+(Pivot.budget n d+((2+n)*(w+1)+1+1)+1)
theorem run (hm : WL.Sized b M) (hn : n ≤ b) (hj : j ≤ b) (hp : WL.Sized b p)
    (hP : Bits b (P:ℝ)) (hd : Expr.width 4 b ≤ d) :
    let w := WL.pivotWidth n d
    let a := input w j P p
    let m := mcode w M
    let v := (testQ (order n) M P j p).1.map (vector w)
    Within step (time n d) (beginWith n a m) (.done n a m v) := by
  intro w a m v
  have le : b ≤ d := (Nat.le_add_left _ _).trans hd
  have hi : b ≤ d+stored n d d := le.trans (Nat.le_add_right _ _)
  have u := (scaleT (hn.trans hi) (hj.trans hi) (hp.mono hi) (hP.mono hi) []).lift
    (g:=step) (.scale m) (by intro i k h;simp only [step,h])
  have t := (Pivot.execute (hm.mono le) ((WL.scale_bits hn hj hp hP).mono hd)).lift
    (g:=step) (.test a) (by intro i k h;simp only [step,h])
  have e : v = (decideForm M (scaledQ P j p)).1.map (vector w) := by
    simp [v,testQ,view_eq,decideForm]
  rw [e]
  have z := clearT n a m (head w (scaledQ P j p)) ((decideForm M (scaledQ P j p)).1.map (vector w))
  rw [show (head w (scaledQ P j p)).length=(2+n)*(w+1) by
    simp [head,table_length,vcode,Addr.row,add_mul];omega] at z
  exact u.trans (.cons rfl (t.trans (.cons rfl z)))
end GraphRegularity.Gate.Orbit.Check
