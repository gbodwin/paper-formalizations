import AdaptiveClean
namespace GraphRegularity.Gate.Axis
open Addr Machine
structure Base where
  n : ℕ
  head : Store
  mat : Store

def base {n : ℕ} (w : ℕ) (M : MatrixQ n) (u : DistQ n) : Base :=
  ⟨n,table w [0,1] ++ vcode w u,mcode w M⟩
def size (n w : ℕ) := 2*n*(w+1)
inductive State where
  | matrix (n : ℕ) (p x y : Store) (s : Copy.State Symbol)
  | right (e : Base) (x : Store) (s : Copy.State Symbol)
  | left (e : Base) (y : Store) (s : Copy.State Symbol)
  | head (n : ℕ) (m x y : Store) (s : Copy.State Symbol)
  | done (e : Base) (x y d : Store)
def step : State → Option State
  | .matrix n p x y s =>
    match Copy.step s with
    | some t => some (.matrix n p x y t)
    | none => match s with
      | .done m d => some (.right ⟨n,p,m⟩ x (.flip y [] d))
      | _ => none
  | .right e x s =>
    match Copy.step s with
    | some t => some (.right e x t)
    | none => match s with
      | .done y d => some (.left e y (.flip x [] d))
      | _ => none
  | .left e y s =>
    match Copy.step s with
    | some t => some (.left e y t)
    | none => match s with
      | .done x d => some (.head e.n e.mat x y (.flip e.head [] d))
      | _ => none
  | .head n m x y s =>
    match Copy.step s with
    | some t => some (.head n m x y t)
    | none => match s with
      | .done p d => some (.done ⟨n,p,m⟩ x y d)
      | _ => none
  | _ => none
def start (e : Base) (x y : Store) := State.matrix e.n e.head x y (.flip e.mat [] [])
def time (n w : ℕ) := Copy.time (n*n*(w+1))+(Copy.time (size n w)+1)+
  (Copy.time (size n w)+1)+(Copy.time ((2+n)*(w+1))+1)+1
theorem assemble {n : ℕ} (w : ℕ) (d : Data n) :
    let e := base w d.M d.u
    let x := vector w d.x
    let y := vector w d.y
    Trace step (time n w) (start e x y) (.done e x y (memory w d)) := by
  intro e x y
  have a := (Copy.clone e.mat).lift (g := step) (.matrix n e.head x y)
    (by intro i j h; simp only [step,h])
  have b := (Copy.both y e.mat).lift (g := step) (.right e x)
    (by intro i j h; simp only [step,h])
  have c := (Copy.both x (y ++ e.mat)).lift (g := step) (.left e y)
    (by intro i j h; simp only [step,h])
  have f := (Copy.both e.head (x ++ (y ++ e.mat))).lift (g := step) (.head n e.mat x y)
    (by intro i j h; simp only [step,h])
  rw [show e.mat.length = n*n*(w+1) from lengthM _ _] at a
  rw [lengthV] at b c
  rw [show e.head.length = (2+n)*(w+1) by simp [e,base,vcode,Addr.row]; ring] at f
  rw [formatU,← List.append_assoc]
  exact (((a.trans (.cons rfl b)).trans (.cons rfl c)).trans (.cons rfl f)).trans (.cons rfl (.refl _))
end GraphRegularity.Gate.Axis
