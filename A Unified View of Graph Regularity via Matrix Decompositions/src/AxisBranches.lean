import AxisLoop
namespace GraphRegularity.Gate.Axis.Loop
open Addr Machine
variable {n b : ℕ} {M : MatrixQ n} {u : DistQ n} {x : VecQ n}
def searchTime (n b j : ℕ) :=
  j*Scan.missTime n b+Scan.allowance n b (j*Rows.slot n (precision n b))
def mapTime (n b j : ℕ) :=
  let w := precision n b
  j*Scan.mapTime n b+Scan.endTime n w (j*Rows.slot n w)
def stage (n b j : ℕ) :=
  let w := precision n b
  diagTime n b+(j*Rows.slot n w+1+1)+(mapTime n b j+1+1)+(searchTime n b j+1+1)
theorem mono (n b : ℕ) {j k : ℕ} (h : j ≤ k) : stage n b j ≤ stage n b k := by
  unfold stage mapTime searchTime Scan.allowance Scan.eraseTime Scan.endTime
  dsimp only
  gcongr

def next (w : ℕ) (M : MatrixQ n) (u : DistQ n) (l : List (VecQ n)) :=
  State.next (base w M u) (Rows.rows w l)
def result (w : ℕ) (M : MatrixQ n) (u : DistQ n) (v : Option (VecQ n)) :=
  State.done (base w M u) (v.map (vector w))

variable (hm : WL.Sized b M) (hu : WL.Sized b u) (hx : WL.Sized b x)
  (l : List (VecQ n)) (hl : ∀ y ∈ l, WL.Sized b y)
include hm hu hx
theorem negative (h : (equation M u x x).value < 0) :
    let w := precision n b
    Within step (stage n b l.length) (next w M u (x::l)) (result w M u (some x)) := by
  intro w
  have t := diag hm hu hx (Rows.rows w l)
  dsimp only at t
  rw [decide_eq_true h] at t
  have s := stopT (base w M u) (Rows.rows w l) (vector w x)
  rw [Rows.length] at s
  exact (t.trans (.cons rfl (.exactT s))).mono
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

include hl
theorem positive (h : ¬(equation M u x x).value < 0) (hz : (equation M u x x).value ≠ 0) :
    let w := precision n b
    Within step (stage n b l.length) (next w M u (x::l))
      (next w M u (l.map fun y => project M u x y false)) := by
  intro w
  have t := diag hm hu hx (Rows.rows w l)
  dsimp only at t
  rw [decide_eq_false h,decide_eq_true hz] at t
  have g := (Scan.sweep hm hu hx l hl []).lift (g := step) (.scan false)
    (by intro i j e; simp only [step,e])
  simp only [Scan.cache,List.length_nil,add_zero,List.reverse_nil,List.nil_append] at g
  have z : Within step (diagTime n b+(mapTime n b l.length+1+1))
      (next w M u (x::l)) (next w M u (l.map fun y => project M u x y false)) :=
    t.trans (.cons rfl (g.trans (.one rfl)))
  exact z.mono (by unfold stage; dsimp only; omega)

def resolve (w : ℕ) (M : MatrixQ n) (u : DistQ n) (x : VecQ n) (l : List (VecQ n)) :
    Option (VecQ n) → State
  | none => next w M u l
  | some y => result w M u (some (project M u x y true))
theorem zero (h : (equation M u x x).value = 0) :
    let w := precision n b
    Within step (stage n b l.length) (next w M u (x::l))
      (resolve w M u x l (Machine.probe M u x l).1) := by
  intro w
  have t := diag hm hu hx (Rows.rows w l)
  dsimp only at t
  rw [decide_eq_false (not_lt.mpr h.ge),decide_eq_false (not_not.mpr h)] at t
  have g := (Scan.search hm hu hx l hl []).lift (g := step) (.scan true)
    (by intro i j e; simp only [step,e])
  simp only [Scan.cache,List.length_nil,add_zero,List.reverse_nil,List.nil_append] at g
  have z : Within step (diagTime n b+(searchTime n b l.length+1+1))
      (next w M u (x::l)) (resolve w M u x l (Machine.probe M u x l).1) :=
    t.trans (.cons rfl (g.trans (.one (by cases (Machine.probe M u x l).1 <;> rfl))))
  exact z.mono (by unfold stage; dsimp only; omega)
end GraphRegularity.Gate.Axis.Loop
