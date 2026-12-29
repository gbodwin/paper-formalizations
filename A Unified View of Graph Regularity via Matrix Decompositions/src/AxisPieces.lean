import AxisScan
namespace GraphRegularity.Gate.Axis.Scan
open Machine Addr
variable {n b : ℕ} {d : Data n}
def popTime (n w : ℕ) := size n w+1+(size n w+1)+1
def pushTime (n w : ℕ) := size n w+1+1
def workTime (n b : ℕ) (z : Bool) :=
  Work.cost n (precision n b) (changeTime n b z)
theorem pop (z : Bool) (e : Base) (x : Store) (l a : Queue) (w : ℕ) (y : VecQ n) :
    Trace (step z) (popTime n w) (.next e x (Rows.encode (vector w y) ++ l) a)
      (.read e x a (.out l (vector w y))) := by
  have t := (Rows.pop l (vector w y)).lift (g := step z) (.read e x a)
    (by intro i j h; simp only [step,h])
  rw [lengthV] at t
  exact .cons (by generalize vector w y = v; cases v <;> rfl) t
theorem push (z : Bool) (e : Base) (x : Store) (l a : Queue) (w : ℕ) (y : VecQ n) :
    Trace (step z) (pushTime n w) (.push e x l (.push (vector w y) a))
      (.next e x l ((Rows.encode (vector w y)).reverse ++ a)) := by
  have t := (Rows.push a (vector w y)).lift (g := step z) (.push e x l)
    (by intro i j h; simp only [step,h])
  rw [lengthV] at t
  exact t.trans (.cons rfl (.refl _))
theorem act (hd : Sized b d) (l a : Queue) (z : Bool) :
    let w := precision n b
    let e := base w d.M d.u
    let x := vector w d.x
    let y := vector w d.y
    Within (step z) (workTime n b z) (.act l a (Work.begin e x y))
      (.act l a (.done e x y (vector w (project d.M d.u d.x d.y z)))) := by
  intro w e x y
  have t := changedT hd (e := Work.env w d) rfl z
  exact (Work.run (.act z) _ t).lift (g := step z) (.act l a)
    (by intro i j h; simp only [step,h])
def endTime (n w L : ℕ) := size n w+1+1+(L+1)+1
theorem finish (z : Bool) (e : Base) (a : Queue) (w : ℕ) (x : VecQ n) :
    Trace (step z) (endTime n w a.length) (.next e (vector w x) [] a) (.again e a.reverse) := by
  have u := releaseT z e (vector w x) a
  rw [lengthV] at u
  have t := (Rows.restore a []).lift (g := step z) (.restore e)
    (by intro i j h; simp only [step,h])
  rw [List.append_nil] at t
  have v : Trace (step z) (size n w+1+1) (.next e (vector w x) [] a)
      (.restore e (.restore a [])) := .cons rfl u
  exact (v.trans t).trans (.cons rfl (.refl _))
end GraphRegularity.Gate.Axis.Scan
