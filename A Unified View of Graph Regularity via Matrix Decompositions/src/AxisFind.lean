import AxisPieces
namespace GraphRegularity.Gate.Axis.Scan
open Machine Addr
variable {n b : ℕ} {d : Data n}
def seekTime (n b : ℕ) := popTime n (precision n b)+(Test.time n b true+1)
theorem seek (hd : Sized b d) (l a : Queue) :
    let w := precision n b
    let e := base w d.M d.u
    let p := vector w d.x
    let y := vector w d.y
    let v := (sym d.M d.u d.x d.y).value
    Within (step true) (seekTime n b)
      (.next e p (Rows.encode y ++ l) a)
      (.probe l a (.done e p y (decide (v < 0)) (decide (v ≠ 0)))) := by
  intro w e p y v
  have t := (Test.check hd true).lift (g := step true) (.probe l a)
    (by intro i j h; simp only [step,h])
  exact (Within.exactT (pop true e p l a w d.y)).trans (.cons rfl t)

def missTime (n b : ℕ) := seekTime n b+(pushTime n (precision n b)+1)
theorem miss (hd : Sized b d) (l a : Queue) (h : ¬(sym d.M d.u d.x d.y).value ≠ 0) :
    let w := precision n b
    let e := base w d.M d.u
    let p := vector w d.x
    let y := vector w d.y
    Within (step true) (missTime n b)
      (.next e p (Rows.encode y ++ l) a)
      (.next e p l ((Rows.encode y).reverse ++ a)) := by
  intro w e p y
  have t := seek hd l a
  dsimp only at t
  rw [decide_eq_false h] at t
  exact t.trans (.cons rfl (.exactT (push true e p l a w d.y)))

def foundTime (n b : ℕ) := seekTime n b+(workTime n b true+1)
def eraseTime (n w L : ℕ) := size n w+(size n w+(L+1))+1
theorem found (hd : Sized b d) (l a : Queue) (h : (sym d.M d.u d.x d.y).value ≠ 0) :
    let w := precision n b
    let e := base w d.M d.u
    let p := vector w d.x
    let y := vector w d.y
    let v := vector w (project d.M d.u d.x d.y true)
    Within (step true) (foundTime n b+eraseTime n w (l.length+a.length))
      (.next e p (Rows.encode y ++ l) a) (.hit e v) := by
  intro w e p y v
  have t := seek hd l a
  dsimp only at t
  rw [decide_eq_true h] at t
  have z := wipeT true e p y v l a
  rw [lengthV,lengthV,← Nat.add_assoc l.length] at z
  exact (t.trans (.cons rfl (act hd l a true))).trans (.cons rfl (.exactT z))
end GraphRegularity.Gate.Axis.Scan
