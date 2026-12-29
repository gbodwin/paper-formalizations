import RankAccess
namespace GraphRegularity.Gate.Rank
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w : ℕ} {A : QMat n} {d : Fin n → ℕ} {C D : Pair n} {e : Env}
def best (A : QMat n) (d : Fin n → ℕ) (C D : Pair n) :=
  if score A d C < score A d D then C else D
def ready (w : ℕ) (A : QMat n) (d : Fin n → ℕ) (l : List (Pair n)) (D : Pair n) :=
  State.next n (memory w (data A d)) (Level.masks l).reverse (Level.encode D) (record w (score A d D))
def per (n w : ℕ) := 2*n+1+1+(cost n w+(Minimum.time w+(2*n+1+1+1)+1))
theorem advance (h : LP.Input A b) (hn : ∀ p, 0 ≤ A p) (d : Fin n → ℕ)
    (C D : Pair n) (l : List (Pair n)) :
    let w := precision n (b+W d)
    Within step (per n w) (ready w A d (l++[C]) D) (ready w A d l (best A d C D)) := by
  intro w
  let m := memory w (data A d)
  let y := (Level.masks l).reverse
  let u := Level.encode D
  let a := Level.encode C
  let x := record w (score A d D)
  let z := record w (score A d C)
  have p := takeRow n m u x C l
  have t := (compute h hn d C).lift (g:=step) (.eval y u x)
    (by intro i j h; simp only [step,h])
  have q := (Minimum.choose false w _ _ (fit h hn d D) (fit h hn d C)).lift (g:=step)
    (.cmp n m y u a) (by intro i j h; simp only [step,h])
  have eq : ready w A d (l++[C]) D = State.next n m (a.reverse ++ y) u x := by
    simp [ready,m,a,y,u,x,Level.masks]
  rw [eq]
  refine p.trans (t.trans (.cons rfl ((Within.exactT q).trans ?_)))
  unfold best
  by_cases v : score A d C < score A d D
  · rw [ite_eq_left v]
    simp only [decide_eq_false (not_le.mpr v),Bool.not_false,Bool.false_or,↓reduceIte]
    have g := clearT n m y a z (Level.encode D)
    rw [size] at g
    exact .cons rfl g
  · rw [ite_eq_right v]
    simp only [decide_eq_true (le_of_not_gt v),Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte]
    have g := clearT n m y u x (Level.encode C)
    rw [size] at g
    exact .cons rfl g
end GraphRegularity.Gate.Rank
