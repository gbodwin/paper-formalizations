import KeyProbe
namespace GraphRegularity.Gate.Key
open Addr Machine
variable {n r w : ℕ} {a : Bank} {e : Env} {C : Fin r → Cut (Fin n)}
  {U X : Finset (Fin n)} {d : DistQ n} {D : ℕ}
def countCmd := Addr.total .i zero (firstCmd one)
def countTime (n w : ℕ) := sumTime n (cap n w) (testTime n (cap n w))
def sumCmd (z : Bool) :=
  let t := tagCmd (getV 0 .i)
  Addr.total .i zero (if z then nextCmd t else firstCmd t)
def sumCost (n r w : ℕ) := sumTime n (cap n w) (testTime n (tagTime n r (cap n w)))
def fieldCmd := bin .div (bin .mul (getV 1 .i) (sumCmd false)) (sumCmd true)
def fieldCost (n r w : ℕ) := binTime (binTime (cap n w) (sumCost n r w)) (sumCost n r w)

theorem countRun (h : Loop n a) (hm : e.mem = memory w (data d D)) (hg : e.grid = grid C U X) :
    Builds a e w countCmd (countTime n w) (countE X) := by
  apply totalT .i h.hn (by decide) h.hi (zeroT h.toReady (d := data d D) hm)
  intro i
  have p := h.toReady.set .i i.val (by decide) (by decide) (by decide)
  have t := selector p hg i (by simp [put]) false (oneT p (d := data d D) hm)
    (zeroT p (d := data d D) hm)
  cases u : mark X i <;> simpa [u] using t

theorem sumRun (h : Loop n a) (hm : e.mem = memory w (data d D)) (hg : e.grid = grid C U X)
    (j : ℕ) (hj : j < (indices r).length) (hp : a .p = j) (z : Bool) :
    Builds a e w (sumCmd z) (sumCost n r w)
      (collect (termE C d (if z then U else X) (indices r)[j])) := by
  apply totalT .i h.hn (by decide) h.hi (zeroT h.toReady (d := data d D) hm)
  intro i
  have p := h.toReady.set .i i.val (by decide) (by decide) (by decide)
  have m := vectorT p (d := data d D) hm (v := d) (t := 0) rfl (by decide)
    (z := .i) (i := i) ⟨by simp [put],by decide,by decide⟩
  have u := zeroT p (d := data d D) hm
  have t := readTag p hg i (by simp [put]) j hj (by simp [put,hp]) m u
  have g := selector p hg i (by simp [put]) z t (u.mono (by unfold tagTime; dsimp; omega))
  cases x : mark (if z then U else X) i <;> cases y : tag C (indices r)[j] i <;>
    simpa [termE,x,y] using g

theorem fieldRun [NeZero n] (h : Loop n a) (hm : e.mem = memory w (data d D))
    (hg : e.grid = grid C U X) (j : ℕ) (hj : j < (indices r).length) (hp : a .p = j) :
    Builds a e w fieldCmd (fieldCost n r w) (fieldE C U X d D (indices r)[j]) := by
  have m := vectorT h.toReady (d := data d D) hm (v := fun _ => (D:ℚ)) (t := 1) rfl
    (by decide) (z := .i) (i := 0) ⟨h.hi,by decide,by decide⟩
  have g := sumRun h (d := d) (D := D) (w := w) hm hg j hj hp
  exact Builds.binT .div (m.binT .mul (g false)) (g true)
end GraphRegularity.Gate.Key
