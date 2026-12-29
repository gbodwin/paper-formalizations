import Spanning.StageRun

namespace Spanning.Stage
open Finset Multi Color Scan Shuffle
variable {n l r j : ℕ} {I : Input n} {m : Mode}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Natural scalar cost with a single scale index. The setup of occupied
scales and the outer iteration are charged separately. -/
def charge (n j : ℕ) (r x : K) :=
  let h := (height n:K)
  let nk := (n:K)*(2*r*j)
  let a := (effort j (Nat.clog 2 n):K)+16
  (nk+n+x)*a+24*n+6+
    ((n:K)*(25*h+37)+nk*(60*h+73)+11+45*nk+70*n+29+33*x)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem charged (n j r x : ℕ) :
    (fee n j (2*r*j) x : K) = charge n j (r:K) x := by
  unfold charge fee limit Prepare.budget
  push_cast
  rfl

theorem charge_mono {r t x y : K} (n j : ℕ) (lr : r ≤ t) (lx : x ≤ y) :
    charge n j r x ≤ charge n j t y := by
  unfold charge
  dsimp only
  gcongr

theorem charge_nonnegative {d s δ r : K} (n j : ℕ)
    (dp : 0 ≤ d) (sp : 0 ≤ s) (δp : 0 < δ) (rp : 0 ≤ r) :
    0 ≤ charge n j r (oneLimit n j d δ s) := by
  have p := le_min (div_nonneg dp δp.le) sp
  unfold charge oneLimit
  dsimp only
  positivity

theorem charged_scale {d s δ t : K} {x : ℕ}
    (hn : 2 ≤ n) (lp : 0 < l) (jp : 0 < j) (δp : 0 < δ)
    (scale : δ ≤ 2*(l:K)) (sp : 0 ≤ s) (root : s^2 = d)
    (avg : (volume I.graph:K) = n*d) (ok : timely I.graph l j x) (rt : (r:K) ≤ t) :
    (fee n j (2*r*j) x:K) ≤ charge n j t (oneLimit n j d δ s) := by
  rw [charged]
  exact charge_mono n j rt (timely_bound (by omega) lp jp δp scale sp root avg ok)

end Spanning.Stage
