import AddrBlock
namespace GraphRegularity.Gate.Addr
open Machine
variable {n w : ℕ} {r : Bank} {e : Env} {d : Data n}
def vec (d : Data n) (a : Bool) := if a then d.y else d.x
def side (a k : Bool) := if a then (if k then 4 else 3) else (if k then 2 else 1)
def arg (a k : Bool) (z : Reg) := getV (side a k) z
theorem argT {z : Reg} {i : Fin n} (h : Ready n r) (hm : e.mem = table w (cells d))
    (g : Ref r z i) (a k : Bool) :
    Builds r e w (arg a k z) (cap n w) (.lit (vec d a (k,i))) :=
  vectorT h hm (v := fun j => vec d a (k,j)) (t := side a k)
    (by cases a <;> cases k <;> rfl) (by cases a <;> cases k <;> decide) g

def single (a b : Bool) := bin .mul (getV 0 .i) (bin .plus
  (bin .mul (arg a true .i) (arg b true .i))
  (bin .mul (arg a false .i) (arg b false .i)))
def cross (a b : Bool) := bin .mul (bin .mul (getM .i .j) (arg a true .i)) (arg b false .j)
def pair (a b : Bool) := bin .minus (total .i zero (single a b))
  (total .i zero (total .j zero (cross a b)))
def singleTime (k : ℕ) := binTime k (binTime (binTime k k) (binTime k k))
def crossTime (k : ℕ) := binTime (binTime k k) k
def pairTime (n w : ℕ) :=
  let k := cap n w
  binTime (sumTime n k (singleTime k)) (sumTime n k (sumTime n k (crossTime k)))
theorem pairT (h : Loop n r) (hm : e.mem = table w (cells d)) (a b : Bool) :
    Builds r e w (pair a b) (pairTime n w) (equation d.M d.u (vec d a) (vec d b)) := by
  apply Builds.binT .minus
  · apply totalT .i h.hn (by decide) h.hi (zeroT h.toReady hm)
    intro i
    have u := h.toReady.set .i i.val (by decide) (by decide) (by decide)
    have t : Ref (put r .i i.val) .i i := ⟨by simp [put],by decide,by decide⟩
    exact Builds.binT .mul (vectorT u hm (t := 0) (v := d.u) rfl (by decide) t)
      (Builds.binT .plus
        (Builds.binT .mul (argT u hm t a true) (argT u hm t b true))
        (Builds.binT .mul (argT u hm t a false) (argT u hm t b false)))
  · apply doubleT h hm
    intro t i j ht u v _
    exact Builds.binT .mul (Builds.binT .mul (matrixT ht hm u v) (argT ht hm u a true))
      (argT ht hm v b false)
end GraphRegularity.Gate.Addr
