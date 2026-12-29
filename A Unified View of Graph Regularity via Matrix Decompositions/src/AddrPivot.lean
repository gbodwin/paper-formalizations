import AddrPair
namespace GraphRegularity.Gate.Addr
open Machine
variable {n w : ℕ} {r : Bank} {e : Env} {d : Data n}
def direction := bin .plus (pair false true) (pair true false)
def ratio (z : Bool) :=
  if z then bin .div (bin .minus zero (bin .plus (pair true true) one)) direction
  else bin .div (bin .minus zero direction) (bin .plus (pair false false) (pair false false))
def pivot (z sideBit : Bool) :=
  bin .plus (arg true sideBit .p) (bin .mul (ratio z) (arg false sideBit .p))
def ratioTime (n w : ℕ) (z : Bool) :=
  let k := cap n w
  let p := pairTime n w
  let t := binTime p p
  if z then binTime (binTime k (binTime p k)) t else binTime (binTime k t) t
def pivotTime (n w : ℕ) (z : Bool) :=
  binTime (cap n w) (binTime (ratioTime n w z) (cap n w))

theorem ratioT (h : Loop n r) (hm : e.mem = table w (cells d)) (z : Bool) :
    Builds r e w (ratio z) (ratioTime n w z) (shift d.M d.u d.x d.y z) := by
  have a := zeroT h.toReady hm
  have q := pairT h hm false false
  have t := Builds.binT .plus (pairT h hm false true) (pairT h hm true false)
  cases z
  · exact Builds.binT .div (a.binT .minus t) (q.binT .plus q)
  · exact Builds.binT .div
      (a.binT .minus ((pairT h hm true true).binT .plus (oneT h.toReady hm))) t

theorem pivotT (h : Loop n r) (hm : e.mem = table w (cells d))
    (z sideBit : Bool) (i : Fin n) (hp : r .p = i.val) :
    Builds r e w (pivot z sideBit) (pivotTime n w z)
      (adjust d.M d.u d.x d.y z (sideBit,i)) := by
  have a : Ref r .p i := ⟨hp,by decide,by decide⟩
  exact Builds.binT .plus (argT h.toReady hm a true sideBit)
    (Builds.binT .mul (ratioT h hm z) (argT h.toReady hm a false sideBit))
end GraphRegularity.Gate.Addr
