import LearnRead
import LearnMath
namespace GraphRegularity.Gate.LearnRun
open Machine Addr Orbit Cost
variable {n w j b : ℕ} {P : ℚ} {e : Env} {r : Bank}
variable {x p a : DistQ n} {v : VecQ n} {i : Fin n}
def mul (k : ℕ) (z : Reg) := bin .mul (entry k z) (entry k z)
def sq (z : Reg) := bin .plus (mul 1 z) (mul 0 z)
def sqT (n w : ℕ) :=
  let t := indexTime n w
  binTime (binTime (t 1) (t 1)) (binTime (t 0) (t 0))
def axes (v : VecQ n) : List (DistQ n) := [fun i => v (false,i),fun i => v (true,i)]
theorem square {z : Reg} (h : Ready n r) (hm : e.mem = mem w j P (axes v)) (hi : Ref r z i) :
    Builds r e w (sq z) (sqT n w) (WL.squareE v i) := by
  have a := entryT h hm hi (k:=0) (x:=fun t => v (false,t)) rfl
  have c := entryT h hm hi (k:=1) (x:=fun t => v (true,t)) rfl
  exact Builds.binT .plus (Builds.binT .mul c c) (Builds.binT .mul a a)
def boundCode :=
  let t := bin .plus (Orbit.read 1) (Orbit.read 1)
  bin .mul (bin .mul (bin .plus t t) (Orbit.read 2)) (Orbit.read 3)
def boundTime (w : ℕ) :=
  let k := Orbit.cost w
  let t := binTime (k 1) (k 1)
  binTime (binTime (binTime t t) (k 2)) (k 3)
def pay := bin .mul boundCode (bin .div (sq .i) (Addr.total .j (Orbit.read 0) (sq .j)))
def payTime (n w : ℕ) :=
  binTime (boundTime w) (binTime (sqT n w) (sumTime n (Orbit.cost w 0) (sqT n w)))
theorem payT (h : Ready n r) (hz : r .j = 0) (hm : e.mem = mem w j P (axes v))
    (hi : Ref r .i i) : Builds r e w pay (payTime n w) (reward j v i) := by
  have l := square h hm hi
  have g : e.mem = table w (data n j P (axes v)) := hm
  have z := readT h g (i:=0) (x:=0) rfl
  have u := readT h g (i:=1) (x:=1) rfl
  have d := Builds.binT .plus u u
  have c := Builds.binT .mul (Builds.binT .mul (Builds.binT .plus d d) (readT h g (i:=2) (x:=n) rfl))
    (readT h g (i:=3) (x:=j) rfl)
  have t := totalT .j h.hn (by decide) hz z (WL.squareE v) (a:=sq .j) (k:=sqT n w)
    (fun k => square (i:=k) (z:=.j) (h.set .j k.val (by decide) (by decide) (by decide))
      hm ⟨rfl,by decide,by decide⟩)
  exact Builds.binT .mul c (Builds.binT .div l t)

def update := bin .minus (bin .plus (entry 0 .i) (entry 2 .i))
  (Addr.total .j (Orbit.read 0) (bin .mul (entry 1 .j) (entry 2 .j)))
def updateTime (n w : ℕ) :=
  let t := indexTime n w
  binTime (binTime (t 0) (t 2)) (sumTime n (Orbit.cost w 0) (binTime (t 1) (t 2)))
theorem updateT (h : Ready n r) (hz : r .j = 0) (hm : e.mem = mem w j P [x,p,a])
    (hi : Ref r .i i) : Builds r e w update (updateTime n w) (raw x p a i) := by
  have l := Builds.binT .plus (entryT h hm hi (k:=0) (x:=x) rfl) (entryT h hm hi (k:=2) (x:=a) rfl)
  have z := readT h (xs:=data n j P [x,p,a]) hm (i:=0) (x:=0) rfl
  apply Builds.binT .minus l
  apply totalT .j h.hn (by decide) hz z
  intro k
  have t := h.set .j k.val (by decide) (by decide) (by decide)
  have d : Ref (put r .j k.val) .j k := ⟨rfl,by decide,by decide⟩
  exact Builds.binT .mul (entryT t hm d (k:=1) (x:=p) rfl) (entryT t hm d (k:=2) (x:=a) rfl)
end GraphRegularity.Gate.LearnRun
