import TreeReady
import OrbitRead
namespace GraphRegularity.Gate.Balanced.Buffer
open Machine Addr Cost
variable {n b D : ℕ} {w : DistQ n} {e : Env} {r : Bank}
def data (D : ℕ) (w : DistQ n) := 0::1::(D:ℚ)::Addr.row w
def buf (W D : ℕ) (w : DistQ n) := table W (data D w)
def unit (i : ℕ) := Orbit.read i ⋉ .save
def ticks (n W i : ℕ) := Orbit.cost W i+saveTime W (Key.K n)+1
theorem unitT {i : ℕ} {x : ℚ} (h : Ready n r) (hm : e.mem = buf (Key.width n b) D w)
    (g : At (data D w) i x) (hx : Bits b (x:ℝ)) :
    let W := Key.width n b
    Runs (unit i) (ticks n W i) r e [] r (store e (record W x)) [] :=
  commit (Orbit.readT h (w:=Key.width n b) hm g) hx (Nat.zero_le _)
def lane (i : ℕ) := each .i (unit i)
def laneTime (n W i : ℕ) := eachTime n (ticks n W i)
theorem laneT {i : ℕ} {x : ℚ} (h : Ready n r) (z : r .i = 0)
    (hm : e.mem = buf (Key.width n b) D w) (g : At (data D w) i x) (hx : Bits b (x:ℝ)) :
    let W := Key.width n b
    Runs (lane i) (laneTime n W i) r e [] r (store e (vcode W (fun _ : Fin n => x))) [] := by
  intro W
  rw [vcode_eq]
  unfold lane laneTime
  apply batch .i h.hn (by decide) z
  intro j t
  exact unitT (e:=store e t) (h.set .i j.val (by decide) (by decide) (by decide)) hm g hx
def blank := each .j (lane 0)
def blankTime (n W : ℕ) := eachTime n (laneTime n W 0)
theorem zeros (hm : e.mem = buf (Key.width n b) D w) :
    let W := Key.width n b
    Runs blank (blankTime n W) (fresh n) e [] (fresh n) (store e (mcode W (0 : MatrixQ n))) [] := by
  intro W
  unfold blank blankTime mcode
  apply batch (n:=n) (r:=fresh n) .j rfl (by decide) rfl
  intro j t
  have h := (loopReady n).toReady.set .j j.val (by decide) (by decide) (by decide)
  exact laneT (i:=0) (x:=0) (e:=store e t) h rfl hm rfl (by rw [Rat.cast_zero];exact Bits.zero)

def amounts := each .i (((Launch.ptr 3 ⋉ .add .i .ptr) ⋉ .load) ⋉ .save)
def amountsTime (n W : ℕ) :=
  eachTime n (Launch.seek 3+addCost n+1+readTime W (3+n)+1+saveTime W (Key.K n)+1)
theorem weights (hm : e.mem = buf (Key.width n b) D w) (hw : WL.Sized b w) :
    let W := Key.width n b
    Runs amounts (amountsTime n W) (fresh n) e [] (fresh n) (store e (vcode W w)) [] := by
  intro W
  rw [vcode_eq]
  unfold amounts amountsTime
  apply batch (n:=n) (r:=fresh n) .i rfl (by decide) rfl
  intro i t
  let a := put (fresh n) .i i.val
  have h := (loopReady n).toReady.set .i i.val (by decide) (by decide) (by decide)
  have l := (Launch.ptrT h 3).seq (plus a .i (by decide))
  rw [show a .i=i.val from rfl] at l
  have u : At (data D w) (3+i.val) (w i) := by simp [At,data,Addr.row,show 3+i.val=i.val+3 by omega]
  obtain ⟨q,z⟩ := List.getElem?_eq_some_iff.mp u
  have f := literal (e:=store e t) (w:=W) h.hp hm l q
  rw [z] at f
  exact commit (b:=b) (K:=Key.K n) (f.mono (show _ ≤ Launch.seek 3+addCost n+1+readTime W (3+n)+1 by
    unfold addCost readTime readCost;gcongr <;> omega)) (hw i) (Nat.zero_le _)
end GraphRegularity.Gate.Balanced.Buffer
