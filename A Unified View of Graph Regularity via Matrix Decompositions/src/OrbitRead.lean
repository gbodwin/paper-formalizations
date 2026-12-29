import LaunchMachine
import SelectEnd
import AxisEliminate
namespace GraphRegularity.Gate.Orbit
open Machine Addr Cost
variable {n w b : ℕ} {e : Env} {r : Bank} {xs : List ℚ}
def read (i : ℕ) := Launch.ptr i ⋉ .load
def cost (w i : ℕ) := Launch.seek i+readTime w i+1
theorem readT {x : ℚ} {i : ℕ} (h : Ready n r) (hm : e.mem = table w xs) (a : At xs i x) :
    Builds r e w (read i) (cost w i) (.lit x) := by
  obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp a
  exact literal h.hp hm (Launch.ptrT h i) u
theorem limit {i k : ℕ} (h : i ≤ k) : cost w i ≤ cost w k := by
  unfold cost Launch.seek readTime readCost
  gcongr

def chooseBit (active : Bool) := if active then choose .i .j (read 1) (read 0) else read 0
def charge (n w : ℕ) := chooseTime n (cost w 1)
def digit (a : Bool) (i j : Fin n) : ℚ := if a && decide (i=j) then 1 else 0
theorem bitT {i j : Fin n} (h : Ready n r) (hm : e.mem = table w (0::1::xs))
    (hg : e.grid = Pack.grid n) (f : Ref r .i i) (g : Ref r .j j) (a : Bool) :
    Builds r e w (chooseBit a) (charge n w) (.lit (digit a i j)) := by
  have z := (readT h hm (i:=0) (x:=0) rfl).mono (limit (k:=1) (by decide))
  cases a with
  | false => exact z.mono (by unfold charge chooseTime;dsimp only;omega)
  | true =>
    have l := chooseT (P:=Occ.discrete (Equiv.refl (Fin n))) h hg f g (readT h hm (i:=1) (x:=1) rfl) z
    change Builds _ _ _ _ _ (if i=j then _ else _) at l
    by_cases u : i=j <;> simpa [chooseBit,digit,u,charge] using l

def lane (a : Bool) := each .j (chooseBit a ⋉ .save)
def laneCost (n w : ℕ) := eachTime n (charge n w+saveTime w (adjOps n)+1)
def bank (n k : ℕ) := put (fresh n) .i k
theorem laneT (b : ℕ) (i : Fin n) (a : Bool) (hm : e.mem = table (precision n b) (0::1::xs))
    (hg : e.grid = Pack.grid n) :
    let w := precision n b
    Runs (lane a) (laneCost n w) (bank n i.val) e [] (bank n i.val)
      (store e (vcode w (digit a i))) [] := by
  intro w
  rw [vcode_eq]
  unfold lane laneCost
  apply batch (r:=bank n i.val) (n:=n) .j rfl (by decide) rfl
  intro j t
  have h := ((loopReady n).toReady.set .i i.val (by decide) (by decide) (by decide)).set
    .j j.val (by decide) (by decide) (by decide)
  have v := bitT (i:=i) (j:=j) (e:=store e t) h hm hg ⟨rfl,by decide,by decide⟩
    ⟨rfl,by decide,by decide⟩ a
  apply commit (b:=b) v _ (Nat.zero_le _)
  change Bits b ((digit a i j:ℚ):ℝ)
  unfold digit
  split
  · exact WL.oneBit
  · rw [Rat.cast_zero];exact Bits.zero
end GraphRegularity.Gate.Orbit
