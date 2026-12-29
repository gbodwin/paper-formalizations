import Demands
namespace ShortcutRAM.Pre
open E Cmd Cache
variable {c : Config} {m t : Mem} {i j k u : Nat}

/-- Projection of the extraction phase onto the label and list banks.
The trace does not require a correct flow or even an in-range emitted label. -/
def sameLists (a b : Mem) := ∀ d, (d=10 ∨ d=11 ∨ d=12) → ∀ z, rd b d z = rd a d z
theorem sameRun (c : Config) (p : Cmd) (m : Mem)
    (safe : ∀ b, (b=10 ∨ b=11 ∨ b=12) → avoids b p = true) :
    sameLists m (act c p m) := fun _ hb _ => frame _ _ _ (safe _ hb) _

theorem sameReg (c : Config) (m : Mem) (i j : Nat) : sameLists m (setReg c m i j) := by
  intro d hd _
  exact read_other (by rcases hd with rfl|rfl|rfl <;> decide : 0%256 ≠ d%256)

def appendItem (c : Config) (m : Mem) (d v : Nat) :=
  let n := word c (rd m 11 d)
  wr c (wr c (wr c m 10 v (d+1)) 12 (word c (d*c.n)+n) v) 11 d (n+1)

inductive Log (c : Config) : Nat → Mem → Prop
 | empty {m : Mem} (h : ∀ b, (b=10 ∨ b=11 ∨ b=12) → ∀ j, rd m b j = 0) : Log c 0 m
 | frame {m t : Mem} {k : Nat} (prev : Log c k m) (unchanged : sameLists m t) : Log c k t
 | push {m : Mem} {k i v : Nat} (prev : Log c k m) (hi : i < slots c) : Log c (k+1) (appendItem c m i v)
 | slack {m : Mem} {k j : Nat} (prev : Log c k m) (le : k ≤ j) : Log c j m

def record (x : E) := store 10 (r 9) (x+1) >>ₛ
  store 12 (ix x (len x)) (r 9) >>ₛ store 11 x (len x+1)

theorem record_eq (h : Room c) (hi : i < c.n) (ei : register m 3 = i) :
    act c (record (r 3)) m = appendItem c m i ((r 9).eval c m) := by
  let v := (r 9).eval c m
  let n := word c (rd m 11 i)
  have e := small h hi (by decide) ei
  have one : (1:E).eval c m = 1 := h.fits (x:=1) (by omega)
  have a : (r 3+1).eval c m = i+1 := by
    rw [evaladd,e,one,h.fits (by omega : i+1 ≤ _+4*c.n*c.n*c.n)]
  let y := wr c m 10 v (i+1)
  have ey : register y 3 = i := (read_other (by decide : 10%256 ≠ 0%256)).trans ei
  have ey3 := small h hi (by decide) ey
  have ey9 : (r 9).eval c y = v := by
    unfold v y r
    rw [E.eval,E.eval,read_other (by decide : 10%256 ≠ 0%256)]
    rfl
  have leny : (len (r 3)).eval c y = n := by
    rw [len,E.eval,ey3]; unfold y; rw [read_other (by decide : 10%256 ≠ 11%256)]
  have idx : (ix (r 3) (len (r 3))).eval c y = word c (word c (i*c.n)+n) := by
    rw [ix,evaladd,evalmul,ey3,leny,N,E.eval,h.fits (by omega : c.n ≤ _+4*c.n*c.n*c.n)]
  let z := wr c y 12 (word c (word c (i*c.n)+n)) v
  have ez : register z 3 = i := (read_other (by decide : 12%256 ≠ 0%256)).trans ey
  have ez3 := small h hi (by decide) ez
  have lenz : (len (r 3)).eval c z = n := by
    rw [len,E.eval,ez3]; unfold z y
    rw [read_other (by decide : 12%256 ≠ 11%256),read_other (by decide : 10%256 ≠ 11%256)]
  rw [record,seq_act,store_act,a,seq_act,store_act,store_act,idx,ey9,ez3,evaladd,lenz]
  have one' : (1:E).eval c z = 1 := h.fits (x:=1) (by omega)
  rw [one']
  unfold appendItem wr
  simp only [ww,v,n]

def chooseLast := put 8 nodes >>ₛ
    (doFor 5 4 nodes fun y => guard (amt (r 7) y) (put 8 y))
def consume := store 7 (arc (r 7) (r 8)) (amt (r 7) (r 8)-1) >>ₛ put 7 (r 8)
def pick (x : E) := guard ((r 7 =ₛ 1) =ₛ 0) (
    put 8 nodes >>ₛ
    (doFor 5 4 nodes fun y => guard (amt (r 7) y) (put 8 y)) >>ₛ
    guard (reward (r 7) (r 8)) (put 9 ((r 7-2)/4) >>ₛ record x) >>ₛ consume)

theorem log_pick (h : Room c) (R : RangeOK c) (hi : i < slots c) (ei : register m 3 = i)
    (p : Log c k m) : Log c (k+1) (act c (pick (r 3)) m) := by
  rw [pick,guard_act]
  split
  · exact .slack p (by omega)
  let y := act c chooseLast m
  have e : register y 3 = i := (reg_fixed h _ _ (by decide)).trans ei
  have py := p.frame (sameRun c chooseLast m (by intro b hb; rcases hb with rfl|rfl|rfl <;> decide))
  have a : act c (put 8 nodes >>ₛ
      (doFor 5 4 nodes fun y => guard (amt (r 7) y) (put 8 y)) >>ₛ
      guard (reward (r 7) (r 8)) (put 9 ((r 7-2)/4) >>ₛ record (r 3)) >>ₛ consume) m =
      act c consume (act c (guard (reward (r 7) (r 8)) (put 9 ((r 7-2)/4) >>ₛ record (r 3))) y) := by
    simp only [seq_act,y,chooseLast]
  rw [a]
  apply Log.frame _ (sameRun _ _ _ (by intro b hb; rcases hb with rfl|rfl|rfl <;> decide))
  rw [guard_act]
  split
  · exact .slack py (by omega)
  let z := act c (put 9 ((r 7-2)/4)) y
  have ez : register z 3 = i := (reg_fixed h _ _ (by decide)).trans e
  rw [seq_act,record_eq h (Nat.lt_of_lt_of_le hi R.width) ez]
  exact .push (.frame py (sameRun _ _ _ (by intro b hb; rcases hb with rfl|rfl|rfl <;> decide))) hi
end ShortcutRAM.Pre
