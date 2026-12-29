import AllPasses
namespace ShortcutRAM.Dense
open GreedyShortcuts Pre Cache E Cmd Queue
variable {c : Config} {m t u : Mem} {d i j k a l : ℕ} {xs ys : List Pair} {x : Pair}

structure Layout where
  tail : ℕ
  bank : ℕ
  leaf : ℕ

def BQ : Layout := ⟨5,14,2⟩
def MQ : Layout := ⟨6,16,1⟩

def Tape (q : Layout) (m : Mem) (i : ℕ) (xs : List Pair) :=
  register m q.tail = i+xs.length ∧ ∀ j (h : j < xs.length),
    rd m q.bank (i+j) = xs[j].1 ∧ rd m (q.bank+1) (i+j) = xs[j].2

variable {q : Layout}
theorem Tape.move (p : Tape q m i xs) (a : register t q.tail = register m q.tail)
    (b : ∀ j, rd t q.bank j = rd m q.bank j) (e : ∀ j, rd t (q.bank+1) j = rd m (q.bank+1) j) :
    Tape q t i xs :=
  ⟨a.trans p.1,fun j h => ⟨(b _).trans (p.2 j h).1,(e _).trans (p.2 j h).2⟩⟩

theorem Tape.fixed (p : Tape q m i xs) (c : Config) (z : Cmd) (h : clear q.tail z = true)
    (b : avoids q.bank z = true) (e : avoids (q.bank+1) z = true) : Tape q (act c z m) i xs :=
  p.move (reg_fixed (space c) _ _ h) (frame _ _ _ b) (frame _ _ _ e)

def Layout.OK (q : Layout) := q=BQ ∨ q=MQ
theorem Tape.reg (p : Tape q m i xs) (hq : q.OK) (c : Config) {r : ℕ}
    (hr : r ≤ 64) (ne : r ≠ q.tail) (v : ℕ) : Tape q (setReg c m r v) i xs := by
  apply p.move (get_other (space c) hr ne)
  · intro j;exact read_other (by rcases hq with rfl|rfl <;> decide)
  intro j;exact read_other (by rcases hq with rfl|rfl <;> decide)

theorem Tape.first (p : Tape q m i (x::xs)) :
    rd m q.bank i = x.1 ∧ rd m (q.bank+1) i = x.2 := by
  simpa using! p.2 0 (by simp)

theorem Tape.pop (p : Tape q m i (x::xs)) : Tape q m (i+1) xs := by
  refine ⟨by rw [p.1,List.length_cons];omega,fun j h => ?_⟩
  simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using! p.2 (j+1) (by simpa)

def Fits (c : Config) (n : ℕ) := n ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n

theorem readR {r : ℕ} (hr : r ≤ 64) (e : register m r = a) (b : Fits c a) :
    (ShortcutRAM.r r).eval c m = a := reg_of (space c) hr e ((space c).fits b)

theorem Tape.snoc (p : Tape q m i xs) (hq : q.OK) (fit : Fits c (i+xs.length+1))
    (ha : Fits c a) (hk : Fits c k) :
    Tape q (setReg c (wr c (wr c m q.bank (i+xs.length) a) (q.bank+1) (i+xs.length) k)
      q.tail (i+xs.length+1)) i (xs++[(a,k)]) := by
  have h := space c
  refine ⟨by rw [set_get h (by rcases hq with rfl|rfl <;> decide) fit,List.length_append];simp [add_assoc],
    fun j hj => ?_⟩
  have lo : Fits c (i+xs.length) := by unfold Fits at *;omega
  have ne : (q.bank+1)%256 ≠ q.bank%256 := by rcases hq with rfl|rfl <;> decide
  have no : 0%256 ≠ q.bank%256 := by rcases hq with rfl|rfl <;> decide
  have no' : 0%256 ≠ (q.bank+1)%256 := by rcases hq with rfl|rfl <;> decide
  unfold setReg
  rw [read_other no,read_other ne,read_write,read_other no',read_write,read_other ne.symm,h.fits lo,
    h.fits ha,h.fits hk]
  by_cases lt : j < xs.length
  · have neq : i+xs.length ≠ i+j := by omega
    simp only [neq,and_false,ite_false,List.getElem_append_left lt];exact p.2 j lt
  have eq : j = xs.length := by simp at hj;omega
  subst j;simp

def enqueue (q : Layout) (a k : E) :=
  guard ((lit q.leaf) <ₛ k) (store q.bank (r q.tail) a >>ₛ store (q.bank+1) (r q.tail) k >>ₛ up q.tail)
def keepQ (q : Layout) (a k : ℕ) := if q.leaf < k then [(a,k)] else []

theorem enqueue_exact (p : Tape q m i xs) (hq : q.OK) (fit : Fits c (i+xs.length+1))
    (ha : Fits c a) (hk : Fits c k) {v w : E} (ea : v.eval c m = a) (ek : w.eval c m = k)
    (ek' : w.eval c (wr c m q.bank (i+xs.length) a) = k) :
    Tape q (act c (enqueue q v w) m) i (xs ++ keepQ q a k) := by
  have h := space c
  have hl : (lit q.leaf).eval c m=q.leaf := by rcases hq with rfl|rfl <;> rfl
  rw [enqueue,guard_act,test_lt,hl,ek,keepQ]
  split
  · rw [ite_eq_right Nat.one_ne_zero,seq_act,seq_act,store_act]
    have hr : q.tail ≤ 64 := by rcases hq with rfl|rfl <;> decide
    have le : Fits c (i+xs.length) := by unfold Fits at *;omega
    have z := readR hr p.1 le
    rw [store_act,z,ea]
    let t := wr c m q.bank (i+xs.length) a
    have z' : register t q.tail = i+xs.length :=
      (read_other (by rcases hq with rfl|rfl <;> decide : q.bank%256≠0%256)).trans p.1
    let u := wr c t (q.bank+1) (i+xs.length) k
    have z'' : register u q.tail = i+xs.length :=
      (read_other (by rcases hq with rfl|rfl <;> decide : (q.bank+1)%256≠0%256)).trans z'
    rw [readR hr z' le,ek',up,put_act h hr,evaladd,readR hr z'' le,
      show (1:E).eval c u=1 from rfl,h.fits fit]
    exact p.snoc hq fit ha hk
  rw [ite_eq_left rfl,List.append_nil];exact p
end ShortcutRAM.Dense
