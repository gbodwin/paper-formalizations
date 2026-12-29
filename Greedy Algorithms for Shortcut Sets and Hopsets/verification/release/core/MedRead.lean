import RunQueue
namespace ShortcutRAM.Dense
open GreedyShortcuts Pre Cache E Cmd Queue
variable {c : Config} {m t u : Mem} {d i j k a l : ℕ} {xs ys : List Pair} {x : Pair}

def Points (c : Config) (m : Mem) (d l : ℕ) (p : ℕ → ℕ) :=
  staticRow c m d ∧ ∀ j < l, rd m 18 j = p j ∧ p j < size c d

variable {p : ℕ → ℕ}
theorem Points.fixed (s : Points c m d l p) (z : Cmd)
    (h1 : clear 1 z = true) (h3 : clear 3 z = true) (h2 : avoids 2 z = true)
    (h11 : avoids 11 z = true) (h12 : avoids 12 z = true) (h18 : avoids 18 z = true) :
    Points c (act c z m) d l p := by
  refine ⟨s.1.fixed _ h1 h3 h2 h11 h12,fun j hj => ?_⟩
  rw [frame _ _ _ h18];exact s.2 j hj

theorem Points.reg (s : Points c m d l p) {r : ℕ} (hr : r ≤ 64) (ne : r≠1) (ne' : r≠3)
    (v : ℕ) : Points c (setReg c m r v) d l p :=
  ⟨s.1.reg hr ne ne' v,fun j hj =>
    ⟨(read_other (by decide : 0%256≠18%256)).trans (s.2 j hj).1,(s.2 j hj).2⟩⟩

theorem Points.read (s : Points c m d l p) (R : RangeOK c) (hd : d < slots c)
    {a : E} (ea : a.eval c m = j) (hj : j < l) :
    (point a).eval c m = p j := by
  have h := (s.2 j hj).2.trans_le (R.lens _ hd)
  rw [point,E.eval,ea,(s.2 j hj).1];exact (space c).fits (by omega)

def ma (e : E) := atWord 16 e
def mkLen (e : E) := atWord 17 e
def mh (e : E) := mkLen e / 2
def mp (e : E) := ma e + mh e
def mr (e : E) := mkLen e - mh e - 1
def leftFan (e : E) := doFor 8 2 (mh e) fun j =>
  emit (r 3) (point (ma e+j)) (point (mp e))
def rightFan (e : E) := doFor 8 2 (mr e) fun j =>
  emit (r 3) (point (mp e)) (point (mp e+1+j))
def enqueueLeft (e : E) := pushMedian (ma e) (mh e)
def enqueueRight (e : E) := pushMedian (mp e+1) (mr e)
def medBody (e : E) := leftFan e >>ₛ rightFan e >>ₛ enqueueLeft e >>ₛ enqueueRight e

structure MedView (c : Config) (m : Mem) (a k : ℕ) : Prop where
  off : (ma (r 7)).eval c m = a
  half : (mh (r 7)).eval c m = k/2
  pivot : (mp (r 7)).eval c m = a+k/2
  next : (mp (r 7)+1).eval c m = a+k/2+1
  rest : (mr (r 7)).eval c m = k-k/2-1

theorem med_read (t : Tape MQ m i ((a,k)::xs)) (reg : register m 7=i)
    (hi : i ≤ 2*c.n) (low : a+k ≤ 2*c.n) : MedView c m a k := by
  have h := space c
  have idx := readR (c:=c) (by decide) reg (by unfold Fits;omega)
  have x : (ma (r 7)).eval c m = a := by
    rw [ma,E.eval,idx,show rd m 16 i=a from t.first.1];exact h.fits (by omega)
  have y : (mkLen (r 7)).eval c m = k := by
    rw [mkLen,E.eval,idx,show rd m 17 i=k from t.first.2];exact h.fits (by omega)
  have half : (mh (r 7)).eval c m = k/2 := by
    change word c ((mkLen (r 7)).eval c m / 2) = _
    rw [y];exact h.fits (by omega)
  have pivot : (mp (r 7)).eval c m = a+k/2 := by
    rw [mp,evaladd,x,half];exact h.fits (by omega)
  refine ⟨x,half,pivot,?_,?_⟩
  · rw [evaladd,pivot,show (1:E).eval c m=1 from rfl];exact h.fits (by omega)
  rw [mr,evalsub,evalsub,y,half,h.fits (x:=k-k/2) (by omega),show (1:E).eval c m=1 from rfl]
  exact h.fits (by omega)

theorem med_stable (c : Config) (m : Mem) (j x : ℕ) :
    (mh (r 7)).eval c (wr c m 16 j x) = (mh (r 7)).eval c m ∧
    (mr (r 7)).eval c (wr c m 16 j x) = (mr (r 7)).eval c m := by
  have h : (mkLen (r 7)).eval c (wr c m 16 j x) = (mkLen (r 7)).eval c m := by
    simp only [mkLen,r,E.eval,read_other (by decide : 16%256≠0%256),read_other (by decide : 16%256≠17%256)]
  have hh : (mh (r 7)).eval c (wr c m 16 j x) = (mh (r 7)).eval c m := by
    change word c ((mkLen (r 7)).eval c _ / 2) = _
    rw [h];rfl
  exact ⟨hh,by rw [mr,evalsub,evalsub,h,hh];rfl⟩
end ShortcutRAM.Dense
