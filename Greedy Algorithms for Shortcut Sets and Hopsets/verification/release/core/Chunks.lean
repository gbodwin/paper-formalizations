import DoubleLoop
namespace ShortcutRAM.Dense
open GreedyShortcuts Pre Cache E Cmd Queue
variable {c : Config} {m t u : Mem} {d i j k a l : ℕ} {xs ys : List Pair} {x : Pair}
open PathBlocks PathFour
variable {b : ℕ}
open PathOutput (endpoint count_le_size endpoint_even endpoint_odd)

def bc (j : E) := ba+j*r 10
def bz (j : E) := least (bc j+r 10) (ba+bk)
def bp (j : E) := pushBlock (bc j) (bz j-bc j)
def speak (j : E) := doFor 13 1 (bz j-bc j) fun t =>
    emit (r 3) (bc j) (bc j+t) >>ₛ emit (r 3) (bc j+t) (bz j-1)
def saveA (j : E) := store 18 (2*j) (bc j)
def saveB (j : E) := store 18 (2*j+1) (bz j-1)
def eachChunk (j : E) := saveA j >>ₛ saveB j >>ₛ bp j >>ₛ speak j

structure Info (c : Config) (m : Mem) (a k b j : ℕ) : Prop where
  head : Header c m a k
  len : register m 10=b
  idx : register m 11=j
  low : a+k ≤ c.n
  pos : 0 < b
  lim : b ≤ c.n
  lt : j < PathBlocks.count k b

theorem Info.fixed (p : Info c m a k b j) (z : Cmd)
    (h : clear 4 z = true) (h14 : avoids 14 z = true) (h15 : avoids 15 z = true)
    (h10 : clear 10 z = true) (h11 : clear 11 z = true) : Info c (act c z m) a k b j :=
  ⟨p.head.fixed _ h h14 h15,(reg_fixed (space c) _ _ h10).trans p.len,
    (reg_fixed (space c) _ _ h11).trans p.idx,p.low,p.pos,p.lim,p.lt⟩

theorem Info.read (p : Info c m a k b j) :
    (bc (r 11)).eval c m = a+PathBlocks.start b j ∧
    (bz (r 11)-1).eval c m = a+last k b j ∧
    (bz (r 11)-bc (r 11)).eval c m = PathBlocks.size k b j := by
  have h := space c
  have lim := p.lim
  have low := p.low
  have lt := (index_iff k j p.pos).mp p.lt
  have bound := p.lt.trans_le (count_le_size k p.pos)
  have eb := readR (c:=c) (by decide) p.len (by unfold Fits;omega)
  have ej := readR (c:=c) (by decide) p.idx (by unfold Fits;omega)
  have e : (bc (r 11)).eval c m = a+j*b := by
    rw [bc,evaladd,evalmul,p.head.1,eb,ej,h.fits (x:=j*b) (by omega)];exact h.fits (by omega)
  have z : (bz (r 11)).eval c m = a+stop k b j := by
    change word c (min ((bc (r 11)+r 10).eval c m) ((ba+bk).eval c m)) = _
    rw [evaladd,evaladd,e,eb,p.head.1,p.head.2,h.fits (x:=a+j*b+b) (by omega),h.fits (x:=a+k) (by omega),
      h.fits (x:=min (a+j*b+b) (a+k)) (by omega),stop,Nat.succ_mul]
    omega
  obtain ⟨bs,be,_⟩ := block_bounds k j p.pos p.lt
  unfold PathBlocks.start at bs
  refine ⟨e,?_,?_⟩
  · rw [evalsub,z,show (1:E).eval c m=1 from rfl,h.fits (x:=a+stop k b j-1) (by omega),last];omega
  rw [evalsub,z,e,h.fits (x:=a+stop k b j-(a+j*b)) (by omega),PathBlocks.size,PathBlocks.start];omega

theorem push_child (p : Info c m a k b j) (tape : Tape BQ m i ((a,k)::xs)) (reg : register m 4=i)
    (hi : i+((a,k)::xs).length ≤ 3*c.n) :
    Tape BQ (act c (bp (r 11)) m) i
      ((a,k)::(xs++keepQ BQ (a+PathBlocks.start b j) (PathBlocks.size k b j))) := by
  have h := space c
  have low := p.low
  obtain ⟨bs,be,sz⟩ := block_bounds k j p.pos p.lt
  have lim := p.lim
  apply enqueue_exact tape (.inl rfl) (by unfold Fits;omega) (by unfold Fits;omega)
    (by unfold Fits;omega) p.read.1 p.read.2.2
  let n := i+((a,k)::xs).length
  let z := wr c m 14 n (a+PathBlocks.start b j)
  have gt : i < n := by simp [n]
  have nf : word c n=n := h.fits (by unfold n;omega)
  have idx : (r 4).eval c z = i :=
    readR (by decide) ((read_other (by decide : 14%256≠0%256)).trans reg) (by unfold Fits;omega)
  have head : Header c z a k := by
    constructor
    · rw [ba,E.eval,idx,show rd z 14 i = rd m 14 i by
        rw [show z = wr c m 14 n _ from rfl,read_write,nf,ite_eq_right (fun e => gt.ne e.2.symm)],
        show rd m 14 i=a from tape.first.1]
      exact h.fits (by omega)
    rw [bk,E.eval,idx,show rd z 15 i = rd m 15 i from read_other (by decide),
      show rd m 15 i=k from tape.first.2];exact h.fits (by omega)
  have q : Info c z a k b j :=
    ⟨head,(read_other (by decide : 14%256≠0%256)).trans p.len,
      (read_other (by decide : 14%256≠0%256)).trans p.idx,low,p.pos,lim,p.lt⟩
  exact q.read.2.2
end ShortcutRAM.Dense
