import Tree
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow CanonicalSegments DirectedPaths FiniteDifferenceConstraints Pre Cache E Cmd
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {k i : ℕ} {f : Flow (graph c) k i} {m t u : Mem} {x y : Node c}

def Inc (c : Config) (m t : Mem) (x y : Node c) := ∀ a b,
  A c t a b = A c m a b + if a=x ∧ b=y then 1 else 0

def Balance (c : Config) (i : ℕ) (m : Mem) (y : Node c) := ∀ j,
  (∑ a, A c m j a) + (if j=.sink then i+1 else 0) =
  (∑ a, A c m a j) + (if j=.source then i else 0) + if j=y then 1 else 0

theorem Inc.bal (inc : Inc c m t x y) : Balance c i m y ↔ Balance c i t x := by
  have e (j : Node c) :
      (∑ a, A c t j a) = (∑ a, A c m j a) + (if j=x then 1 else 0) ∧
      (∑ a, A c t a j) = (∑ a, A c m a j) + (if j=y then 1 else 0) := by
    unfold Inc at inc
    simp only [inc,Finset.sum_add_distrib]
    constructor
    · by_cases h : j=x <;> simp [h]
    by_cases h : j=y <;> simp [h]
  unfold Balance;apply forall_congr'
  intro j;rw [(e j).1,(e j).2];omega

def addArc := guard (cap (r 8) (r 7)) (store 7 (arc (r 8) (r 7)) (amt (r 8) (r 7)+1))
def subArc := guard (cap (r 7) (r 8)) (store 7 (arc (r 7) (r 8)) (amt (r 7) (r 8)-1))
def edits := addArc >>ₛ subArc
def retreat := guard (r 7) (put 8 (atWord 9 (r 7)) >>ₛ edits >>ₛ put 7 (r 8))
def rewind := put 7 1 >>ₛ doFor 4 4 nodes (fun _ => retreat)

theorem store_amount (hn : 8 ≤ c.n) {v : E} {n : ℕ} (hv : v.eval c m = n)
    (fit : n ≤ c.n) {a b : E} (ea : a.eval c m = loc x) (eb : b.eval c m = loc y)
    (j l : Node c) :
    A c (act c (store 7 (arc a b) v) m) j l =
      if j=x ∧ l=y then n else A c m j l := by
  rw [A,store_act,arc_eval (x:=x) (y:=y) hn ea eb,hv,read_write,address_ok c hn,
    (space c).fits (x:=n) (by omega)]
  simp [addr_inj,eq_comm (a:=x),eq_comm (a:=y),A]

theorem edits_exact (hn : 8 ≤ c.n) (hk : k ≤ c.n) (ac : Acyclic (graph c))
    (ex : register m 8 = loc x) (ey : register m 7 = loc y)
    (cap5 : ∀ j l, rd m 5 (addr c j l) = capacity (graph c) k j l)
    (rxy : f.residual x y) (xy : A c m x y = f.amount x y) (yx : A c m y x = f.amount y x) :
    (Inc c m (act c edits m) x y ∧ f.amount x y < capacity (graph c) k x y) ∨
    (Inc c (act c edits m) m y x ∧ 0 < f.amount y x) := by
  have h := space c
  have ax := reg_of h (by decide) ex (h.fits (loc_fits c x))
  have ay := reg_of h (by decide) ey (h.fits (loc_fits c y))
  have readCap {a b : E} {j l : Node c} (ea : a.eval c m = loc j) (eb : b.eval c m = loc l) :
      (cap a b).eval c m = capacity (graph c) k j l := by
    have := cap_small hn hk j l
    rw [cap,E.eval,arc_eval (x:=j) (y:=l) hn ea eb,cap5,h.fits (x:=capacity (graph c) k j l) (by omega)]
  have opposite {j l : Node c} (e : ChainCoverFlow.edge (graph c) j l) :
      capacity (graph c) k l j = 0 := by
    have ne : ¬ ChainCoverFlow.edge (graph c) l j :=
      fun r => (rank_lt_of_edge ac e).asymm (rank_lt_of_edge ac r)
    simp [capacity,ne]
  have one : (1:E).eval c m = 1 := rfl
  rw [edits,seq_act]
  rcases rxy with e|e
  · have small := cap_small hn hk x y
    let z := act c addArc m
    have skip : act c subArc z = z := by
      have ax' := reg_of h (by decide) ((reg_fixed h addArc m (by decide)).trans ex) (h.fits (loc_fits c x))
      have ay' := reg_of h (by decide) ((reg_fixed h addArc m (by decide)).trans ey) (h.fits (loc_fits c y))
      rw [subArc,guard_act,cap,E.eval,arc_eval (x:=y) (y:=x) hn ay' ax',
        frame c addArc m (by decide),cap5,opposite (of_room f e),ite_eq_left (show word c 0 = 0 from rfl)]
    rw [skip]
    refine .inl ⟨?_,e⟩
    have val : (amt (r 8) (r 7)+1).eval c m = f.amount x y+1 := by
      rw [evaladd,amt,E.eval,arc_eval (x:=x) (y:=y) hn ax ay,one,show rd m 7 _ = _ from xy,
        h.fits (x:=f.amount x y) (by omega),h.fits (x:=f.amount x y+1) (by omega)]
    intro j l
    unfold z addArc
    rw [guard_act,readCap (j:=x) (l:=y) ax ay,ite_eq_right (by omega),
      store_amount (x:=x) (y:=y) hn val (by omega) ax ay]
    split
    · rename_i he;obtain ⟨rfl,rfl⟩ := he;rw [xy]
    omega
  change 0 < f.amount y x at e
  rw [addArc,guard_act,readCap (j:=x) (l:=y) ax ay,opposite (f.edge_of_positive e),ite_eq_left rfl,
    subArc,guard_act,readCap (j:=y) (l:=x) ay ax,ite_eq_right (ne_of_gt (e.trans_le (f.bounded _ _)))]
  have small := (f.bounded y x).trans (cap_small hn hk y x)
  have val : (amt (r 7) (r 8)-1).eval c m = f.amount y x-1 := by
    rw [evalsub,amt,E.eval,arc_eval (x:=y) (y:=x) hn ay ax,one,show rd m 7 _ = _ from yx,
      h.fits (x:=f.amount y x) (by omega),h.fits (x:=f.amount y x-1) (by omega)]
  refine .inr ⟨fun j l => ?_,e⟩
  rw [store_amount (x:=y) (y:=x) hn val (by omega) ay ax]
  split
  · rename_i he;obtain ⟨rfl,rfl⟩ := he;omega
  omega
end ShortcutRAM.Dense
