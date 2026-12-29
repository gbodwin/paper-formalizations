import GreedyShortcuts.GraphGreedy
set_option synthInstance.maxSize 512
namespace GreedyShortcuts.Batch
open Finset DirectedPaths GraphGreedy
open LinearDistancePreservers.ConsistentTiebreaking
abbrev Src (k : ℕ) := Fin (2^k-1)
def arm (k : ℕ) := 2^k + 3*k
abbrev Node (k : ℕ) := Src k ⊕ ((Fin k × Fin 3) ⊕ (Bool × Fin (arm k+1)))
def endRank (k : ℕ) := arm k + 4
def beta (k : ℕ) := arm k + 3
variable {k : ℕ}
def group (s : Src k) := (s.val+1).log2
def src (s : Src k) : Node k := .inl s
def mid (i : Fin k) (j : Fin 3) : Node k := .inr (.inl (i,j))
def col (b : Bool) (j : Fin (arm k+1)) : Node k := .inr (.inr (b,j))
def dst (k : ℕ) (b : Bool) : Node k := col b (Fin.last _)
def rank : Node k → ℕ
  | .inl _ => 0
  | .inr (.inl (_,j)) => 1+j.val
  | .inr (.inr (_,j)) => 4+j.val
def tag : Node k → ℕ ⊕ Bool
  | .inl s => .inl (group s)
  | .inr (.inl (i,_)) => .inl i.val
  | .inr (.inr (b,_)) => .inr b
def ok : ℕ ⊕ Bool → ℕ ⊕ Bool → Prop
  | .inl i,.inl j => i=j
  | .inl _,.inr _ => True
  | .inr _,.inl _ => False
  | .inr b,.inr c => b=c
def graph (k : ℕ) (x y : Node k) := rank x+1 = rank y ∧ ok (tag x) (tag y)
def jump (i : Fin k) := (mid i 0,mid i 2)

theorem near (s : Src k) (m : ℕ) : group s < m ↔ s.val < 2^m-1 := by
  have := Nat.le_log2 (n:=s.val+1) (k:=m) (by omega)
  unfold group
  omega

theorem graph_walk {x y : Node k} (p : DWalk x y) (h : Allowed (graph k) p) :
    rank x + p.length = rank y ∧ ok (tag x) (tag y) := by
  induction p with
  | nil => simp; cases tag _ <;> simp [ok]
  | @cons x z y a p ih =>
    obtain ⟨⟨h1,h2⟩,hh⟩ := (allowed_cons _ a p).mp h
    obtain ⟨h3,h4⟩ := ih hh
    refine ⟨by simp only [SimpleGraph.Walk.length_cons]; omega,?_⟩
    revert h2 h4
    cases tag x <;> cases tag z <;> cases tag y <;> simp [ok] <;> grind

theorem rank_dist {x y : Node k} (h : Reachable (graph k) x y) :
    rank x + hopDist (graph k) x y = rank y := by
  rw [hopDist_eq _ h]
  exact (graph_walk _ (canonical_optimal _ _ _ h).1).1

theorem exact_pair {x y : Node k} (h : Reachable (graph k) x y)
    (hl : beta k < hopDist (graph k) x y) :
    ∃ s b, x = src s ∧ y = dst k b := by
  have hd := rank_dist h
  unfold beta at hl
  rcases x with s|⟨⟨i,j⟩|⟨b,j⟩⟩ <;> rcases y with t|⟨⟨l,u⟩|⟨d,u⟩⟩ <;>
    simp only [rank] at hd <;> try omega
  exact ⟨s,d,rfl,by simp [dst,col,Fin.ext_iff]; omega⟩

theorem tail_path (k : ℕ) (b : Bool) (j : Fin (arm k+1)) :
    Reachable (graph k) (col b 0) (col b j) := by
  induction j using Fin.induction with
  | zero => exact reachable_refl _ _
  | succ j ih =>
    apply reachable_trans ih
    apply reachable_edge
    simp [graph,tag,rank,col,ok,Nat.add_assoc]

theorem jump_mem (i : Fin k) : jump i ∈ candidates (graph k) := by
  refine (mem_candidates _ _).mpr ⟨by simp [jump,mid],?_⟩
  exact reachable_trans (reachable_edge (show graph k (mid i 0) (mid i 1) from ⟨rfl,rfl⟩))
    (reachable_edge (show graph k (mid i 1) (mid i 2) from ⟨rfl,rfl⟩))

theorem pair_mem (s : Src k) (b : Bool) : (src s,dst k b) ∈ candidates (graph k) := by
  let i : Fin k := ⟨group s,(near s k).mpr s.isLt⟩
  refine (mem_candidates _ _).mpr ⟨by simp [src,dst,col],?_⟩
  exact reachable_trans (reachable_edge (show graph k (src s) (mid i 0) from ⟨rfl,rfl⟩))
    (reachable_trans ((mem_candidates _ _).mp (jump_mem i)).2
      (reachable_trans (reachable_edge (show graph k (mid i 2) (col b 0) from ⟨rfl,trivial⟩))
        (tail_path k b (Fin.last _))))

theorem join_edge {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop} {a b c : V}
    (h : G a b) (hr : Reachable G b c) : hopDist G a c ≤ 1+hopDist G b c := by
  by_cases he : a = b
  · subst b; omega
  rw [hopDist_eq G hr]
  have hadj : (⊤ : SimpleGraph V).Adj a b := by simpa using he
  exact (hopDist_le_walk G (.cons hadj (canonical G b c hr))
    ((allowed_cons _ _ _).mpr ⟨h,(canonical_optimal _ _ _ hr).1⟩)).trans_eq
    (by simp [Nat.add_comm])

theorem repaired (s : Src k) (b : Bool) (i : Fin k) (hg : group s = i.val)
    (H : Finset (Node k × Node k)) :
    hopDist (augment (graph k) (Insert.insert (jump i) H)) (src s) (dst k b) ≤ beta k := by
  let A := augment (graph k) (Insert.insert (jump i) H)
  have h0 : A (src s) (mid i 0) := Or.inl ⟨rfl,hg⟩
  have h1 : A (mid i 0) (mid i 2) := Or.inr (mem_insert_self _ _)
  have h2 : A (mid i 2) (col b 0) := Or.inl ⟨rfl,trivial⟩
  have h3 : Reachable (graph k) (col b 0) (dst k b) := tail_path k b _
  have h4 : Reachable A (col b 0) (dst k b) := reachable_augment _ _ h3
  have h5 := reachable_trans (reachable_edge h2) h4
  have h6 := reachable_trans (reachable_edge h1) h5
  have hh : hopDist A (col b 0) (dst k b) ≤ hopDist (graph k) (col b 0) (dst k b) :=
    hopDist_mono (fun _ _ he => Or.inl he) h3
  have he := rank_dist h3
  change 4 + hopDist (graph k) (col b 0) (dst k b) = 4 + arm k at he
  have := join_edge h0 h6
  have := join_edge h1 h5
  have := join_edge h2 h4
  change hopDist A _ _ ≤ arm k+3
  omega

end GreedyShortcuts.Batch
