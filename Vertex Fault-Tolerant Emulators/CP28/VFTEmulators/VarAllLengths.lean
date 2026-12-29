import VFTEmulators.VarLocalTail
namespace VFTEmulators.Length
open Live Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] [protocol : PathRule V] {d k : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d)

def var_state (t : Tape V d k) (l : List (Sym2 V)) := l.foldl
  (step X.G (undirected X.W) f (2*k-1) (selectedPaths b k d (full hd t))) ([],∅)

def var_span (t : Tape V d k) := (var_state X f b hd t X.order).1.toFinset

def var_successes (t : Tape V d k) (i : Fin k) :=
  Bet.hits (var_trials X f k b (full hd t)) (t i)

def var_tooMany (i : Fin k) (B r : ℕ) :=
  univ.filter fun t : Tape V d k =>
    2*(2*(var_span X f b hd t).card*B^i.val+r) < (var_successes X f b hd t i).card

theorem var_excess (i : Fin k) {B : ℕ} (pos : 0 < b) (size : b ≤ B*d) (r : ℕ) :
    2^r*(var_tooMany X f b hd i B r).card ≤ Fintype.card (Tape V d k) := by
  refine (integrateSlice hd i _ (y := 1) ?_).trans (one_mul _).le
  intro t
  obtain ⟨E,sm,ok⟩ := var_shortcutTail (j := i.val) X f k b (full hd t) hd pos size r
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (sm.trans (one_mul _).ge)
  intro a ha
  have large := (mem_filter.mp (mem_filter.mp ha).2).2
  by_contra no
  apply large.not_ge
  have h := ok a no
  unfold var_successes var_span var_state Bet.hits var_trials var_offer var_demand var_before var_move
  rw [restore hd,Function.update_self,replace hd]
  exact h

def var_overflow (i : Fin k) (codes : Finset (Code V)) (r : ℕ) :=
  univ.filter fun t : Tape V d k => t i ∈ var_exposed X f k b (full hd t) codes r

theorem var_uniform (i : Fin k) (codes : Finset (Code V)) (r : ℕ) :
    2^r*(var_overflow X f b hd i codes r).card ≤ codes.card*Fintype.card (Tape V d k) := by
  apply integrateSlice hd i
  intro t
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans
    (var_recordTail (j := i.val) X f k b (full hd t) hd codes r)
  intro a ha
  have h := (mem_filter.mp (mem_filter.mp ha).2).2
  simp only [Function.update_self] at h
  have e : plug (full hd (Function.update t i a)) a = plug (full hd t) a := by
    rw [← replace hd _ i,Function.update_idem,replace hd]
  have g := (mem_filter.mp h).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold var_accurate var_offer var_demand var_before var_move at g ⊢
  rw [e] at g
  exact g
end
end VFTEmulators.Length
