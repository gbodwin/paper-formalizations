import Spanning.LevelTarget

namespace Spanning.Levels
open Finset
variable {n k B A d j Z : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (b : Bias K) (I : Input n)

def pools (B : ℕ) (a : Tape n k) :=
  ∃ t : Fin (k+1), ∃ v, miss I B t v (fun p => pool p t.val v) a

def groups (B : ℕ) (a : Tape n k) :=
  ∃ t : Fin (k+1), ∃ v c, miss I B t v (fun p => adjacent p t.val v c) a

def failures (A B : ℕ) (a : Tape n k) :=
  A < (survivors (plan I a) k).card ∨
  (∃ t v, scarce I A B t v a) ∨ pools I B a ∨ groups I B a

theorem regular_of_clean (a : Tape n k) (h : ¬failures I A B a) :
    Regular (plan I a) A B := by
  obtain ⟨last,h⟩ := not_or.mp h
  obtain ⟨many,h⟩ := not_or.mp h
  obtain ⟨small,big⟩ := not_or.mp h
  refine ⟨le_of_not_gt last,?_,?_,?_⟩
  · intro t ht v e
    by_contra! q
    exact many ⟨⟨t,Nat.lt_of_succ_lt_succ ht⟩,v,e,q⟩
  · intro t ht v e
    by_contra q
    exact small ⟨⟨t,Nat.lt_of_succ_lt ht⟩,v,e,q⟩
  · intro t ht v c e
    by_contra q
    exact big ⟨⟨t,ht⟩,v,c,e,q⟩

theorem all_pools (bp : 0 < B) :
    (random b I k B j).prob (pools I B) ≤ ((k:K)+1)*(n*(1/(2:K)^j)) := by
  apply le_trans (Law.union_cost _ (P := fun (t : Fin (k+1)) a =>
    ∃ v, miss I B t v (fun p => pool p t.val v) a) (q := n*(1/(2:K)^j)) ?_) (by simp)
  intro t
  simpa only [Fintype.card_fin] using Law.union_cost (random b I k B j)
    (P := fun v => miss I B t v (fun p => pool p t.val v)) (fun v => pool_tail b I bp j t v)

theorem all_groups (bp : 0 < B) :
    (random b I k B j).prob (groups I B) ≤ ((k:K)+1)*(n*(n*(1/(2:K)^j))) := by
  apply le_trans (Law.union_cost _ (P := fun (t : Fin (k+1)) a =>
    ∃ v c, miss I B t v (fun p => adjacent p t.val v c) a)
    (q := n*(n*(1/(2:K)^j))) ?_) (by simp)
  intro t
  apply le_trans (Law.union_cost _ (P := fun v a =>
    ∃ c, miss I B t v (fun p => adjacent p t.val v c) a) (q := n*(1/(2:K)^j)) ?_) (by simp)
  intro v
  simpa only [Fintype.card_fin] using Law.union_cost (random b I k B j)
    (P := fun c => miss I B t v (fun p => adjacent p t.val v c))
    (fun c => group_tail b I bp j t v c)

end Spanning.Levels
