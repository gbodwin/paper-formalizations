import Spanning.LevelPaper

namespace Spanning.Levels
open Finset
variable {n k B A d j : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] (ρ : K)

theorem paper_scarcity (b : Bias K) (I : Input n) (t : Fin k) (v : Vertex n)
    (enough : 2 ≤ d*b.p) (large : d*(B+j) ≤ A) :
    (paper b I k ρ j).prob (scarce I A B t v) ≤ 1/(2:K)^j := by
  apply Law.left_bound
  intro y
  apply Law.conditional (fun _ : Fin k => b.coins (Vertex n)) t
  intro x
  by_cases h : A < (near (plan I (x,y)) t.val v).card
  · apply le_trans _ (selected_tail b (near (plan I (x,y)) t.val v) enough
      (large.trans h.le))
    apply Law.prob_mono
    intro z q
    simpa only [marked,new_near I x y t z,new_chosen I x y t z] using q.2
  · rw [impossible]
    · exact div_nonneg zero_le_one (by positivity)
    intro z q
    exact h (by simpa only [new_near I x y t z] using q.1)

theorem paper_marks (b : Bias K) (I : Input n)
    (enough : 2 ≤ d*b.p) (large : d*(B+j) ≤ A) :
    (paper b I k ρ j).prob (fun a => ∃ t v, scarce I A B t v a) ≤
      k*(n*(1/(2:K)^j)) := by
  apply le_trans (Law.union_cost _ (P := fun t a => ∃ v, scarce I A B t v a)
    (q := n*(1/(2:K)^j)) ?_) (by simp)
  intro t
  simpa only [Fintype.card_fin] using Law.union_cost (paper b I k ρ j)
    (P := fun v => scarce I A B t v) (fun v => paper_scarcity ρ b I t v enough large)


variable {ρ} (b : Bias K) (I : Input n)

theorem paper_pools (hp : 1 ≤ ρ) :
    (paper b I k ρ j).prob (pools I ⌈ρ⌉₊) ≤ ((k:K)+1)*(n*(1/(2:K)^j)) := by
  apply le_trans (Law.union_cost _ (P := fun (t : Fin (k+1)) a =>
    ∃ v, miss I ⌈ρ⌉₊ t v (fun p => pool p t.val v) a) (q := n*(1/(2:K)^j)) ?_) (by simp)
  intro t
  simpa only [Fintype.card_fin] using Law.union_cost (paper b I k ρ j)
    (P := fun v => miss I ⌈ρ⌉₊ t v (fun p => pool p t.val v)) (fun v => paper_miss b I hp j t v _ (fun _ => pool_sub ..)
      (fun x y z => new_pool I x y t z v))

theorem paper_groups (hp : 1 ≤ ρ) :
    (paper b I k ρ j).prob (groups I ⌈ρ⌉₊) ≤ ((k:K)+1)*(n*(n*(1/(2:K)^j))) := by
  apply le_trans (Law.union_cost _ (P := fun (t : Fin (k+1)) a =>
    ∃ v c, miss I ⌈ρ⌉₊ t v (fun p => adjacent p t.val v c) a)
    (q := n*(n*(1/(2:K)^j))) ?_) (by simp)
  intro t
  apply le_trans (Law.union_cost _ (P := fun v a =>
    ∃ c, miss I ⌈ρ⌉₊ t v (fun p => adjacent p t.val v c) a) (q := n*(1/(2:K)^j)) ?_) (by simp)
  intro v
  simpa only [Fintype.card_fin] using Law.union_cost (paper b I k ρ j)
    (P := fun c => miss I ⌈ρ⌉₊ t v (fun p => adjacent p t.val v c))
    (fun c => paper_miss b I hp j t v _ (fun _ => row_sub ..)
      (fun x y z => new_adjacent I x y t z v c))


end Spanning.Levels
