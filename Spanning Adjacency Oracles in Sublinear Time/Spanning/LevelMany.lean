import Spanning.LevelPrefix
import Spanning.LevelLast

namespace Spanning.Levels
open Finset
variable {n k A B d j : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem impossible {U : Type} [Fintype U] (μ : Law K U) {P : U → Prop}
    (h : ∀ x, ¬P x) : μ.prob P = 0 := by
  classical
  simp only [Law.prob,h,ite_false,Law.const_mean]

def scarce (I : Input n) (A B : ℕ) (t : Fin k) (v : Vertex n) (a : Tape n k) :=
  A < (near (plan I a) t.val v).card ∧ (marked (plan I a) t.val v).card < B

theorem scarcity (b : Bias K) (I : Input n) (t : Fin k) (v : Vertex n)
    (enough : 2 ≤ d*b.p) (large : d*(B+j) ≤ A) :
    (random b I k B j).prob (scarce I A B t v) ≤ 1/(2:K)^j := by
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

theorem all_marks (b : Bias K) (I : Input n)
    (enough : 2 ≤ d*b.p) (large : d*(B+j) ≤ A) :
    (random b I k B j).prob (fun a => ∃ t v, scarce I A B t v a) ≤
      k*(n*(1/(2:K)^j)) := by
  apply le_trans (Law.union_cost _ (P := fun t a => ∃ v, scarce I A B t v a)
    (q := n*(1/(2:K)^j)) ?_) (by simp)
  intro t
  simpa only [Fintype.card_fin] using Law.union_cost (random b I k B j)
    (P := fun v => scarce I A B t v) (fun v => scarcity b I t v enough large)

end Spanning.Levels
