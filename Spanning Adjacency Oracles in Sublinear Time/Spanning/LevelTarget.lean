import Spanning.LevelMany
import Spanning.LevelRow

namespace Spanning.Levels
open Finset
variable {n k B : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (b : Bias K) (I : Input n)

def miss (B : ℕ) (t : Fin (k+1)) (v : Vertex n)
    (S : Schedule I → Finset (Vertex n)) (a : Tape n k) :=
  B ≤ (S (plan I a)).card ∧ ¬∃ w ∈ (plan I a).sample t.val v, w ∈ S (plan I a)

theorem miss_bound (bp : 0 < B) (j : ℕ) (t : Fin (k+1)) (v : Vertex n)
    (S : Schedule I → Finset (Vertex n))
    (sub : ∀ p, S p ⊆ degreeRow I v)
    (stable : ∀ (x : Marks n k) (y : Rows n k) z,
      S (plan I (x,Function.update y t z)) = S (plan I (x,y))) :
    (random b I k B j).prob (miss I B t v S) ≤ 1/(2:K)^j := by
  apply Law.right_bound
  intro x
  apply Law.conditional (fun _ : Fin (k+1) => sampleLaw K I B j) t
  intro y
  apply Law.conditional (fun w => Law.uniform K (family I B j w) (draw_live ..)) v
  intro z
  by_cases q : B ≤ (S (plan I (x,y))).card
  · apply le_trans _ (row_miss I v j bp (sub _) q)
    apply Law.prob_mono
    intro r e
    apply disjoint_left.mpr
    intro w hr hs
    apply e.2
    refine ⟨w,?_,?_⟩
    · rw [sample_at]
      exact ⟨List.mem_toFinset.mp (sub _ hs),by simpa only [Function.update_self] using hr⟩
    · rwa [stable x y]
  · rw [impossible]
    · exact div_nonneg zero_le_one (by positivity)
    intro r e
    exact q (by simpa only [stable x y] using e.1)

theorem pool_tail (bp : 0 < B) (j : ℕ) (t : Fin (k+1)) (v : Vertex n) :
    (random b I k B j).prob (miss I B t v (fun p => pool p t.val v)) ≤ 1/(2:K)^j :=
  miss_bound b I bp j t v _ (fun _ => pool_sub ..) (fun x y z => new_pool I x y t z v)

theorem group_tail (bp : 0 < B) (j : ℕ) (t : Fin (k+1)) (v c : Vertex n) :
    (random b I k B j).prob (miss I B t v (fun p => adjacent p t.val v c)) ≤ 1/(2:K)^j :=
  miss_bound b I bp j t v _ (fun _ => row_sub ..) (fun x y z => new_adjacent I x y t z v c)

end Spanning.Levels
