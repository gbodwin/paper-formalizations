import Spanning.LevelSurvival
import Spanning.LevelPlan
import Spanning.LevelTails

namespace Spanning.Levels
open Finset
variable {n k j B Z : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (b : Bias K) (I : Input n)

theorem last_labels (x : Marks n k) (y : Rows n k) :
    survivors (plan I (x,y)) k =
      univ.filter fun c => ∀ i : Fin k, x i c = true := by
  ext c
  rw [survivors,mem_filter,mem_filter]
  simp only [mem_univ,true_and,plan,readMarks]
  exact ⟨fun h i => by simpa [i.isLt] using h i i.isLt,
    fun h i q => by simpa [q] using h ⟨i,q⟩⟩

theorem last_moment (y : Rows n k) :
    (markLaw b n k).mean (fun x => (2:K)^(survivors (plan I (x,y)) k).card) =
      (1+b.p^k)^n := by
  let f := fun (_ : Vertex n) (a : Fin k → Bool) =>
    if ∀ j, a j = true then (2:K) else 1
  have h : (fun x : Marks n k => (2:K)^(survivors (plan I (x,y)) k).card) =
      fun x => ∏ c, f c (fun j => x j c) := by
    funext x
    dsimp only [f]
    rw [← prod_filter,prod_const,last_labels]
  rw [h]
  change ((b.flip.iid (Vertex n)).iid (Fin k)).mean (fun x => ∏ c, f c (fun j => x j c)) = _
  rw [Law.swap_mean b.flip]
  change (Law.independent (fun _ : Vertex n => b.coins (Fin k))).mean
    (fun x => ∏ c, f c (x c)) = _
  rw [Law.factor _ f]
  have u (c : Vertex n) : (b.coins (Fin k)).mean (f c) = 1+b.p^k := by
    have e := b.survive_two (J := Fin k)
    rw [Fintype.card_fin] at e
    refine Eq.trans (congrArg (b.coins (Fin k)).mean ?_) e
    funext x
    by_cases yes : ∀ j, x j = true <;> simp [f,yes]
  simp only [u,prod_const,card_univ,Fintype.card_fin]

theorem last_tail (rate : n*b.p^k ≤ Z) (B j : ℕ) :
    (random b I k B j).prob (fun a => 4*Z+j < (survivors (plan I a) k).card) ≤
      1/(2:K)^j := by
  apply Law.left_bound
  intro y
  exact high_count _ _ (pow_pos b.pos _) (pow_le_one₀ b.pos.le b.small)
    (last_moment b I y) rate j

end Spanning.Levels
