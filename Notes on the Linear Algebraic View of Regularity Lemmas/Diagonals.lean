import Averages
import Operator
import Rectangles

noncomputable section
namespace CutReview
open Notes Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem diagonal (w : V → ℝ) (k : ℕ) :
    Cut k (Matrix.diagonal w) ↔ Fintype.card {i // w i ≠ 0} ≤ k := by
  constructor
  · intro h
    rw [← Matrix.rank_diagonal]
    exact rank_bound h
  intro h
  let s := univ.filter (fun i => w i ≠ 0)
  have hc : s.card ≤ k := by simpa only [Fintype.card_subtype] using h
  have hm : Matrix.diagonal w = ∑ i ∈ s, w i • box {i} {i} := by
    ext i j
    rw [Matrix.sum_apply,sum_eq_single i]
    · by_cases hij : i = j
      · subst j; simp [box]
      simp [box,hij,Ne.symm hij]
    · intro b _ hbi
      simp [box,Ne.symm hbi]
    intro hi
    simp [s] at hi
    simp [hi]
  rw [hm]
  exact .mono hc (cost_sum _ _ _ fun i _ => cut_one _ _ _)
end CutReview
