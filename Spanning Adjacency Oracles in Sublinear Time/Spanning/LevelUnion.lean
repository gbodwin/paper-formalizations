import Spanning.LevelLaw

namespace Spanning.Levels.Law
open Finset
variable {K A J : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype A] [Fintype J] (μ : Law K A)

theorem union_bound (P : J → A → Prop) :
    μ.prob (fun a => ∃ j, P j a) ≤ ∑ j, μ.prob (P j) := by
  classical
  unfold prob mean
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun a _ => ?_
  dsimp only
  split
  next h =>
    obtain ⟨j,z⟩ := h
    apply le_trans _ (single_le_sum (f := fun i => μ.mass a * (if P i a then 1 else 0))
      (fun i _ => mul_nonneg (μ.positive a) (by split <;> simp)) (mem_univ j))
    simp [z]
  next =>
    rw [mul_zero]
    exact sum_nonneg fun _ _ => mul_nonneg (μ.positive a) (by split <;> simp)

theorem union_cost {P : J → A → Prop} {q : K} (h : ∀ j, μ.prob (P j) ≤ q) :
    μ.prob (fun a => ∃ j, P j a) ≤ Fintype.card J * q := by
  apply (μ.union_bound P).trans
  simpa using (sum_le_sum (s := univ) fun j _ => h j)

theorem either (P Q : A → Prop) :
    μ.prob (fun a => P a ∨ Q a) ≤ μ.prob P + μ.prob Q := by
  classical
  unfold prob mean
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (μ.positive a)
  by_cases p : P a <;> by_cases q : Q a <;> simp [p,q]

end Spanning.Levels.Law
