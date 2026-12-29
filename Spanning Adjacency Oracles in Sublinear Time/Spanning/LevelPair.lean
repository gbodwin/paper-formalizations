import Spanning.LevelPivot
import Spanning.LevelUnion

namespace Spanning.Levels.Law
open Finset
variable {K A B : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype A] [Fintype B]

def pair (μ : Law K A) (ν : Law K B) : Law K (A × B) where
  mass x := μ.mass x.1 * ν.mass x.2
  positive x := mul_nonneg (μ.positive _) (ν.positive _)
  total := by simp [Fintype.sum_prod_type,← mul_sum,ν.total,μ.total]

theorem left_bound (μ : Law K A) (ν : Law K B) (P : A × B → Prop) (r : K)
    (h : ∀ b, μ.prob (fun a => P (a,b)) ≤ r) :
    (pair μ ν).prob P ≤ r := by
  classical
  apply le_trans _ (ν.const_mean r).le
  apply le_trans _ (ν.compare h)
  apply le_of_eq
  unfold prob mean
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [pair]
  ring

theorem right_bound (μ : Law K A) (ν : Law K B) (P : A × B → Prop) (r : K)
    (h : ∀ a, ν.prob (fun b => P (a,b)) ≤ r) :
    (pair μ ν).prob P ≤ r := by
  classical
  apply le_trans _ (μ.const_mean r).le
  apply le_trans _ (μ.compare h)
  apply le_of_eq
  unfold prob mean
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [pair,mul_assoc]

variable [DecidableEq A]

def uniform (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (S : Finset A) (h : S.Nonempty) : Law K A where
  mass a := if a ∈ S then (S.card : K)⁻¹ else 0
  positive a := by split; exact inv_nonneg.mpr (Nat.cast_nonneg _); exact le_rfl
  total := by
    have c : (0:K) < S.card := by exact_mod_cast card_pos.mpr h
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_inv_cancel₀ c.ne']

theorem uniform_prob (S : Finset A) (h : S.Nonempty) (P : A → Prop) [DecidablePred P] :
    (uniform K S h).prob P = ((S.filter P).card : K) / S.card := by
  classical
  unfold prob mean
  calc
    _ = ∑ a, if a ∈ S.filter P then (S.card : K)⁻¹ else 0 := by
      refine sum_congr rfl fun a _ => ?_
      by_cases u : a ∈ S <;> by_cases q : P a <;> simp [uniform,u,q]
    _ = _ := by rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,div_eq_mul_inv]

end Spanning.Levels.Law
