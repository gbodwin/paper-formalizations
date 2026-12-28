import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BH
open Finset

/-- Proposition 3, including the equality case. -/
theorem centered {ι : Type*} (I : Finset ι) (b : ℝ) (x y : ι → ℝ)
    (h : ∀ i ∈ I, |y i - b| ≤ |x i - b|)
    (hs : ∑ i ∈ I, x i = ∑ i ∈ I, y i) :
    (∑ i ∈ I, y i ^ 2) ≤ ∑ i ∈ I, x i ^ 2 ∧
    ((∑ i ∈ I, y i ^ 2) = ∑ i ∈ I, x i ^ 2 ↔
      ∀ i ∈ I, |y i - b| = |x i - b|) := by
  have center (z : ι → ℝ) :
      (∑ i ∈ I, |z i - b| ^ 2) =
       (∑ i ∈ I, z i ^ 2) - 2*b * (∑ i ∈ I, z i) + ∑ _i ∈ I, b^2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [sq_abs]
    ring
  have le (i) (hi : i ∈ I) := pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2
  have hy := center y
  have hx := center x
  rw [hs] at hx
  constructor
  · linarith [sum_le_sum le]
  constructor
  · intro eq i hi
    by_contra! hn
    have lt := lt_of_le_of_ne (h i hi) hn
    have hslt := sum_lt_sum le ⟨i, hi, pow_lt_pow_left₀ lt (abs_nonneg _) (by decide : 2 ≠ 0)⟩
    linarith
  · intro he
    have eq : (∑ i ∈ I, |y i - b| ^ 2) = ∑ i ∈ I, |x i - b| ^ 2 :=
      sum_congr rfl fun i hi => congrArg (· ^ 2) (he i hi)
    linarith

/-- Proposition 5. A positive vector in the open angular interval is in
the interior of the cone. The dot-product ordering follows by linearity. -/
theorem angle_order (a b c d e f : ℝ) (hac : 0 < a) (hcc : 0 < c) (hec : 0 < e)
    (ij : b*c < a*d) (jk : d*e < c*f)
    (ji : a*c+b*d < c*c+d*d) (jK : e*c+f*d < c*c+d*d)
    (ki : c*e+d*f < e*e+f*f) (ik : c*a+d*b < a*a+b*b)
    (hb : 0 < b) (hd : 0 < d) (_hf : 0 < f) :
    (a*e+b*f < c*e+d*f ∧ c*e+d*f < e*e+f*f) ∧
    (a*e+b*f < a*c+b*d ∧ a*c+b*d < a*a+b*b) := by
  have bd : b < d := by
    by_contra! h
    have ac : c < a := by nlinarith
    nlinarith
  have ce : e < c := by
    by_contra! h
    have df : d < f := by nlinarith
    nlinarith
  refine ⟨⟨?_, ki⟩, ?_, by linarith⟩
  · apply lt_of_mul_lt_mul_left _ hcc.le
    nlinarith only [mul_lt_mul_of_pos_right ji hec, mul_lt_mul_of_pos_left jk (sub_pos.mpr bd)]
  · apply lt_of_mul_lt_mul_left _ hd.le
    nlinarith only [mul_lt_mul_of_pos_right jK hb, mul_lt_mul_of_pos_right ij (sub_pos.mpr ce)]

end BH
#print axioms BH.centered
#print axioms BH.angle_order
