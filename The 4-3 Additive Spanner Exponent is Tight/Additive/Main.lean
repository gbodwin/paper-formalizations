import Additive.Scale
namespace AdditiveLB
open Box

private theorem large (ε : ℝ) (hε : 0 < ε) : ∃ d : ℕ, 1 ≤ d ∧ 4 < (d : ℝ)*ε := by
  obtain ⟨d,h⟩ := exists_nat_gt (4/ε)
  have t := (div_lt_iff₀ hε).mp h
  refine ⟨d,?_,t⟩
  by_contra! hh
  have e : d = 0 := by omega
  simp [e] at t
  linarith

/-- Theorems 1/4 and 2/5 together. Both budgets allow arbitrary fixed
multipliers. The same family works for all of them. -/
theorem four_thirds (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Family (4/3-ε) δ := by
  obtain ⟨d,hd,h⟩ := large ε hε
  have card : (total d 1 d : ℝ) = 3*(d : ℝ)^2+6*d+4 := by
    unfold total pn vn
    push_cast
    ring
  have p : (power d 1 d : ℝ) = 4*(d : ℝ)^2+6*d := by
    unfold power pn
    push_cast
    ring
  have ht : (0 : ℝ) < total d 1 d := by rw [card]; positivity
  refine ⟨1 / (2 * (total d 1 d : ℝ)),by positivity,
    scales d 1 d (by decide) (by unfold power pn; positivity) _ _ ?_ ?_⟩
  · rw [card,p]
    have hr : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [mul_lt_mul_of_pos_left h (show (0 : ℝ) < d by linarith)]
  · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    push_cast
    linarith

/-- Theorems 3/6. With two horizontal coordinates, k=t^(2j), m=t^(3j+1)
the vertex exponent is bounded by 44j+11 and the bit exponent is 44j+12. -/
theorem one_twenty_second (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Family (1+δ) (1/22-ε) := by
  obtain ⟨j,hj,h⟩ := large ε hε
  let a := 2*j
  let b := 3*j+1
  have card : (total 2 a b : ℝ) = 44*(j : ℝ)+11 := by
    unfold total pn vn a b
    push_cast
    ring
  have p : (power 2 a b : ℝ) = 44*(j : ℝ)+12 := by
    unfold power pn a b
    push_cast
    ring
  have ht : (0 : ℝ) < total 2 a b := by rw [card]; positivity
  refine ⟨1 / (2 * (total 2 a b : ℝ)),by positivity,
    scales 2 a b (by unfold a; omega) (by unfold power pn a b; positivity) _ _ ?_ ?_⟩
  · rw [mul_add,mul_one,← mul_div_assoc,← lt_sub_iff_add_lt',
      div_lt_iff₀ (by positivity),p,card]
    linarith
  · rw [card]
    unfold a
    push_cast
    nlinarith
end AdditiveLB
