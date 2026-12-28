import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace BH.Source
open Finset

noncomputable def chord (x y : ℕ → ℝ) (i : ℕ) :=
  Real.sqrt ((x (i+1)-x i)^2 + (y (i+1)-y i)^2)

theorem order_pair (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ang : b*c < a*d) (p : a*c+b*d < a*a+b*b) (q : a*c+b*d < c*c+d*d) :
    c < a ∧ b < d := by
  constructor
  · by_contra! h
    have : b < d := by nlinarith
    nlinarith
  · by_contra! h
    have : c < a := by nlinarith
    nlinarith

/-- P6. The number of vectors q is m+1 and the m adjacent differences
are sampled uniformly. Coordinate bounds follow from the radius bound. -/
theorem proposition6 (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (x y : ℕ → ℝ)
    (box : ∀ i ≤ m, 0 < x i ∧ 0 < y i ∧ x i ≤ r^3 ∧ y i ≤ r^3)
    (ord : ∀ i < m, y i*x (i+1) < x i*y (i+1))
    (strict : ∀ i < m,
      x i*x (i+1)+y i*y (i+1) < x i*x i+y i*y i ∧
      x i*x (i+1)+y i*y (i+1) < x (i+1)*x (i+1)+y (i+1)*y (i+1)) :
    (∑ i ∈ range m, chord x y i)/(m:ℝ) ≤ 16*r^3/(m+1) := by
  have each (i : ℕ) (hi : i ∈ range m) :
      chord x y i ≤ (y (i+1)-x (i+1))-(y i-x i) := by
    have he := mem_range.mp hi
    obtain ⟨h₁,h₂,_,_⟩ := box i he.le
    obtain ⟨h₃,h₄,_,_⟩ := box (i+1) he
    obtain ⟨a,b⟩ := order_pair _ _ _ _ h₁ h₂ h₃ h₄ (ord i he) (strict i he).1 (strict i he).2
    unfold chord
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith,by nlinarith [mul_nonneg (sub_nonneg.mpr a.le) (sub_nonneg.mpr b.le)]⟩
  have hs := sum_le_sum each
  rw [sum_range_sub (fun i => y i-x i)] at hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := box 0 (Nat.zero_le _)
  obtain ⟨h₅,h₆,h₇,h₈⟩ := box m le_rfl
  have hsum : (∑ i ∈ range m, chord x y i) ≤ 2*r^3 := by linarith
  have mm : (1:ℝ) ≤ m := by exact_mod_cast hm
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith only [mul_le_mul_of_nonneg_right hsum (show (0:ℝ) ≤ m+1 by linarith),
    mul_nonneg (show 0 ≤ r^3 by linarith) (show (0:ℝ) ≤ 14*m-2 by linarith)]


/-- Every prefix of every possible choice of steps remains in the box.
Use this once for each coordinate, including the first rejected candidate. -/
def Safe (R : ℝ) (L : ℕ) (d : ℕ → ℝ) : Prop :=
  ∀ s : ℝ, R/3 ≤ s → s ≤ 2*R/3 → ∀ x : ℕ → ℝ, (∀ i < L, |x i| ≤ d i) →
    ∀ t ≤ L, 0 < s + (∑ i ∈ range t, x i) ∧ s + (∑ i ∈ range t, x i) < R

theorem safe_prefix {L : ℕ} {R : ℝ} {d : ℕ → ℝ} (hR : 0 < R)
    (hd : ∀ i < L, 0 ≤ d i) (h : (∑ i ∈ range L, d i) ≤ R/4) : Safe R L d := by
  intro s hs hs' x hx t ht
  have lower : -(∑ i ∈ range t, d i) ≤ ∑ i ∈ range t, x i := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun i hi => (abs_le.mp (hx i (lt_of_lt_of_le (mem_range.mp hi) ht))).1
  have upper : (∑ i ∈ range t, x i) ≤ ∑ i ∈ range t, d i :=
    sum_le_sum fun i hi => (abs_le.mp (hx i (lt_of_lt_of_le (mem_range.mp hi) ht))).2
  have bound : (∑ i ∈ range t, d i) ≤ R/4 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (range_mono ht) (fun i hi _ => hd i (mem_range.mp hi))) h
  constructor <;> linarith

/-- P7 in a finite uniform sample space. The expected per-step bound is P6.
The scale premise includes rounding down the retained layer count. -/
theorem proposition7 {Ω : Type} [Fintype Ω] (d : Ω → ℕ → ℝ) (L : ℕ) (R M : ℝ)
    (hR : 0 < R) (scale : (L:ℝ)*M ≤ R/8)
    (hd : ∀ w, ∀ i < L, 0 ≤ d w i)
    (avg : ∀ i < L, (∑ w, d w i) ≤ Fintype.card Ω * M) :
    ∃ good : Finset Ω, Fintype.card Ω ≤ 2*good.card ∧ ∀ w ∈ good, Safe R L (d w) := by
  classical
  let X := fun w => ∑ i ∈ range L, d w i
  let bad := univ.filter (fun w => R/4 < X w)
  have sum_le : (∑ w, X w) ≤ (Fintype.card Ω:ℝ)*(R/8) := by
    unfold X
    rw [sum_comm]
    apply le_trans (sum_le_sum (s:=range L) (fun i hi => avg i (mem_range.mp hi)))
    rw [sum_const,card_range,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg (α:=ℝ) (Fintype.card Ω))]
  have low : (bad.card:ℝ)*(R/4) ≤ ∑ w, X w := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans (sum_le_sum (s:=bad) (g:=X) (fun w hw => (mem_filter.mp hw).2.le))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ =>
      sum_nonneg (fun i hi => hd w i (mem_range.mp hi)))
  have size : 2*bad.card ≤ Fintype.card Ω := by
    have hr : (2:ℝ)*bad.card ≤ Fintype.card Ω := by
      apply le_of_mul_le_mul_right _ hR
      linarith
    exact_mod_cast hr
  refine ⟨badᶜ,by rw [card_compl]; omega,?_⟩
  intro w hw
  apply safe_prefix hR (hd w)
  exact le_of_not_gt fun h => mem_compl.mp hw (mem_filter.mpr ⟨mem_univ w,h⟩)
end BH.Source
#print axioms BH.Source.proposition7
#print axioms BH.Source.proposition6
