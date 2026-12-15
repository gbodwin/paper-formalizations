import OnlineReachabilityPreservers.LarchTangent

/-! A lower bound from the shortest edge and the mean incidence degree. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Larch
open Finset
variable {V : Type*} [DecidableEq V] {A : Finset V} {F : Finset (Finset V)}
open intervalIntegral
variable {d q : ℕ}

noncomputable def rate (q d : ℕ) := ∫ t : ℝ in 0..1, (1 - t^q)^d

theorem pointwise (inside : ∀ e ∈ F, e ⊆ A)
    (large : ∀ e ∈ F, q ≤ w e) (budget : ∑ e ∈ F, e.card ≤ d*A.card)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (A.card : ℝ)*(1-t^q)^d ≤ ∑ v ∈ A, survival (star F v) t := by
  let x := 1-t^q
  have lo : 0 ≤ x := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)
  have hi : x ≤ 1 := sub_le_self _ (pow_nonneg ht.1 _)
  have gain (v : V) : x^d + ((d : ℝ) - (star F v).card)*(x^d*(1-x)) ≤ survival (star F v) t := by
    refine (tangent lo hi d (star F v).card).trans ?_
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => lo) (fun e m =>
      sub_le_sub_left (pow_le_pow_of_le_one ht.1 ht.2 (large _ (mem_filter.mp m).1)) 1)
  have avg : (∑ v ∈ A, ((star F v).card : ℝ)) ≤ (A.card : ℝ)*d := by
    exact_mod_cast (degree_sum inside).le.trans (budget.trans_eq (mul_comm _ _))
  have h := sum_le_sum (s := A) (fun v _ => gain v)
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr avg)
    (mul_nonneg (pow_nonneg lo _) (sub_nonneg.mpr hi)))).trans h

theorem average (inside : ∀ e ∈ F, e ⊆ A)
    (large : ∀ e ∈ F, q ≤ w e) (budget : ∑ e ∈ F, e.card ≤ d*A.card) :
    (A.card : ℝ)*rate q d ≤ value A F := by
  let g (v : V) := survival (star F v)
  have c : Continuous (fun t : ℝ => (A.card : ℝ)*(1-t^q)^d) := by fun_prop
  have b : Continuous (fun t => ∑ v ∈ A, g v t) := continuous_finsetSum _ fun v _ => cont _
  have bound := integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (c.intervalIntegrable _ _) (b.intervalIntegrable _ _) fun _ m => pointwise inside large budget m
  rw [intervalIntegral.integral_const_mul,integral_finsetSum (f := g)
    (fun v _ => (cont _).intervalIntegrable _ _)] at bound
  exact bound

end OnlineReachabilityPreservers.Larch
