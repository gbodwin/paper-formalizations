import PartExample
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Gate.Intro
theorem high (r : ℝ) (C : Cut Bool) (u : r = -5 ∨ r = 0)
    (h : 0 < ‖U C‖^2 ∧ 25 * ‖U C‖^2 ≤ ⟪X r,U C⟫^2) :
    C.1 true = true ∧ C.2 true = true ∧ C.1 false = decide (r=0) ∧ C.2 false = decide (r=0) := by
  rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type,
    Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool,U,atom,inside,root,d,one_mul,Real.sqrt_one,X,GraphRegularity.input,
    WithLp.ofLp_toLp,div_one,M] at h
  generalize C.1 true = a at *
  generalize C.2 true = b at *
  generalize C.1 false = c at *
  generalize C.2 false = e at *
  rcases u with rfl|rfl <;> cases a <;> cases b <;> cases c <;> cases e <;> norm_num at h <;> norm_num
theorem start : best U (X (-5)) = first := by
  have h := high _ _ (Or.inl rfl) (chosen (X (-5)) first (by
    rw [GraphRegularity.score,corner,spans.1];norm_num))
  norm_num at h
  exact Prod.ext (funext fun i => by cases i;exact h.2.2.1;exact h.1)
    (funext fun i => by cases i;exact h.2.2.2;exact h.2.1)
theorem next : best U (X 0) = all := by
  have h := high _ _ (Or.inr rfl) (chosen (X 0) all (by
    rw [GraphRegularity.score,full,spans.2.1];norm_num))
  norm_num at h
  exact Prod.ext (funext fun i => by cases i;exact h.2.2.1;exact h.1)
    (funext fun i => by cases i;exact h.2.2.2;exact h.2.1)
end GraphRegularity.Gate.Intro
