import PartLong
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Gate.Intro
abbrev E := Vec (Bool × Bool)
def d : Bool → ℝ := fun _ => 1
def M (r : ℝ) : Mat Bool := fun p => if p.1 then (if p.2 then r else 4) else (if p.2 then 4 else 2)
def X (r : ℝ) := GraphRegularity.input (M r) d
def U (C : Cut Bool) := atom d C
def first : Cut Bool := (id,id)
def all : Cut Bool := (fun _ => true,fun _ => true)
theorem chosen (y : E) (c : Cut Bool) (h : 5 ≤ GraphRegularity.score y (U c)) :
    let v := U (best U y)
    0 < ‖v‖^2 ∧ 25 * ‖v‖^2 ≤ ⟪y,v⟫^2 := by
  intro v
  have z : 5 ≤ GraphRegularity.score y v := h.trans
    ((univ.exists_max_image (fun t => GraphRegularity.score y (U t)) univ_nonempty).choose_spec.2
      c (mem_univ _))
  unfold GraphRegularity.score at z
  have p : 0 < ‖v‖ := by
    by_contra! h
    rw [le_antisymm h (norm_nonneg _),div_zero] at z
    norm_num at z
  have u := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ p).mp z) 2
  rw [sq_abs,mul_pow] at u
  exact ⟨by positivity,by norm_num at u;exact u⟩
theorem corner (r : ℝ) : ⟪X r,U first⟫ = r := by
  simp [X,M,U,d,GraphRegularity.input,atom,root,inside,first,PiLp.inner_apply,
    Fintype.sum_prod_type]
theorem full (r : ℝ) : ⟪X r,U all⟫ = r+10 := by
  simp [X,M,U,d,GraphRegularity.input,atom,root,inside,all,PiLp.inner_apply,
    Fintype.sum_prod_type];ring
theorem spans : ‖U first‖=1 ∧ ‖U all‖=2 ∧ ‖U all-U first‖^2=3 := by
  have a : ‖U first‖^2=1 := by
    rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fintype.sum_prod_type]
    norm_num [U,d,atom,root,inside,first]
    decide
  have b : ‖U all‖^2=4 := by
    rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fintype.sum_prod_type]
    norm_num [U,d,atom,root,inside,all]
  refine ⟨by nlinarith [norm_nonneg (U first)],by nlinarith [norm_nonneg (U all)],?_⟩
  rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fintype.sum_prod_type]
  norm_num [U,d,atom,root,inside,all,first]
end GraphRegularity.Gate.Intro
