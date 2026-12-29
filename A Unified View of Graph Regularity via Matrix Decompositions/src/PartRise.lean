import PartMax
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Gate.Intro
abbrev y := X (-5)
theorem initEq : approx y U 0 = 0 := by simp [approx,stage]
theorem firstEq : pick y U 0=first := by rw [pick,initEq,sub_zero]; exact start
theorem approxEq : approx y U 1 = (-5:ℝ) • U first := by
  obtain ⟨c,e⟩ := expansion y U 1
  rw [Fin.sum_univ_one,Fin.val_zero,firstEq] at e
  have z : ⟪y-approx y U 1,U (pick y U 0)⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (selected_mem y U 0)
  rw [firstEq,←e,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,spans.1,
    y,corner] at z
  rw [←e,show c 0 = -5 by linarith]
theorem remain : y - approx y U 1 = X 0 := by
  rw [approxEq]
  apply PiLp.ext
  rintro ⟨i,j⟩
  cases i <;> cases j <;> norm_num [y,X,M,GraphRegularity.input,U,d,first,atom,root,inside]
theorem rise : phi y U 0 < phi y U 1 := by
  have a : phi y U 0 = 5 := by
    rw [phi,initEq,sub_zero,approxEq,norm_smul,spans.1];norm_num
  let v := approx y U 2-approx y U 1
  have e : pick y U 1=all := by rw [pick,remain];exact next
  have h : ⟪y-approx y U 2,U (pick y U 1)⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (selected_mem y U 1)
  have j := ortho y U (Nat.le_succ 1) _ (selected_mem y U 0)
  rw [firstEq] at j
  rw [e,inner_sub_left] at h
  have f := full 0
  rw [←remain,inner_sub_left] at f
  have k : ⟪v,U all-U first⟫ = 10 := by
    unfold v
    rw [inner_sub_right,j,inner_sub_left]
    linarith
  have t := abs_real_inner_le_norm v (U all-U first)
  rw [k,abs_of_pos (by norm_num)] at t
  have p := pow_le_pow_left₀ (by norm_num) t 2
  rw [mul_pow,spans.2.2] at p
  rw [a]
  change 5 < ‖v‖
  nlinarith [norm_nonneg v]
end GraphRegularity.Gate.Intro
