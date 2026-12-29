import Unlayered.WalkProgram
namespace Unlayered.LPBoundary
open Inner LP Finset
noncomputable section
variable {r c i : ℤ} {b : ℝ} {w : Var → ℝ}

theorem case_bounds (hr : 2*c ≤ r) (hi : Valid c i) (h : feasible r c i b w) :
    let z := dot (domain c) w (fun q => (qy c i q : ℝ))
    z ≤ -(i : ℝ)*b ∧ z ≤ -((i : ℝ)-1)*b := by
  constructor
  · apply dual h
    intro j hj
    have hs := (support hr hi (translated (r := r) (i := i) j hj)).1
    simp only [add_sub_cancel_right] at hs
    exact_mod_cast hs
  · apply dual h
    intro j hj
    have hs := (support hr hi (translated (r := r) (i := i) j hj)).2
    simp only [add_sub_cancel_right] at hs
    exact_mod_cast hs

theorem nonsparse_optimum (hc : 2 ≤ c) (hr : 2*c ≤ r) :
    ∃ w, optimal r c 1 1 w ∧ w (true,1) = 1 ∧ w (true,2) = 1 := by
  let v := addOne (true,1) (addOne (true,2) (fun _ => 0))
  have h₁ : (true,1) ∈ domain c := (domain_iff _).mpr ⟨le_rfl,by dsimp;omega⟩
  have h₂ : (true,2) ∈ domain c := (domain_iff _).mpr ⟨by decide,hc⟩
  have sumv (f : Var → ℝ) : dot (domain c) v f = f (true,2) + f (true,1) := by
    unfold v
    rw [shift h₁,shift h₂]
    simp [dot]
  refine ⟨v,⟨⟨?_,?_⟩,?_⟩,by norm_num [v,addOne],by norm_num [v,addOne]⟩
  · intro j _
    unfold v addOne
    split_ifs <;> norm_num
  · rw [sumv]
    simp [qx,X]
  · intro u hu
    rw [sumv]
    have h : qy c 1 (true,2) = -1 := by
      simp only [qy,ite_true]
      linarith only [twiceY c 2,twiceY c 1]
    have h' : qy c 1 (true,1) = 0 := by simp [qy]
    rw [h,h']
    simpa using (case_bounds hr ⟨le_rfl,by omega⟩ hu).1

theorem negative_endpoint (hc : 1 ≤ c) (hb : b < 0) (h : feasible r c 1 b w) :
    dot (domain c) w (fun q => (qy c 1 q : ℝ)) < 0 := by
  have ex : ∃ j ∈ domain c, j.1 = false ∧ 0 < w j := by
    by_contra hn
    apply hb.not_ge
    rw [← h.2]
    apply sum_nonneg
    intro j hj
    have hv := ((domain_iff j).mp hj).1
    have hw := h.1 j hj
    cases he : j.1 with
    | false =>
      have hz : w j = 0 := le_antisymm (le_of_not_gt fun hh => hn ⟨j,hj,he,hh⟩) hw
      simp [hz]
    | true =>
      apply mul_nonneg hw
      dsimp only
      exact_mod_cast (show 0 ≤ qx r c 1 j by simp [qx,he,X];omega)
  obtain ⟨k,hk,hf,hp⟩ := ex
  have hs (j : Var) (hj : j ∈ domain c) := (domain_iff j).mp hj
  have hy : 0 < Y c 1 := by nlinarith [twiceY c 1]
  apply sum_neg'
  · intro j hj
    apply mul_nonpos_of_nonneg_of_nonpos (h.1 j hj)
    have hq : qy c 1 j ≤ 0 := by
      unfold qy
      split
      · linarith only [parabola c 1 j.2,consecutive (1-j.2)]
      · linarith only [hy,(Y_bounds (hs j hj)).1]
    dsimp only
    exact_mod_cast hq
  · refine ⟨k,hk,mul_neg_of_pos_of_neg hp ?_⟩
    have hq : qy c 1 k < 0 := by
      simp only [qy,hf,Bool.false_eq_true,ite_false]
      linarith only [hy,(Y_bounds (hs k hk)).1]
    dsimp only
    exact_mod_cast hq
end
end Unlayered.LPBoundary
