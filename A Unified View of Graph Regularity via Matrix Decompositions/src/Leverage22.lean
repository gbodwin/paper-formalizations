import Scope22
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset Real
namespace Wrap
variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V]
def energy (u : U → ℝ) (v : V → ℝ) (X : U × V → ℝ) :=
  ∑ x, u x * ∑ y, v y * X (x,y)^2

theorem leverage {u : U → ℝ} {v : V → ℝ} (hv : ∀ y, 0 < v y)
    {r : ℕ} (hr : 0 < r) (A : I → Box U V) (hi : Fintype.card I ≤ r)
    (he : energy u v (value A) ≤ 1) :
    ∃ (a : U → ℝ) (b : V → ℝ), (∀ x, 0 ≤ a x) ∧ (∀ y, 0 ≤ b y) ∧
      (∑ x, u x * a x) ≤ 1 ∧ (∑ y, v y * b y) ≤ 1 ∧
      ∀ x y, value A (x,y)^2 ≤ r*a x*b y := by
  let g (i : I) : EuclideanSpace ℝ V := WithLp.toLp 2 fun y =>
    if (A i).col y then √(v y) else 0
  let W := Submodule.span ℝ (Set.range g)
  let f (x : U) : EuclideanSpace ℝ V := WithLp.toLp 2 fun y => √(v y) * value A (x,y)
  have hf (x) : f x ∈ W := by
    rw [show W = _ from rfl,Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i => if (A i).row x then (A i).c else 0,?_⟩
    apply PiLp.ext
    intro y
    let ev := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : V => ℝ) y
    change ev _ = √(v y) * ∑ i, (A i).atP (x,y)
    rw [map_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hx : (A i).row x <;> by_cases hy : (A i).col y <;>
      simp [ev,g,Box.atP,Box.hit,hx,hy,mul_comm]
  let w (x : U) : W := ⟨f x,hf x⟩
  let e := stdOrthonormalBasis ℝ W
  let E := fun k => (e k : EuclideanSpace ℝ V)
  let l (y : V) := ∑ k, (E k y)^2
  let a (x : U) := ‖w x‖^2
  have hr' : (0:ℝ) < r := by positivity
  have ln (y) : 0 ≤ l y := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨a,fun y => l y / (v y*r),fun _ => sq_nonneg _,
    fun y => div_nonneg (ln y) (mul_pos (hv y) hr').le,?_,?_,?_⟩
  · have ha (x) : a x = ∑ y, v y * value A (x,y)^2 := by
      change ‖f x‖^2 = _
      rw [EuclideanSpace.real_norm_sq_eq]
      apply sum_congr rfl
      intro y _
      change (√(v y)*_)^2 = _
      rw [mul_pow,sq_sqrt (hv y).le]
    simp_rw [ha]
    exact he
  · have hl : ∑ y, l y = (Module.finrank ℝ W:ℝ) := by
      unfold l
      rw [sum_comm]
      have hu k : ∑ y, (E k y)^2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq]
        simp only [E,Submodule.norm_coe,e.orthonormal.1,one_pow]
      simp [hu]
    have hh (y) : v y * (l y/(v y*r)) = l y / r := by
      have := hv y
      field_simp
    simp_rw [hh]
    rw [← sum_div,hl,div_le_iff₀ hr',one_mul]
    have hw : Module.finrank ℝ W ≤ Fintype.card I := by
      simpa [Set.finrank] using (finrank_range_le_card (R := ℝ) g)
    exact_mod_cast hw.trans hi
  · intro x y
    have eq : ∑ k, ⟪e k,w x⟫ * E k y = √(v y) * value A (x,y) := by
      let ev := (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : V => ℝ) y).toLinearMap.comp W.subtype
      have h := congrArg ev (e.sum_repr' (w x))
      rw [map_sum] at h
      simp_rw [map_smul,smul_eq_mul] at h
      exact h
    have hs := sum_mul_sq_le_sq_mul_sq univ (fun k => ⟪e k,w x⟫) (fun k => E k y)
    rw [eq,e.sum_sq_inner_right,mul_pow,sq_sqrt (hv y).le] at hs
    have := hv y
    rw [← mul_div_assoc,le_div_iff₀ (mul_pos this hr')]
    change _ ≤ (r:ℝ) * ‖w x‖^2 * ∑ k, E k y ^ 2
    linarith only [mul_le_mul_of_nonneg_right hs hr'.le]
end Wrap
