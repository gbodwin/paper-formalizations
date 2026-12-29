import Mass22
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V]

def normwt (d : U → ℝ) (x : U) := d x / ∑ z, d z

theorem prob_norm {d : U → ℝ} (hd : ∀ x, 0 ≤ d x) (hm : 0 < ∑ x, d x) :
    Prob (normwt d) :=
  ⟨fun x => div_nonneg (hd x) hm.le,by simp only [normwt,← sum_div,div_self hm.ne']⟩

theorem norm_vol (d : U → ℝ) (b : Box U U) :
    vol (normwt d) (normwt d) b = vol d d b / (∑ z, d z)^2 := by
  simp only [vol,sum_div,normwt]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [div_mul_div_comm,div_mul_eq_mul_div,pow_two]

omit [Fintype U] [Fintype V] in
theorem scale_value (A : I → Box U V) (z : ℝ) :
    value (fun i => (A i).mul z) = fun p => z * value A p := by
  funext p
  simp only [value,at_mul,mul_sum]

theorem paper {r : ℕ} (hr : 0 < r) (A : I → Box U U)
    (hi : Fintype.card I ≤ r) (hd : depthTwo A)
    {d : U → ℝ} (hpos : ∀ x, 0 < d x) (hm : 0 < ∑ x, d x)
    {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C)
    (hx : ∀ p, (∑ x, d x)^2 * |value A p| ≤ C*√r*B) :
    ∃ (J : Type) (_ : Fintype J) (D : J → Box U U),
      (Fintype.card J:ℝ) ≤ (2+18*(C+1))*r ∧ value D = value A ∧
      ∀ j, |(D j).c| * (∑ x, if (D j).row x then d x else 0) *
        (∑ y, if (D j).col y then d y else 0) ≤ B := by
  let m := (∑ z, d z)^2
  let z := m/B
  have hp : 0 < m := by unfold m; positivity
  have hz : 0 < z := div_pos hp hB
  let E := fun i => (A i).mul z
  have he : depthTwo E := hd
  have hh (p : U × U) : |value E p| ≤ C*√r := by
    unfold E
    rw [scale_value,abs_mul,abs_of_pos hz,show z = m/B from rfl,div_mul_eq_mul_div,
      div_le_iff₀ hB]
    exact hx p
  have pr := prob_norm (fun x => (hpos x).le) hm
  obtain ⟨J,inst,F,hj,hf,ht⟩ := bounded pr pr hr E hi he hC hh
  refine ⟨J,inst,fun j => (F j).mul z⁻¹,hj,?_,?_⟩
  · rw [scale_value,hf]
    unfold E
    rw [scale_value]
    funext p
    exact inv_mul_cancel_left₀ hz.ne' _
  · intro j
    rw [← factored,vol_mul,abs_of_pos (inv_pos.mpr hz),inv_mul_le_iff₀ hz]
    have ht' := ht j
    rw [norm_vol,div_le_iff₀ hp,one_mul] at ht'
    rw [show z = m/B from rfl,div_mul_cancel₀ _ hB.ne']
    exact ht'
end Wrap
