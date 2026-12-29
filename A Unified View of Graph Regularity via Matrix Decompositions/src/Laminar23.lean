import Budget23
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V]
variable {u : U → ℝ} {v : V → ℝ} {r : ℕ}

theorem linear (hu : Prob u) (hv : Prob v) (hr : 0 < r)
    (A : I → Box U V) (hi : Fintype.card I ≤ r) (h : Laminar (crowds A))
    (he : energy u v (value A) ≤ 1) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ p, quiet A p → |value A p| ≤ C*√r) :
    Bound u v (value A) ((6+36*(C+1))*r) := by
  rw [recut A h]
  exact ((base_cap hu hv hr A hi h hc hb).add (top_energy hu hv A hi h he)).mono
    (by push_cast; apply le_of_eq; ring)

theorem uniform (hu : Prob u) (hv : Prob v) (hr : 0 < r)
    (A : I → Box U V) (hi : Fintype.card I ≤ r) (h : Laminar (crowds A))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ p, |value A p| ≤ C*√r) :
    Bound u v (value A) ((6+36*(C+1))*r+C*√r) := by
  rw [recut A h]
  exact ((base_cap hu hv hr A hi h hc (fun p _ => hb p)).add (top_cap hu hv A hi h hb)).mono
    (by push_cast; apply le_of_eq; ring)

theorem prefix_bound (hu : Prob u) (hv : Prob v) (hp : ∀ y, 0 < v y) (hr : 0 < r)
    {n : ℕ} {X : U × V → ℝ} (A : Fin n → Box U V)
    (hn : n ≤ r) (hs : Prefix u v X A) (h : Laminar (crowds A))
    (he : energy u v (value A) ≤ 1) (J : ℕ) (hj : 14*(r:ℝ)+2 ≤ (4/3:ℝ)^J) :
    Bound u v (value A) (8*r+132*r*(J+1)) := by
  have hi : Fintype.card (Fin n) ≤ r := by simpa using hn
  have hk (k : Fin n × Bool) :
      |(base A h k).c| * √(area u v (base A h k).hit) ≤ 4^(2*r) :=
    ((base_coeff hu hv A h k).trans (coeff hu hv A hs he k.1)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hj' : 7*↑(2*r:ℕ)+2 ≤ (4/3:ℝ)^J := by push_cast; linarith
  have hb := short_tail hu hv hp (show 0 < 2*r by omega) (base A h) (base_size hi)
    (base_depth A h) (base_energy hu hv A h he) hk J hj'
  rw [recut A h]
  exact (hb.add (top_energy hu hv A hi h he)).mono (by push_cast; apply le_of_eq; ring)

theorem diagonal_energy (d : U → ℝ) (B : ℝ) (A : I → Box U U) (hm : 0 < ∑ x, d x)
    (hb : 0 < B) :
    energy (normwt d) (normwt d) (value (fun i => (A i).mul ((∑ x, d x)^2/B))) =
      (∑ x, d x)^2 * energy d d (value A) / B^2 := by
  rw [scale_value]
  simp only [energy,normwt,mul_sum,sum_div]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  field_simp

theorem source (hr : 0 < r) (A : I → Box U U)
    (hi : Fintype.card I ≤ r) (h : Laminar (crowds A))
    {d : U → ℝ} (hd : ∀ x, 0 < d x) (hm : 0 < ∑ x, d x)
    {B C : ℝ} (hb : 0 < B) (hc : 0 ≤ C)
    (he : (∑ x, d x)^2 * energy d d (value A) ≤ B^2)
    (hx : ∀ p, quiet A p → (∑ x, d x)^2 * |value A p| ≤ C*√r*B) :
    ∃ (J : Type) (_ : Fintype J) (F : J → Box U U),
      (Fintype.card J:ℝ) ≤ (6+36*(C+1))*r ∧ value F = value A ∧
      ∀ j, |(F j).c| * (∑ x, if (F j).row x then d x else 0) *
        (∑ y, if (F j).col y then d y else 0) ≤ B := by
  let m := (∑ z, d z)^2
  let z := m/B
  have hp : 0 < m := by unfold m; positivity
  have hz : 0 < z := div_pos hp hb
  let E := fun i => (A i).mul z
  have hl : Laminar (crowds E) := h
  have hh (p : U × U) (hq : quiet E p) : |value E p| ≤ C*√r := by
    unfold E
    rw [scale_value,abs_mul,abs_of_pos hz,show z = m/B from rfl,div_mul_eq_mul_div,
      div_le_iff₀ hb]
    exact hx p hq
  have ht : energy (normwt d) (normwt d) (value E) ≤ 1 := by
    rw [show E = (fun i => (A i).mul ((∑ x, d x)^2/B)) by rfl,
      diagonal_energy d B A hm hb,div_le_iff₀ (by positivity : 0 < B^2),one_mul]
    exact he
  have pr := prob_norm (fun x => (hd x).le) hm
  obtain ⟨J,inst,F,hj,hf,hv⟩ := linear pr pr hr E hi hl ht hc hh
  refine ⟨J,inst,fun j => (F j).mul z⁻¹,hj,?_,?_⟩
  · rw [scale_value,hf]
    unfold E
    rw [scale_value]
    funext p
    exact inv_mul_cancel_left₀ hz.ne' _
  · intro j
    rw [← factored,vol_mul,abs_of_pos (inv_pos.mpr hz),inv_mul_le_iff₀ hz]
    have hv' := hv j
    rw [norm_vol,div_le_iff₀ hp,one_mul] at hv'
    rw [show z = m/B from rfl,div_mul_cancel₀ _ hb.ne']
    exact hv'
end Wrap
