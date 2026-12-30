import Hierarchy.Padding
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Transfer finite parameters to *every* large n with arbitrary exponent
loss. The range of allowed r is simultaneous, so ε can depend on n. -/
set_option autoImplicit false
namespace Hierarchy
open Filter Real

noncomputable def exponent (K : ℕ) : ℝ := 1 + 1 / ((2:ℝ)^K - 1)

theorem scale_choice {α : ℝ} {k : ℕ} (hα : α < exponent (k+1)) :
    ∃ h : ℕ, 0 < h ∧ α * cost h k < demand h k := by
  let a := (2:ℝ)^(k+1)
  have ha : 1 < a := one_lt_pow₀ (by norm_num) (by omega)
  have ht : 0 < a - α*(a-1) := by
    change α < 1 + 1/(a-1) at hα
    have := (lt_div_iff₀ (by linarith : 0 < a-1)).mp (show α-1 < 1/(a-1) by linarith)
    linarith
  obtain ⟨h,hh⟩ := exists_nat_gt (max 0 (3*α*(a-1)/(a-α*(a-1))))
  rw [max_lt_iff] at hh
  refine ⟨h, by exact_mod_cast hh.1, ?_⟩
  have hu := (div_lt_iff₀ ht).mp hh.2
  unfold cost demand
  rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ 2^(k+1) by
    exact Nat.one_le_pow _ _ (by decide)), Nat.cast_add, Nat.cast_mul]
  push_cast
  dsimp [a] at hu
  linarith

theorem power_growth {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ => (n : ℝ)^z) atTop atTop :=
  (tendsto_rpow_atTop hz).comp tendsto_natCast_atTop_atTop

theorem round_scale {c b a : ℕ} {α : ℝ} (hc : 0 < c) (hb : 0 < b) (ha : 0 < a)
    (he : α*c < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
      m^c ≤ n ∧ (n : ℝ)^α ≤ (m : ℝ)^b ∧
      ∀ u : ℕ, (u : ℝ) ≤ (n : ℝ)^η → u^a ≤ m := by
  have hc' : 0 < (c : ℝ) := by positivity
  have hb' : 0 < (b : ℝ) := by positivity
  have ha' : 0 < (a : ℝ) := by positivity
  have lt : max 0 (α/b) < (c : ℝ)⁻¹ := by
    rw [max_lt_iff, ← one_div]
    exact ⟨by positivity, (div_lt_div_iff₀ hb' hc').mpr (by simpa)⟩
  obtain ⟨τ,hτ,hτ'⟩ := exists_between lt
  rw [max_lt_iff] at hτ
  refine ⟨τ/a, div_pos hτ.1 ha', ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (power_growth (sub_pos.mpr hτ')).eventually (eventually_ge_atTop 2)] with n hn hl
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  let m := ⌈(n : ℝ)^τ⌉₊
  have hu : (n : ℝ)^τ ≤ m := Nat.le_ceil _
  have hl' : (m : ℝ) ≤ (n : ℝ)^((c : ℝ)⁻¹) := by
    have h1 : 1 ≤ (n : ℝ)^τ := Real.one_le_rpow hn' hτ.1.le
    have h2 : (m : ℝ) < (n : ℝ)^τ + 1 := Nat.ceil_lt_add_one (by positivity)
    have eq : (n : ℝ)^((c : ℝ)⁻¹) = (n : ℝ)^τ * (n : ℝ)^((c : ℝ)⁻¹-τ) := by
      rw [← Real.rpow_add hn0, add_sub_cancel]
    rw [eq]
    exact (show (m : ℝ) ≤ (n : ℝ)^τ * 2 by linarith).trans
      (mul_le_mul_of_nonneg_left hl (by positivity))
  refine ⟨m, ?_, ?_, ?_⟩
  · have e := pow_le_pow_left₀ (by positivity) hl' c
    rw [Real.rpow_inv_natCast_pow hn0.le hc.ne'] at e
    exact_mod_cast e
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) hu b)
    rw [← Real.rpow_mul_natCast hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn' ((div_lt_iff₀ hb').mp hτ.2).le
  · intro u h
    have e := pow_le_pow_left₀ (by positivity) h a
    rw [← Real.rpow_mul_natCast hn0.le, div_mul_cancel₀ _ ha'.ne'] at e
    exact_mod_cast e.trans hu

theorem hierarchy {k : ℕ} {α : ℝ} (hα : α < exponent (k+1)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → (r : ℝ)+2 ≤ (n : ℝ)^η →
      ∀ f : ℕ → ℝ, f (length r k) < ((length r k + 2*r^k : ℕ) : ℝ) →
      Hard n f ((n : ℝ)^α) := by
  obtain ⟨h,hh,he⟩ := scale_choice hα
  have hc : 0 < cost h k := by
    have e : 1 < 2^(k+1) := one_lt_pow₀ (by decide) (by omega)
    unfold cost; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨η,hη,hev⟩ := round_scale hc (by unfold demand; positivity)
    (show 0 < overhead h k by unfold overhead; omega) he
  refine ⟨η,hη,?_⟩
  filter_upwards [hev] with n hn
  obtain ⟨m,h1,h2,h3⟩ := hn
  intro r hr hl f hf
  exact finiteBound hh hr (h3 (r+2) (by push_cast; exact hl)) h1 h2 hf
end Hierarchy
