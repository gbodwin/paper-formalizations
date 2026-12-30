import Hierarchy.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace Hierarchy
noncomputable section
open Filter Real
open scoped Topology

def power (K : ℕ) : ℝ := 1 - 1/(K : ℝ)

theorem normal {r : ℕ} (hr : 0 < r) (k : ℕ) :
    (length r k : ℝ)^power (k+1) =
      ((k : ℝ) + (k+1 : ℝ)/r)^power (k+1) * (r : ℝ)^k := by
  have hr' : 0 < (r : ℝ) := by positivity
  have h : (length r k : ℝ) = ((k : ℝ) + (k+1 : ℝ)/r) * (r : ℝ)^(k+1) := by
    unfold length
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [h, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hr'.le, show ((k+1 : ℕ) : ℝ)*power (k+1) = (k : ℝ) by
      unfold power; push_cast; field_simp; ring, Real.rpow_natCast]

theorem slack {c : ℝ} {k : ℕ} (hk : 0 < k) (hc : c < 2 / (k : ℝ)^power (k+1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop,
      c * (length r k : ℝ)^power (k+1) + δ * (r : ℝ)^k < 2 * (r : ℝ)^k := by
  have hh := (lt_div_iff₀ (by positivity : 0 < (k : ℝ)^power (k+1))).mp hc
  obtain ⟨u,hu,hu'⟩ := exists_between hh
  have hl : Tendsto (fun r : ℕ => (k : ℝ)+(k+1 : ℝ)/r) atTop (𝓝 (k : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (k : ℝ))).add
      (tendsto_natCast_atTop_atTop.const_div_atTop (k+1 : ℝ))
  have hz : Tendsto (fun r : ℕ => c * ((k : ℝ)+(k+1 : ℝ)/r)^power (k+1)) atTop
      (𝓝 (c*(k : ℝ)^power (k+1))) :=
    tendsto_const_nhds.mul (hl.rpow_const (Or.inl (by positivity)))
  refine ⟨2-u, sub_pos.mpr hu', ?_⟩
  filter_upwards [hz.eventually_lt_const hu, eventually_ge_atTop (1:ℕ)] with r h hr
  rw [normal hr]
  have := mul_lt_mul_of_pos_right h (by positivity : 0 < (r : ℝ)^k)
  linarith

theorem log_error {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (A p : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * (log (n : ℝ))^p ≤ (δ/4) * (n : ℝ)^η := by
  have h := ((isLittleO_log_rpow_rpow_atTop p hη).const_mul_left A).bound
    (show 0 < δ/4 by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with n hn
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^η)] at hn
  exact (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])

theorem layer_choice {η : ℝ} (hη : 0 < η) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, R ≤ r ∧ 0 < r ∧ (r : ℝ)+2 ≤ (n : ℝ)^η ∧
      (n : ℝ)^η ≤ 4*(r : ℝ) := by
  filter_upwards [(power_growth hη).eventually (eventually_ge_atTop (4*((R:ℝ)+1)))]
    with n hn
  let r := ⌊(n : ℝ)^η / 2⌋₊
  have h : (r : ℝ) ≤ (n : ℝ)^η / 2 := Nat.floor_le (by positivity)
  have h' : (n : ℝ)^η / 2 < (r : ℝ)+1 := Nat.lt_floor_add_one _
  have hp : (R : ℝ) < r := by linarith
  have hpr : R < r := by exact_mod_cast hp
  exact ⟨r, hpr.le, by omega, by linarith, by linarith⟩

/-- Theorems 2.8 and 2.11, sublinear branch. The paper's K is k+1.
The stretch function can vary with n. The constants A,p,D are fixed.
The exponent loss can be arbitrarily small. -/
theorem sublinear {k : ℕ} (hk : 0 < k) {α c : ℝ} (hα : α < exponent (k+1))
    (hc : c < 2 / (k : ℝ)^power (k+1)) (A p : ℝ) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ,
      (∀ d : ℕ, D ≤ d → f d ≤ d + c * (d : ℝ)^power (k+1) + A * (log (n : ℝ))^p) →
      Hard n f ((n : ℝ)^α) := by
  obtain ⟨η,hη,hbase⟩ := hierarchy hα
  obtain ⟨δ,hδ,hslack⟩ := slack hk hc
  obtain ⟨R,hR⟩ := eventually_atTop.mp hslack
  filter_upwards [hbase, layer_choice hη (max R D), log_error hη hδ A p] with n hn hl he
  obtain ⟨r,hr,hr0,hu,hb⟩ := hl
  have ht := Nat.le_self_pow hk.ne' r
  have hd : D ≤ length r k := by
    unfold length
    exact (show D ≤ r^k by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hpow : (r : ℝ) ≤ (r : ℝ)^k := by exact_mod_cast ht
  have herr : A * (log (n : ℝ))^p ≤ δ * (r : ℝ)^k := by
    apply he.trans
    have := mul_le_mul_of_nonneg_left (show (n : ℝ)^η ≤ 4*(r : ℝ)^k by linarith) hδ.le
    linarith
  intro f h
  apply hn r hr0 hu f
  have ht' := hR r (by omega)
  have hf := h (length r k) hd
  push_cast
  linarith
end
end Hierarchy
