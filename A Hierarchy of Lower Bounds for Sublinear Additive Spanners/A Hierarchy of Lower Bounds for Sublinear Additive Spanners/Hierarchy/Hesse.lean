import Hierarchy.ShortcutCounts
import Hierarchy.Scale

/-! Hesse's conclusion via the periodic product in section 6, for
all sufficiently large exact n. The diameter is the ceiling of n^δ. -/
set_option autoImplicit false
namespace Hierarchy.Shortcut
open Filter Real
open scoped Classical
noncomputable section

theorem choose_h {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℕ, 0 < h ∧ (h : ℝ)^2 ≤ C h * ε ∧
      (2 - ε)*((C h : ℝ)+1) ≤ 4*(h : ℝ)^3 := by
  obtain ⟨h,hh⟩ := exists_nat_gt (13/ε)
  have hp : 0 < h := by exact_mod_cast (show (0:ℝ) < h from lt_trans (by positivity) hh)
  have hh' := (div_lt_iff₀ hε).mp hh
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
  have h2 := mul_le_mul_of_nonneg_right hh'.le (sq_nonneg (h : ℝ))
  have h3 := mul_nonneg hε.le (sq_nonneg (h : ℝ))
  refine ⟨h,hp,?_⟩
  unfold C
  push_cast
  constructor <;> nlinarith

theorem scale (c : ℕ) (hc : 0 < c) (u : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      let m := ⌈(n : ℝ)^δ⌉₊
      u ≤ m ∧ m^c ≤ n ∧ n ≤ m^(c+1) := by
  let δ : ℝ := ((c : ℝ)+1)⁻¹
  have hc' : (0:ℝ) < c := by positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hgap : δ < (c : ℝ)⁻¹ := by
    unfold δ; rw [← one_div, ← one_div (c:ℝ)]; exact one_div_lt_one_div_of_lt hc' (by linarith)
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (power_growth hd).eventually (eventually_ge_atTop (u:ℝ)),
    (power_growth (sub_pos.mpr hgap)).eventually (eventually_ge_atTop 2)] with n hn hu hg
  let m := ⌈(n : ℝ)^δ⌉₊
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl : (n : ℝ)^δ ≤ m := Nat.le_ceil _
  have hr : (m:ℝ) ≤ (n : ℝ)^((c : ℝ)⁻¹) := by
    have ha := Real.one_le_rpow hn' hd.le
    have hb : (m:ℝ) < (n : ℝ)^δ+1 := Nat.ceil_lt_add_one (by positivity)
    have he : (n : ℝ)^((c : ℝ)⁻¹) = (n : ℝ)^δ * (n : ℝ)^((c : ℝ)⁻¹-δ) := by
      rw [← Real.rpow_add hn0, add_sub_cancel]
    rw [he]
    exact (show (m:ℝ) ≤ (n : ℝ)^δ * 2 by linarith).trans
      (mul_le_mul_of_nonneg_left hg (by positivity))
  refine ⟨by exact_mod_cast hu.trans hl, ?_, ?_⟩
  · have e := pow_le_pow_left₀ (by positivity) hr c
    rw [Real.rpow_inv_natCast_pow hn0.le hc.ne'] at e
    exact_mod_cast e
  · have e := pow_le_pow_left₀ (by positivity) hl (c+1)
    rw [show δ = ((↑(c+1 : ℕ) : ℝ))⁻¹ by simp [δ],
      Real.rpow_inv_natCast_pow hn0.le (by omega)] at e
    exact_mod_cast e

/-- Theorem 6.2. An explicit constant-factor threshold implies the
little-o assertion, even for shortcuts that replace original arcs. -/
theorem theorem_6_2 {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (B : ℕ), 0 < δ ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∃ G : Digraph (Fin n), Diameter G ⌈(n : ℝ)^δ⌉₊ ∧ (size G : ℝ) ≤ (n : ℝ)^(1+ε) ∧
        ∀ H, TC H = TC G → ∀ D, AtMost H D → D*B < ⌈(n : ℝ)^δ⌉₊ →
          (n : ℝ)^(2-ε) ≤ (size H : ℝ) := by
  obtain ⟨h,hh,h1,h2⟩ := choose_h hε
  obtain ⟨δ,hd,hev⟩ := scale (C h) (by unfold C; positivity) (2*h+1)
  refine ⟨δ,2*h-1,hd,by omega,?_⟩
  filter_upwards [hev,eventually_ge_atTop (1:ℕ)] with n hn hn'
  let m := ⌈(n : ℝ)^δ⌉₊
  obtain ⟨hm,hl,hu⟩ := hn
  obtain ⟨G,hG,hs,hq⟩ := finite hh hm hl
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn'
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by exact (by omega : 1 ≤ 2*h+1).trans hm)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hm0 : 0 < (m:ℝ) := by linarith
  refine ⟨G,hG,?_,?_⟩
  · apply le_trans (by exact_mod_cast hs : (size G : ℝ) ≤ (n : ℝ)*(m : ℝ)^(h^2))
    rw [Real.rpow_add hn0, Real.rpow_one]
    apply mul_le_mul_of_nonneg_left _ hn0.le
    apply le_trans _ (Real.rpow_le_rpow (by positivity : 0 ≤ (m : ℝ)^C h)
      (by exact_mod_cast hl : (m : ℝ)^C h ≤ n) hε.le)
    rw [← Real.rpow_natCast_mul hm0.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by push_cast; exact h1)
  · intro H e D a d
    apply le_trans _ (by exact_mod_cast hq H e D a d : (m : ℝ)^(4*h^3) ≤ size H)
    by_cases hp : 0 ≤ 2 - ε
    · have he : (n : ℝ) ≤ (m : ℝ)^(C h+1) := by exact_mod_cast hu
      apply le_trans (Real.rpow_le_rpow hn0.le he hp)
      rw [← Real.rpow_natCast_mul hm0.le, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hm1
      push_cast
      rwa [mul_comm]
    · have he := Real.rpow_le_rpow_of_exponent_le hn1 (show 2-ε ≤ 0 by linarith)
      rw [Real.rpow_zero] at he
      exact he.trans (one_le_pow₀ hm1)
end
end Hierarchy.Shortcut
