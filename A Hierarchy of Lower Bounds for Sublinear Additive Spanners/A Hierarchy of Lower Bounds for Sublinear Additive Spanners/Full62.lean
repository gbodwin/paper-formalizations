import Exact62
set_option autoImplicit false
open Modular21 Periodic61 Hierarchy Hierarchy.Shortcut Fintype
open scoped Classical
noncomputable section
namespace Cyl
variable {l h m k t n : ℕ} (F : Alphabet l)

open Filter Real
theorem full62 {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (B : ℕ), 0 < δ ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∃ G : Digraph (Fin n), Diameter G ⌈(n : ℝ)^δ⌉₊ ∧ (size G : ℝ) ≤ (n : ℝ)^(1+ε) ∧
        ∀ H, TC H = TC G → ∀ D, AtMost H D → D*B < ⌈(n : ℝ)^δ⌉₊ →
          (n : ℝ)^(2-ε) ≤ (size H : ℝ) := by
  obtain ⟨h,hh,h1,h2⟩ := choose_h hε
  obtain ⟨δ,hd,hev⟩ := scale (C h) (by unfold C; positivity) (4*h+2)
  refine ⟨δ,2*(2*h-1),hd,by omega,?_⟩
  filter_upwards [hev,eventually_ge_atTop (1:ℕ)] with n hn hn'
  let m := ⌈(n : ℝ)^δ⌉₊
  obtain ⟨hm,hl,hu⟩ := hn
  obtain ⟨G,hG,hs,hq⟩ := exactSize hh hm hl
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn'
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by exact (by omega : 1 ≤ 4*h+2).trans hm)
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
end Cyl
end
