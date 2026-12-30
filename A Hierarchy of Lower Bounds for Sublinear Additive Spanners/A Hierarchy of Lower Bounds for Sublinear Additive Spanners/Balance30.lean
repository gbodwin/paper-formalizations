import Hierarchy.PromotionBuild
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Preliminary

variable {K R n i : ℕ} {Z : ℝ}

def mass (n R : ℕ) (Z : ℝ) : ℕ → ℝ
  | 0 => n
  | i+1 => mass n R Z i ^2 * (R:ℝ)^i / Z

def weight (K : ℕ) := 2^(K+1)-(K+2)
def slope (K : ℕ) : ℝ := (weight K:ℝ)/denominator K
def term (n K R : ℕ) := (n:ℝ)^exponent (K+1) * (R:ℝ)^slope K

theorem growth30 (i : ℕ) : i+2 ≤ 2^(i+1) := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ];omega

theorem nextWeight (i : ℕ) : weight (i+1)=2*weight i+(i+1) := by
  unfold weight;rw [pow_succ 2 (i+1)]
  have := growth30 i;omega

theorem slopeBound (K : ℕ) : 0≤slope K ∧ slope K<1 := by
  have hp : (0:ℝ) < denominator K := by exact_mod_cast den_pos K
  unfold slope
  refine ⟨by positivity,(div_lt_one hp).mpr ?_⟩
  have := growth30 K
  exact_mod_cast (show weight K<denominator K by unfold denominator weight;omega)

theorem balance30 (n R : ℕ) (hz : 0<Z) (K : ℕ) :
    mass n R Z (K+1)*Z^denominator K =
      (n:ℝ)^(2^(K+1):ℕ) * (R:ℝ)^weight K := by
  induction K with
  | zero => norm_num [mass,denominator,weight];field_simp
  | succ k ih =>
    rw [mass,den_step,nextWeight,pow_add Z,pow_one,pow_mul',pow_add (R:ℝ) (2*weight k),
      pow_mul' (R:ℝ),pow_succ 2 (k+1),pow_mul (n:ℝ)]
    field_simp
    rw [mul_comm _ ((R:ℝ)^(k+1)),mul_assoc,← mul_pow,ih,mul_pow,mul_assoc]

theorem balanced (hn : 0<n) (hr : 0<R) (K : ℕ) :
    mass n R (term n K R) (K+1)=1 := by
  have hz : 0<term n K R := by unfold term;positivity
  have hp : (0:ℝ) < denominator K := by exact_mod_cast den_pos K
  have hd : (denominator K:ℝ) = (2:ℝ)^(K+1)-1 := by
    unfold denominator
    rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide))]
    push_cast; rfl
  apply mul_right_cancel₀ (pow_ne_zero (denominator K) hz.ne')
  rw [balance30 _ _ hz,one_mul]
  have he : exponent (K+1)*(denominator K:ℝ) = ((2^(K+1) : ℕ):ℝ) := by
    unfold exponent
    rw [← hd,add_mul,div_mul_cancel₀ _ hp.ne',hd]
    push_cast; ring
  rw [term,mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)),
    he,Real.rpow_natCast,← Real.rpow_mul_natCast (by positivity : 0 ≤ (R:ℝ)),
    slope,div_mul_cancel₀ _ hp.ne',Real.rpow_natCast]

theorem example30 : slope 2=4/7 ∧ exponent 3=8/7 := by
  norm_num [slope,weight,denominator,exponent]

end Preliminary
end
