import Hierarchy.UpperTheorem
set_option autoImplicit false
namespace Hierarchy.Upper
noncomputable section
variable {K γ d e R : ℕ}

def scale (d K : ℕ) := ⌊(d:ℝ)^((K:ℝ)⁻¹)⌋₊

theorem scale_bounds (hk : 0 < K) (hd : 4^K ≤ d) :
    4 ≤ scale d K ∧ scale d K ^ K ≤ d ∧ d < (scale d K + 1)^K := by
  let x := (d:ℝ)^((K:ℝ)⁻¹)
  have eq : x^K = d := Real.rpow_inv_natCast_pow (by positivity) hk.ne'
  have h : (4:ℝ)^K ≤ x^K := by rw [eq]; exact_mod_cast hd
  have h4 : 4 ≤ x := le_of_pow_le_pow_left₀ hk.ne' (by unfold x;positivity) h
  have lo := pow_le_pow_left₀ (by positivity) (Nat.floor_le (show 0 ≤ x by linarith)) K
  have hi := pow_lt_pow_left₀ (Nat.lt_floor_add_one x) (show 0 ≤ x by linarith) hk.ne'
  rw [eq] at lo hi
  exact ⟨Nat.le_floor (by norm_num; exact h4),by unfold scale;exact_mod_cast lo,
    by unfold scale;exact_mod_cast hi⟩

theorem power_ratio {a : ℝ} (hk : 0 < K) (hd : 4^K ≤ d)
    (h : (scale d K:ℝ)*e ≤ a*d) :
    (e:ℝ) ≤ (1 + 1/(scale d K:ℝ))*a*(d:ℝ)^(1-1/(K:ℝ)) := by
  have hp : 0 < d := (show 0 < 4^K by positivity).trans_le hd
  have hd' : 0 < (d:ℝ) := by positivity
  have hl : (4:ℝ) ≤ scale d K := by exact_mod_cast (scale_bounds hk hd).1
  have hl' : 0 < (scale d K:ℝ) := by linarith
  have le : (d:ℝ)^((K:ℝ)⁻¹) ≤ scale d K + 1 := (Nat.lt_floor_add_one _).le
  rw [Real.rpow_sub hd',Real.rpow_one,one_div (K:ℝ),← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (e:ℝ))).trans
  field_simp
  linarith only [h]

theorem Profile.sublinear (p : Profile K R γ d e) (hk : 2 ≤ K) (hd : 4^K ≤ d)
    (hr : d ≤ R^K) :
    let l : ℝ := scale d K
    (e:ℝ) ≤ (1+1/l)*((4*K+6)*(l+2)*γ/(l-3))*(d:ℝ)^(1-1/(K:ℝ)) := by
  obtain ⟨hl,lo,_⟩ := scale_bounds (by omega : 0 < K) hd
  have hu : scale d K ≤ R := le_of_pow_le_pow_left₀ (by omega : K ≠ 0)
    (Nat.zero_le _) (lo.trans hr)
  have h := (Nat.cast_le (α := ℝ)).mpr (p.large _ hl hu lo)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 3 ≤ scale d K)] at h
  push_cast at h
  have hl' : (4:ℝ) ≤ scale d K := by exact_mod_cast hl
  dsimp only
  apply power_ratio (by omega) hd
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < (scale d K:ℝ)-3)]
  linarith only [h]

end
end Hierarchy.Upper
