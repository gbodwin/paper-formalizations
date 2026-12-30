import Both
import Failure
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Balanced
variable {n K R i m : ℕ}

/-- Printed size scale, without a radius shift. -/
abbrev Z (n K R : ℕ) := Review36.size n K R

theorem size_eq (hr : 4 ≤ R) : sizeTerm n K (R-4) = Z n K R := by
  rw [sizeTerm,Nat.cast_sub hr,Nat.cast_ofNat,sub_add_cancel]
  rfl

theorem lower (hn : 0 < n) (K R : ℕ) : (n:ℝ) ≤ sizeTerm n K R := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : (n:ℝ) ≤ (n:ℝ)^exponent (K+1) := by
    apply Real.self_le_rpow_of_one_le h1
    have : 1 < (2:ℝ)^(K+1) := one_lt_pow₀ (by norm_num) (by omega)
    unfold exponent
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) (sub_nonneg.mpr this.le))
  have hm : (1:ℝ) ≤ ((R:ℝ)+4)^hPower K :=
    Real.one_le_rpow (by linarith) (by unfold hPower; positivity)
  exact he.trans (le_mul_of_one_le_right (by positivity) hm)

def mass (n K R i : ℕ) := quota n (R-4) (sizeTerm n K (R-4)) i
def q (n K R i : ℕ) := mass n K R i / n
def p (n K R : ℕ) := Promote.schedule n K (R-4)

theorem pos (hn : 0 < n) (K R i : ℕ) : 0 < mass n K R i :=
  qpos hn (by unfold sizeTerm;positivity) _ _

theorem first (hn : 0 < n) (hr : 4 ≤ R) (K : ℕ) :
    q n K R 1 = n / Z n K R := by
  rw [← size_eq hr,q,mass,quota,quota]
  simp only [factor,zero_le,↓reduceIte,Nat.cast_one]
  field_simp

theorem first_ok (hn : 0 < n) (K R : ℕ) : 0 < q n K R 1 ∧ q n K R 1 ≤ 1 := by
  refine ⟨div_pos (pos hn _ _ _) (by positivity),?_⟩
  rw [q,mass,quota,quota]
  simp only [factor,zero_le,↓reduceIte,Nat.cast_one,mul_one]
  have h := lower hn K (R-4)
  have hz : 0 < sizeTerm n K (R-4) := by unfold sizeTerm;positivity
  rw [div_le_one (by positivity),div_le_iff₀ hz,pow_two]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem step (hn : 0 < n) (hr : 4 ≤ R) (K i : ℕ) :
    q n K R (i+1) = q n K R i ^ 2 * q n K R 1 *
      (if i ≤ 1 then 1 else (R:ℝ)^i) := by
  rw [first hn hr,← size_eq hr,q,mass,quota,factor,Nat.sub_add_cancel hr,q,mass]
  split <;> push_cast <;> field_simp

theorem cube (hn : 0 < n) (K R : ℕ) : q n K R 2 = q n K R 1 ^ 3 := by
  rw [q,mass,quota,quota,quota,q,mass,quota,quota]
  simp only [factor,zero_le,le_refl,↓reduceIte,Nat.cast_one,mul_one]
  field_simp

theorem lane_gap (hm : 2 ≤ m) : Lanes.q1 m ^ 3 < Lanes.q2 m := by
  obtain ⟨a,b,c⟩ := Lanes.base hm
  have h : Lanes.D (m^3) ≤ Fintype.card (Lanes.Core (m^3)) := by
    simp only [Lanes.Core,Lanes.Lane,Lanes.S,Lanes.J,Lanes.I,Lanes.A,Fintype.card_prod,Fintype.card_fin]
    unfold Lanes.D Lanes.P
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have u : 8*(Lanes.D (m^3):ℝ) ≤ Lanes.M m := by
    exact_mod_cast (show 8*Lanes.D (m^3) ≤ Lanes.M m by unfold Lanes.M;omega)
  have v : 32*(m:ℝ) < Lanes.D (m^3) := by
    have t := pow_le_pow_left₀ (by norm_num) a 8
    unfold Lanes.D Lanes.P
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right t (by positivity : (0:ℝ) ≤ m),a]
  have hp : (0:ℝ) < Lanes.M m := by linarith
  have hd : (0:ℝ) < Lanes.D (m^3) := by linarith
  rw [Lanes.q2,Lanes.q1,Lanes.promote]
  field_simp
  nlinarith only [pow_le_pow_left₀ (by positivity) u 2,mul_lt_mul_of_pos_left v hd]
end Balanced
end
