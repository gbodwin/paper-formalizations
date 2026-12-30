import Hierarchy.SharpDistance
set_option autoImplicit false
namespace Hierarchy.Upper
open Peel
noncomputable section
variable {V : Type} {G S : SimpleGraph V} {K R d e : ℕ}

def radius (R : ℕ) := 2*R+6

def sharpTarget (K R d : ℕ) : ℝ :=
  d + coefficient K d * (if d ≤ R^K then (d:ℝ)^(1-1/(K:ℝ)) else (d:ℝ)/R)

theorem beyond (hr : 4 ≤ R) (hd : radius R ^ K ≤ d)
    (h : radius R*(radius R-3)*e ≤ 4*K*(radius R+2)*(d+radius R^K)) :
    R * e ≤ 4*K*d := by
  have rp : 0 < radius R*(radius R-3) := by unfold radius; exact Nat.mul_pos (by omega) (by omega)
  have a : 2*R*(radius R+2) ≤ radius R*(radius R-3) := by
    unfold radius
    rw [show 2*R+6-3 = 2*R+3 by omega]
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ rp
  linarith only [Nat.mul_le_mul_left R h,
    Nat.mul_le_mul_left (R*(4*K*(radius R+2))) hd, Nat.mul_le_mul_right (4*K*d) a]

theorem Sharp.extended (h : Sharp G S K (radius R)) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    Preserves G S (sharpTarget K R) := by
  refine ⟨h.original.1,?_⟩
  intro x y q
  refine ⟨(h.original.2 x y q).1,?_⟩
  let d := G.dist x y
  have r : 0 < (R:ℝ) := by positivity
  unfold sharpTarget
  by_cases l : d ≤ R^K
  · rw [ite_eq_left l]
    exact h.power x y q (l.trans (Nat.pow_le_pow_left (by unfold radius;omega) _))
  rw [ite_eq_right l]
  have hd : 4^K ≤ d := (Nat.pow_le_pow_left hr K).trans (le_of_not_ge l)
  have a := major hk hd
  rcases le_total d (radius R^K) with t|t
  · have b : (R:ℝ) ≤ root K d := by
      apply le_of_pow_le_pow_left₀ (show K ≠ 0 by omega) (by unfold root; positivity)
      rw [(bounds hk hd).2]
      exact_mod_cast (le_of_not_ge l)
    have dp : (0:ℝ) < d := by
      exact_mod_cast (show 0 < d from (show 0 < 4^K by positivity).trans_le hd)
    apply (h.power x y q t).trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ ((show (0:ℝ) ≤ 4*K by positivity).trans a)
    rw [Real.rpow_sub dp,Real.rpow_one,one_div]
    exact div_le_div_of_nonneg_left dp.le r b
  let e := S.dist x y - d
  have v : (R:ℝ)*e ≤ 4*K*(d:ℝ) := by exact_mod_cast beyond hr t (h.affine x y q)
  have u : (e:ℝ) ≤ 4*K*((d:ℝ)/R) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀' r).mpr v
  have b : (S.dist x y:ℝ) ≤ d+(e:ℝ) := by
    exact_mod_cast (show S.dist x y ≤ d+e by unfold e; omega)
  exact b.trans (add_le_add_right (u.trans (mul_le_mul_of_nonneg_right a (by positivity))) _)

theorem radius_size (hk : 2 ≤ K) (R n : ℕ) :
    sizeTerm n K (radius R) ≤ 3 * sizeTerm n K R := by
  have hh : 0 ≤ hPower K := by unfold hPower; positivity
  have le : ((radius R:ℕ):ℝ)+4 ≤ 3*((R:ℝ)+4) := by unfold radius; push_cast; linarith
  have h := Real.rpow_le_rpow (by positivity) le hh
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h
  have t : (3:ℝ)^hPower K ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (show hPower K ≤ 1 by linarith [h_lt (by omega : 1 ≤ K)])
  unfold sizeTerm
  rw [mul_left_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right t (by positivity))) (by positivity)
end
end Hierarchy.Upper
