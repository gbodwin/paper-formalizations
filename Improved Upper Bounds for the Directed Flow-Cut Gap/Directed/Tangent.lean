import Directed.Trial
noncomputable section
namespace Directed.Adaptive
open Finset
theorem pow_tangent {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (k : ℕ) :
    s^k * (r+k*(r-s)) ≤ r^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : s*(r+(↑(k+1):ℝ)*(r-s)) ≤ (r+k*(r-s))*r := by
      rw [Nat.cast_succ]
      nlinarith [show 0 ≤ ((k:ℝ)+1)*(r-s)^2 by positivity]
    calc
      _ = s^k*(s*(r+(↑(k+1):ℝ)*(r-s))) := by ring
      _ ≤ s^k*((r+k*(r-s))*r) := by gcongr
      _ = (s^k*(r+k*(r-s)))*r := by ring
      _ ≤ _ := by rw [pow_succ r (k+1)]; exact mul_le_mul_of_nonneg_right ih hr

theorem tangent {r s x n : ℝ} {k : ℕ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hn : 0 < n) (hk : (k:ℝ) ≤ n) (he : x-r = n*(r-s)) :
    x*s^k ≤ (x-(k:ℝ)/n*(x-r))*r^k := by
  have h : (k:ℝ)/n*(x-r) = k*(r-s) := by rw [he]; field_simp
  rw [h]
  have h' : 0 ≤ x-k*(r-s) := by
    rcases le_total r s with e | e
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (sub_nonpos.mpr e)).trans hx)
    · linarith only [he,hr,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr e)]
  rcases hr.eq_or_lt with z|pos
  · have h0 : x = 0 := by nlinarith
    rw [h0,zero_mul]
    rw [h0] at h'; exact mul_nonneg h' (by positivity)
  apply le_of_mul_le_mul_right _ pos
  have t : x*r ≤ (x-k*(r-s))*(r+k*(r-s)) := by
    have eq : (x-k*(r-s))*(r+k*(r-s))-x*r = k*(n-k)*(r-s)^2 := by
      rw [show x = r+n*(r-s) by linarith only [he]]; ring
    exact sub_nonneg.mp (eq.symm ▸ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hk)) (sq_nonneg _))
  calc
    _ = s^k*(x*r) := by ring
    _ ≤ s^k*((x-k*(r-s))*(r+k*(r-s))) := mul_le_mul_of_nonneg_left t (by positivity)
    _ = (x-k*(r-s))*(s^k*(r+k*(r-s))) := by ring
    _ ≤ (x-k*(r-s))*r^(k+1) := mul_le_mul_of_nonneg_left (pow_tangent hr hs k) h'
    _ = _ := by ring
end Directed.Adaptive
