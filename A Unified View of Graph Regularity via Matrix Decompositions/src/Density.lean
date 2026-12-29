import Band
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace GraphRegularity.Cube
variable {k : ℕ} {t : ℝ}

theorem band_poly (x y : V k) :
    15 * (t * dot x y) - (t * dot x y)^2 - 36 ≤ 24 * band k t (x,y) := by
  simp only [band]
  split
  · linarith only [sq_nonneg (t * dot x y - 15/2)]
  next h =>
    rcases not_and_or.mp h with l|r
    · nlinarith only [l,sq_nonneg (t * dot x y - 3)]
    · nlinarith only [r,sq_nonneg (t * dot x y - 12)]

theorem band_degree (he : (k:ℝ)*t^2 = 4) (ht : 0 ≤ t) (hu : t ≤ 1) (x : V k) :
    N k ≤ 36 * Real.exp 4 * degree (band k t) x := by
  have hn := npos k
  have hm : N k ≤ 6 * ∑ y, noise k t (x,y) * band k t (x,y) := by
    have h := sum_le_sum (s := univ) fun y _ =>
      mul_le_mul_of_nonneg_left (band_poly (t := t) x y) (noise_nn ht hu (x,y))
    simp only [mul_sub,mul_left_comm (noise k t _) (15:ℝ),
      mul_left_comm (noise k t _) (24:ℝ),sum_sub_distrib,← mul_sum,← sum_mul,
      moment1 he,noise_deg] at h
    linarith only [h,moment2 he x]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun y => noise k t (x,y)) (fun y => band k t (x,y))
  have hs (y) : band k t (x,y)^2 = band k t (x,y) := by
    rcases band01 (t := t) (x,y) with e|e <;> simp [e]
  simp only [hs,noise_sq] at cs
  have h0 := pow_le_pow_left₀ (show 0 ≤ t^2 + 1 by positivity) (Real.add_one_le_exp (t^2)) k
  rw [← Real.exp_nat_mul,he,add_comm] at h0
  have hp : 0 ≤ degree (band k t) x :=
    sum_nonneg fun y _ => (bandGraph k t).nonneg (x,y)
  apply le_of_mul_le_mul_left _ hn
  unfold degree at *
  linarith only [cs,pow_le_pow_left₀ hn.le hm 2,
    mul_le_mul_of_nonneg_right h0 (mul_nonneg hn.le hp)]

theorem band_dense (he : (k:ℝ)*t^2 = 4) (ht : 0 ≤ t) (hu : t ≤ 1) :
    N k ^ 2 ≤ 36 * Real.exp 4 * total (band k t) := by
  have h := sum_le_sum (s := univ) fun x _ => band_degree he ht hu x
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  rw [sq,total,Fintype.sum_prod_type]
  exact h

theorem band_pseudo (hd : N k^2 ≤ 36 * Real.exp 4 * total (band k t)) (s : ℕ) :
    Pseudo (band k t) (fun _ => 1) s (12 * Real.exp 2 * (total (band k t) / 2)) := by
  have ht : 0 ≤ total (band k t) := sum_nonneg fun p _ => (bandGraph k t).nonneg p
  have hs (p) : band k t p^2 = band k t p := by
    rcases band01 (t := t) p with e|e <;> simp [e]
  apply pseudo_of_frobenius _ (fun _ => zero_lt_one)
  rw [show mass (fun _ : V k => (1:ℝ)) = N k by simp [mass,N]]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,frobenius _ (fun _ => zero_lt_one)]
  simp only [one_mul,div_one,hs]
  rw [mul_pow,mul_pow,sq (Real.exp 2),← Real.exp_add,show (2:ℝ)+2=4 by norm_num]
  exact (mul_le_mul_of_nonneg_right hd ht).trans_eq (by unfold total; ring)

end GraphRegularity.Cube
