import OptimalInner.Stripes

namespace OptimalInner.Stripe
open OptimalInner.Outer

variable {c h a r : ℤ}

theorem radius_pos (hc : 0 < c) (hh : 0 < h) : 4 ≤ radius c h := by
  have hc' : 1 ≤ c^3 := one_le_pow₀ (show 1 ≤ c by omega)
  unfold radius
  nlinarith

theorem path_bounds (hc : 0 < c) (hh : 0 < h)
    (er : r = radius c h) (ha : 8*r ≤ a) :
    a^2*r^2*(c*(h+1)^2) ≤ 1024*((family a r (labels c h)).card : ℤ) ∧
    ((family a r (labels c h)).card : ℤ) ≤ a^2*r^2*(c*(h+1)^2) := by
  have hr : 4 ≤ r := er.symm ▸ radius_pos hc hh
  have hd : Valid r (labels c h) := er.symm ▸ valid hc hh
  obtain ⟨lo,up⟩ := family_bounds (by omega) ha hd
  have ap : 0 ≤ a := by omega
  have rr : 16 ≤ r^2 := by nlinarith
  have b : a ≤ 8*((a/4).toNat : ℤ) := by omega
  have v : r^2 ≤ 16*((r^2/8).toNat : ℤ) := by omega
  have t : ((r^2/8).toNat : ℤ) ≤ r^2 := by omega
  have lo' := Int.ofNat_le.mpr lo
  have up' := Int.ofNat_le.mpr up
  simp only [Nat.cast_mul,Int.toNat_of_nonneg ap,(counts hc hh).2] at lo' up'
  have cp : 0 ≤ c*(h+1)^2 := mul_nonneg hc.le (sq_nonneg _)
  constructor
  · have h₁ := mul_le_mul b (mul_le_mul b v (sq_nonneg _) (ap.trans b))
      (mul_nonneg ap (sq_nonneg _)) (ap.trans b)
    linarith only [lo',mul_le_mul_of_nonneg_right h₁ cp]
  · have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t ap) ap
    linarith only [up',mul_le_mul_of_nonneg_right h₁ cp]

theorem edge_bounds (hc : 0 < c) (hh : 0 < h)
    (er : r = radius c h) (ha : 8*r ≤ a) :
    a^3*r*(c*(h+1)) ≤ 8192*((undirected a r (labels c h)).card : ℤ) ∧
    ((undirected a r (labels c h)).card : ℤ) ≤ 2*a^3*r*(c*(h+1)) := by
  have hr : 4 ≤ r := by rw [er]; exact radius_pos hc hh
  have rp : 0 < r := by omega
  have ap : 0 ≤ a := by omega
  have hd : Valid r (labels c h) := by rw [er]; exact valid hc hh
  rw [count_undirected rp ha hd]
  have lo := Int.ofNat_le.mpr (lower rp ha hd (stripeCode hc hh))
  have up := Int.ofNat_le.mpr (upper rp ha hd (alpha c h))
  have cv : ((cols h).card : ℤ) = h+1 := by rw [cols,Int.card_Icc]; omega
  simp only [Nat.cast_mul,cv] at lo
  simp only [Nat.cast_mul,vertices_exact hr ha,(counts hc hh).1] at up
  refine ⟨?_,up⟩
  have h₁ := mul_le_mul_of_nonneg_right (path_bounds hc hh er ha).1 ap
  have h₂ := mul_le_mul_of_nonneg_left (floor_steps hr ha)
    (Int.natCast_nonneg (family a r (labels c h)).card)
  have h₃ := mul_le_mul_of_nonneg_left lo rp.le
  apply le_of_mul_le_mul_right _ (mul_pos rp (show 0 < h+1 by omega))
  linarith only [h₁,h₂,h₃]

/-- All constants uniform in the stripe count. The right-hand sides
use the width parameter h with r = 16 c³ h. -/
theorem theorem_6_6 (hc : 0 < c) (hh : 0 < h)
    (er : r = radius c h) (ha : 8*r ≤ a) :
    Realization a r (labels c h) ∧
    ((vertices a r).card : ℤ) = 2*a^3*r ∧
    (a^3*r^2 ≤ 131072*c^2*((undirected a r (labels c h)).card : ℤ) ∧
     c^2*((undirected a r (labels c h)).card : ℤ) ≤ a^3*r^2) ∧
    (a^2*r^4 ≤ 262144*c^5*((family a r (labels c h)).card : ℤ) ∧
     c^5*((family a r (labels c h)).card : ℤ) ≤ a^2*r^4) := by
  have hr : 4 ≤ r := by rw [er]; exact radius_pos hc hh
  have hd : Valid r (labels c h) := by rw [er]; exact valid hc hh
  have rp : 0 < r := by omega
  have ap : 0 ≤ a := by omega
  refine ⟨realize rp ha hd,vertices_exact hr ha,?_,?_⟩
  · obtain ⟨l,u⟩ := edge_bounds hc hh er ha
    have he : r = 16*c^3*h := er
    have hp := mul_nonneg (pow_nonneg ap 3) rp.le
    have h₁ : r ≤ 16*c^3*(h+1) := by linarith [pow_pos hc 3]
    have h₂ : 2*c^3*(h+1) ≤ r := by
      have := mul_le_mul_of_nonneg_left (show 1 ≤ h by omega) (pow_nonneg hc.le 3)
      linarith [pow_pos hc 3]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left l (sq_nonneg c)]
    · linarith only [mul_le_mul_of_nonneg_left h₂ hp,mul_le_mul_of_nonneg_left u (sq_nonneg c)]
  · obtain ⟨l,u⟩ := path_bounds hc hh er ha
    have he : r = 16*c^3*h := er
    have hp := mul_nonneg (sq_nonneg a) (sq_nonneg r)
    have h₁ : r ≤ 16*c^3*(h+1) := by linarith [pow_pos hc 3]
    have h₂ : c^3*(h+1) ≤ r := by
      have := mul_le_mul_of_nonneg_left (show 1 ≤ h by omega) (pow_nonneg hc.le 3)
      linarith [pow_pos hc 3]
    have h₃ := pow_le_pow_left₀ rp.le h₁ 2
    have h₄ := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hc.le 3) (show 0 ≤ h+1 by omega)) h₂ 2
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h₃ hp,mul_le_mul_of_nonneg_left l (pow_nonneg hc.le 5)]
    · linarith only [mul_le_mul_of_nonneg_left h₄ hp,mul_le_mul_of_nonneg_left u (pow_nonneg hc.le 5)]

end OptimalInner.Stripe
