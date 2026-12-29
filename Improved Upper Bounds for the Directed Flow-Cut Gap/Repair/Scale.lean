import Repair.All
noncomputable section
namespace Directed.Pace
open Finset Adaptive Fair Ties Maker Witness
variable {n D : ℕ} {A L ρ : ℝ}

theorem scale (ha : 1 ≤ A) (hl : 1 ≤ L) (hn : L ≤ n) (hd : n ≤ 2^D)
    (big : (n:ℝ)*(32*A)^3 < L^3) (hp : 0 < ρ) :
    ∃ F h r, Settings n h r D (1/L) (A*(1/L)) ρ F ∧
      F^2 * L^3 ≤ (96*A*(D+1:ℝ)*ρ)^2 * (32*A)^5 * n^3 := by
  have ap := zero_lt_one.trans_le ha
  have lp := zero_lt_one.trans_le hl
  have np := lp.trans_le hn
  obtain ⟨h,hh,hhn,h3,hdim,hsm,hL⟩ := dimensions ha hl hn big
  obtain ⟨r,hr,hrh,hb,bal⟩ := balance hh hhn h3
  let J := 96*A*(D+1:ℝ)*ρ
  let F := J*n*L/(h*r:ℝ)
  have j : 0 < J := by unfold J; positivity
  have f : 0 < F := by unfold F; positivity
  refine ⟨F,h,r,⟨by positivity,hp,f,hsm,hL,hd,hh,hhn.trans hd,hr,hrh,hb,?_⟩,?_⟩
  · unfold F J; field_simp
  have a : L^5 ≤ (32*A)^5 * n * (h*r:ℝ)^2 := by
    calc
      _ ≤ (32*A*h)^5 := by gcongr
      _ = (32*A)^5 * (h:ℝ)^2 * h^3 := by ring
      _ ≤ (32*A)^5 * (h:ℝ)^2 * (n*r^2) := by gcongr
      _ = _ := by ring
  change F^2*L^3 ≤ J^2 * (32*A)^5 * n^3
  unfold F
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = J^2*n^2*L^5 := by ring
    _ ≤ J^2*n^2*((32*A)^5*n*(h*r:ℝ)^2) := by gcongr
    _ = _ := by ring
end Directed.Pace
