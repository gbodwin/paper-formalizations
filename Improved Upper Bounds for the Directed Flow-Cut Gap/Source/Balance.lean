import Source.Active
noncomputable section
namespace Directed.Source
open Witness
variable {n D h c : ℕ} {L σ A r v : ℝ}

theorem rounded (lo : 1 ≤ L) (hi : L ≤ (n:ℝ)) (big : (n:ℝ) ≤ L^3) :
    ∃ σ : ℝ, 1 ≤ σ ∧ σ ≤ L ∧ L^3 ≤ n*σ^2 ∧ n*σ^2 ≤ 32*L^3 := by
  have lp : 0 < L := by linarith
  have x := Nat.le_ceil L
  have y : (⌈L⌉₊:ℝ) ≤ 2*L := by linarith [Nat.ceil_lt_add_one lp.le]
  obtain ⟨k,p,_,u,a⟩ := Witness.balance (Nat.ceil_pos.mpr lp) (Nat.ceil_le.mpr hi)
    (big.trans (pow_le_pow_left₀ lp.le x 3))
  have q : (1:ℝ) ≤ k := by exact_mod_cast p
  refine ⟨min L k,le_min lo q,min_le_left ..,?_,?_⟩
  · rcases le_total L (k:ℝ) with l|l
    · rw [min_eq_left l,pow_succ']; exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    rw [min_eq_right l]; exact (pow_le_pow_left₀ lp.le x 3).trans a
  calc
    _ ≤ (n:ℝ)*k^2 := by gcongr; exact min_le_right ..
    _ ≤ 4*(2*L)^3 := u.trans (by gcongr)
    _ = _ := by ring

theorem dense (hp : 0 < (h:ℝ)) (r1 : 1 ≤ r) (d : L ≤ r*h) (lp : 0<L)
    (v0 : 0 ≤ v)
    (a : (c:ℝ)*(σ/(r^2*L)) ≤ 8*h*(D+1:ℝ)*v) :
    (c:ℝ)*σ ≤ 256*(h:ℝ)^2*r^4*(D+2:ℝ)*v := by
  have rp : 0 < r := by linarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at a
  calc
    _ ≤ _ := a
    _ ≤ 8*h*(D+2:ℝ)*v*(r^2*(r*h)) := by gcongr; linarith
    _ = 8*(h:ℝ)^2*r^3*(D+2:ℝ)*v := by ring
    _ ≤ _ := by gcongr <;> norm_num

theorem sparse (hp : 0 < (h:ℝ)) (rp : 0 < r) (d : L ≤ r*h) (lp : 0<L) (sp : 0<σ)
    (v0 : 0 ≤ v) (u : (n:ℝ)*σ^2 ≤ 32*L^3) {τ : ℝ}
    (g : 1/(2*r) ≤ h*(1/L)-τ) (b : 1/L+2*τ ≤ 2*σ/L)
    (a : (c:ℝ)*(1/L)*h*(h*(1/L)-τ) ≤ 2*n*(1/L+2*τ)*(D+2:ℝ)*v) :
    (c:ℝ)*σ ≤ 256*(h:ℝ)^2*r^4*(D+2:ℝ)*v := by
  have eq : (c:ℝ)*(1/L)*h*(1/(2*r)) ≤ 2*n*(2*σ/L)*(D+2:ℝ)*v :=
    le_trans (by gcongr) (a.trans (by gcongr))
  have bound : (c:ℝ)*h ≤ 8*n*σ*r*(D+2:ℝ)*v := by
    field_simp at eq
    linarith
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (c:ℝ)*h*σ := by ring
    _ ≤ 8*n*σ*r*(D+2:ℝ)*v*σ := by gcongr
    _ = 8*((n:ℝ)*σ^2)*r*(D+2:ℝ)*v := by ring
    _ ≤ 8*(32*(r*h)^3)*r*(D+2:ℝ)*v := by
      have k := u.trans (show 32*L^3 ≤ 32*(r*h)^3 by gcongr)
      gcongr
    _ = _ := by ring
end Directed.Source
