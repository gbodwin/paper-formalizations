import Unlayered.RadiusProjection
namespace Unlayered.Round.Setup
open Unlayered.Pairwise Annulus Grid Inner
noncomputable section
variable {P : Param} (R : Setup P)

def unit (a : P.Idx) := Accounting.unitLength (B a) (length (R.vecO a))

theorem projection_eq (a b : P.Idx) :
    R.unit a * Accounting.projection (realPoint (R.vecO a)) (realPoint (R.vecO b)) =
      R.advance a b := by
  have he : ((R.outerF a).form (R.vecO a) : ℝ) = length (R.vecO a)^2 := by
    rw [← square]
    simp only [Outer.sq,pow_two];rfl
  rw [unit,Accounting.unitLength,Accounting.projection,span,advance,Functional.score,he]
  simp only [Functional.form,outerF,realPoint]
  push_cast
  ring

theorem radius_inner : 2*(P.c : ℤ)^2+2*P.c ≤ (P.r : ℤ) := by
  rw [Param.r,Nat.cast_pow]
  exact radius (by have := P.large;omega)

theorem length_upper (a : P.Idx) :
    (len P.hi a : ℝ) ≤ (P.w : ℝ)/(P.r-P.c : ℝ) := by
  have hr := radius_inner (P := P)
  have hp : (P.c : ℤ) < P.r := by linarith [sq_nonneg (P.c : ℤ),P.cp]
  rw [le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hp))]
  have hx := P.displacement a
  rw [P.components] at hx
  have hu : (P.L : ℤ)*P.r ≤ P.w := by unfold Param.w;push_cast;omega
  exact_mod_cast canonical_length (P.valid a) (Int.natCast_nonneg (len P.hi a)) (hx.le.trans hu)

/-- Proposition 7, with xI = w, rO = T³ and z = 4m. -/
theorem proposition7 (a : P.Idx) :
    R.unit a ≤ ((P.w : ℝ)/(P.r-P.c : ℝ) + 4*P.m) / ((R.T : ℝ)^3-1/R.T) := by
  have ht := R.scale.large
  have ht' : 0 < (R.T : ℝ) := by linarith
  have hp : 0 < (R.T : ℝ)^3-1/R.T := by
    have : 1/(R.T : ℝ) ≤ 1 := by rw [div_le_iff₀ ht'];linarith
    linarith [pow_le_pow_left₀ (by norm_num) ht 3]
  have hu := add_le_add_left (length_upper a) (4*(P.m : ℝ))
  exact div_le_div₀ ((show 0 ≤ B a by unfold B;positivity).trans hu) hu hp
    (R.family.fits (address a)).inner

theorem unit_scale (a : P.Idx) :
    R.unit a * ((R.T : ℝ)*P.c^110) ≤ 1 := by
  have hh := half R.scale.large (R.family.fits (address a))
  have hp : 0 < length (R.vecO a) := length_pos R.scale.large (R.family.fits (address a))
  rw [unit,Accounting.unitLength,div_mul_eq_mul_div,div_le_iff₀ hp,one_mul]
  refine (mul_le_mul_of_nonneg_right (R.size_B a).2 (by positivity)).trans ?_
  have hs : 2*P.L*(R.T*P.c^110)*2 ≤ R.T^3 := by
    rw [R.L,d,T]
    linarith only [Nat.zero_le (P.c^195*R.s^3)]
  have hr : 2*(P.L : ℝ)*(R.T*P.c^110)*2 ≤ (R.T : ℝ)^3 := by exact_mod_cast hs
  change (R.T : ℝ)^3 ≤ 2*length (R.vecO a) at hh
  linarith only [hr,hh]
end
end Unlayered.Round.Setup
