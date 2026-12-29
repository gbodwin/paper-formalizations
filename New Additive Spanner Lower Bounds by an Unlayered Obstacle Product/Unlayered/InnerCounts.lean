import Unlayered.AngleGrid
import Unlayered.Scales
namespace Unlayered.InnerGrid
open Grid Annulus Inner
noncomputable section

def cone (c : ℕ) := Real.arctan (2/(c : ℝ)^100)

theorem lemma5 {c : ℕ} (hc : 2 ≤ c) :
    (W c).card = c ∧ Base.Strong (W c : Set Vec) ∧
    0 ≤ cone c ∧ cone c ≤ Real.pi/4 ∧ Real.tan (cone c) = 2/(c : ℝ)^100 ∧
    ∀ v ∈ W c, (c : ℤ)^102 - c ≤ v.1 ∧ (c : ℤ)^102 ≤ 2*v.1 ∧
      v.1 ≤ (c : ℤ)^102 ∧ 0 ≤ v.2 ∧ v.2 ≤ (c : ℤ)^2 ∧ 0 ≤ angle v ∧ angle v ≤ cone c := by
  have hc' : 2 ≤ (c : ℤ) := by exact_mod_cast hc
  have hr : 2*(c : ℤ) ≤ (c : ℤ)^102 := by linarith [radius hc',sq_nonneg (c : ℤ)]
  have hp : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  refine ⟨card c,?_,Real.arctan_nonneg.mpr (by positivity),?_,Real.tan_arctan _,?_⟩
  · rw [exact_set]
    apply Base.strong_of_exposed
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨_,_,Base.innerExposes hr hj⟩
  · rw [cone,← Real.arctan_one,Real.arctan_le_arctan_iff,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hc.trans (by simpa using Nat.pow_le_pow_right (show 0 < c by omega) (by decide : 1 ≤ 100))
  · intro v hv
    change v ∈ (W c : Set Vec) at hv
    rw [exact_set] at hv
    obtain ⟨i,hi,rfl⟩ := hv
    obtain ⟨hx,hx'⟩ := X_bounds hi hr
    obtain ⟨hy,hy'⟩ := Y_bounds hi
    have hxpos : 0 < (X ((c : ℤ)^102) c i : ℝ) := by
      exact_mod_cast (show 0 < X ((c : ℤ)^102) c i by omega)
    refine ⟨by simp only [X];have := hi.1;omega,hx,hx',hy,hy',?_,?_⟩
    · exact Real.arctan_nonneg.mpr (div_nonneg (by exact_mod_cast hy) hxpos.le)
    · rw [angle,cone,Real.arctan_le_arctan_iff]
      unfold Annulus.slope
      rw [div_le_div_iff₀ hxpos (by positivity)]
      have hh := mul_le_mul_of_nonneg_right hy' (show 0 ≤ (c : ℤ)^100 by positivity)
      rw [← pow_add] at hh
      exact_mod_cast hh.trans hx

end
end Unlayered.InnerGrid

namespace Unlayered.Pairwise.Param
open Grid
variable (P : Param)

theorem lemma6_pairs : 4*(pairs P.hi).card^2 = P.c^106*(P.w*P.h) := by
  have hp : 4*(pairs P.hi).card = P.c^103*P.h := by
    rw [pair_count,InnerGrid.card]
    calc
      _ = 2*(P.r/2)*(2*(P.h/2))*P.c := by ring
      _ = _ := by rw [Nat.mul_div_cancel' P.re,Nat.mul_div_cancel' P.he,r];ring
  linarith only [congrArg (· ^ 2) hp,congrArg (fun u => P.c^106*P.h*u) P.aspect]

theorem lemma6_edges :
    let e := (edges (graph P.w P.h P.r (InnerGrid.W P.c))).card
    P.w*P.h*P.c ≤ 18*e ∧ 2*e ≤ P.w*P.h*P.c := by
  have hr : 2 ≤ P.r := by have := Nat.mul_div_cancel' P.re;have := P.rp;omega
  have hh : 2 ≤ P.h := by have := Nat.mul_div_cancel' P.he;have := P.hp;omega
  simpa only [InnerGrid.card] using edge_bounds P.hi hr hh
end Unlayered.Pairwise.Param
