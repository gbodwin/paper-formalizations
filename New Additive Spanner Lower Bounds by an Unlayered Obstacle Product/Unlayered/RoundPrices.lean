import Unlayered.RoundInner
namespace Unlayered.Round.Setup
open Unlayered.Pairwise Annulus Grid Finset
open scoped Classical
noncomputable section
variable {P : Param} (R : Setup P)

def outerF (a : P.Idx) : Functional R.directions (R.vecO a) :=
  ⟨(R.vecO a).1,(R.vecO a).2,R.family.support R.scale.large (address a)⟩
def B (a : P.Idx) := (len P.hi a : ℝ) + 4*P.m
def advance (a b : P.Idx) := B a * (R.outerF a).score (R.vecO b)

include R in
theorem size_B (a : P.Idx) :
    (P.L : ℝ)+4*P.m ≤ B a ∧ B a ≤ 2*(P.L : ℝ) := by
  have hl : 16*(P.m : ℝ) ≤ P.L := by exact_mod_cast Nat.mul_le_mul_right P.m P.large
  have ha := R.amount a
  unfold B
  constructor <;> linarith [R.small]

theorem max_loss (a b : P.Idx) :
    16*(P.c : ℤ) * ((R.outerF a).form (R.vecO a) - (R.outerF a).form (R.vecO b))
      ≤ (R.outerF a).form (R.vecO a) := by
  have h := near_loss (by exact_mod_cast R.many : 10000 ≤ (P.c : ℝ))
    R.scale.large (by exact_mod_cast R.wide) (R.family.fits (address a))
    (R.family.fits (address b)) (R.family.narrow _ _)
  simp only [Outer.sq,pow_two] at h
  exact_mod_cast h

theorem min_loss {a b : P.Idx} (he : a.2 ≠ b.2) :
    (R.outerF a).form (R.vecO a) ≤ 32*(P.c : ℤ)^20 *
      ((R.outerF a).form (R.vecO a) - (R.outerF a).form (R.vecO b)) := by
  have h := stripe_loss R.scale (by exact_mod_cast R.wide) R.family
    (address a) (address b) (P.stripe.injective.ne he)
  simp only [Outer.sq,pow_two] at h
  exact h

theorem advance_lower (a b : P.Idx) : B a - P.m ≤ R.advance a b := by
  let D := ((R.outerF a).form (R.vecO a) : ℝ)
  let E := ((R.outerF a).form (R.vecO b) : ℝ)
  have hd : 0 < D := (R.outerF a).pos
  have hm : 16*(P.c : ℝ)*(D-E) ≤ D := by unfold D E; exact_mod_cast R.max_loss a b
  have he : 0 ≤ D-E := by
    unfold D E
    exact sub_nonneg.mpr (Int.cast_le.mpr (((R.outerF a).support.2 _ (mem_image_of_mem _ (mem_univ (address b)))).2.1))
  have h₁ := mul_le_mul_of_nonneg_right (R.size_B a).2 he
  have h₂ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg P.m)
  have hL : (P.L : ℝ) = (P.c : ℝ) * P.m := by simp [Param.L]
  rw [hL] at h₁
  change _ ≤ B a * (E / D)
  rw [← mul_div_assoc,le_div_iff₀ hd]
  linarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg P.m) hd.le]

theorem advance_upper {a b : P.Idx} (h : a.2 ≠ b.2) :
    R.advance a b ≤ B a - 4*R.d := by
  let D := ((R.outerF a).form (R.vecO a) : ℝ)
  let E := ((R.outerF a).form (R.vecO b) : ℝ)
  have hd : 0 < D := (R.outerF a).pos
  have hm : D ≤ 32*(P.c : ℝ)^20*(D-E) := by unfold D E; exact_mod_cast R.min_loss h
  have he : 0 ≤ D-E := by
    unfold D E
    exact sub_nonneg.mpr (Int.cast_le.mpr (((R.outerF a).support.2 _ (mem_image_of_mem _ (mem_univ (address b)))).2.1))
  have hl : (P.L : ℝ) ≤ B a := by linarith [(R.size_B a).1,Nat.cast_nonneg (α := ℝ) P.m]
  have h₁ := mul_le_mul_of_nonneg_right hl he
  have h₂ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg R.d)
  have hL : (P.L : ℝ) = 1073741824*(P.c : ℝ)^20*R.d := by exact_mod_cast R.L
  rw [hL] at h₁
  change B a * (E / D) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ hd]
  linarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg R.d) hd.le]

theorem compare_forward (a b : P.Idx) :
    R.advance a b + R.d ≤ P.cost a b + (4*(P.m : ℝ)) ∨
    (len P.hi a : ℝ) ≤ P.cost a b := by
  by_cases h : a.2 = b.2
  · exact .inr (P.same h).ge
  left
  have hh := R.advance_upper h
  unfold B at hh
  linarith [(R.cost_bounds a b).1,(R.amount a).2,Nat.cast_nonneg (α := ℝ) R.d]

theorem compare_backward (a b : P.Idx) :
    P.cost a b + R.d ≤ R.advance a b + (4*(P.m : ℝ)) := by
  linarith only [R.advance_lower a b,(R.size_B a).1,(R.cost_bounds a b).2,R.small]

end
end Unlayered.Round.Setup
