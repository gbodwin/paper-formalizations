import Unlayered.Mesh
import Unlayered.OuterEstimates
namespace Unlayered.Pairwise.Mesh
open scoped Classical
open Grid Chain Finset
noncomputable section
variable {P : Param} (M : Mesh P)

def outerF (a : P.Idx) : Functional M.directions (M.vecO a) :=
  ⟨D M.n, S M.n (P.index a), M.exposes a⟩
def advance (a b : P.Idx) := P.B a * (M.outerF a).score (M.vecO b)

theorem max_loss (a b : P.Idx) :
    16*(P.c : ℤ) * ((M.outerF a).form (M.vecO a) - (M.outerF a).form (M.vecO b))
      ≤ (M.outerF a).form (M.vecO a) := by
  change 16*(P.c : ℤ) * (M.level a a - M.level a b) ≤ M.level a a
  have ha : (M.A : ℤ) = 512*(P.c : ℤ)*P.J*M.n := by simp [A]
  have hd : 0 ≤ D M.n := by unfold D; positivity
  have h₁ := (M.extent a a).1
  have h₂ := sub_le_sub (M.extent a a).2 (M.extent a b).1
  rw [ha] at h₁
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 16*(P.c : ℤ) by positivity)
  have hc := mul_le_mul_of_nonneg_right (show 1 ≤ (P.c : ℤ) by have := P.cp; omega)
    (show 0 ≤ D M.n * P.J * M.n by positivity)
  linarith only [h₁,h₃,hc,show 0 ≤ D M.n * P.J * M.n by positivity]

theorem min_loss {a b : P.Idx} (he : a.2 ≠ b.2) :
    (M.outerF a).form (M.vecO a) ≤ 4194304*(P.c : ℤ)^3 *
      ((M.outerF a).form (M.vecO a) - (M.outerF a).form (M.vecO b)) := by
  change M.level a a ≤ 4194304*(P.c : ℤ)^3 * (M.level a a-M.level a b)
  have hs : (P.β : ℤ)^2 ≤ ((P.index a : ℤ)-P.index b)^2 := by
    rcases P.separate he with h|h
    · rw [←neg_sq ((P.index a : ℤ)-P.index b)]
      exact pow_le_pow_left₀ (by positivity) (by omega) 2
    · exact pow_le_pow_left₀ (by positivity) (by omega) 2
  have h₁ := (mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg M.n)).trans (M.loss a b)
  have h₂ : M.level a a ≤ D M.n * (2*(M.A : ℤ)) := by
    apply (M.extent a a).2.trans
    apply mul_le_mul_of_nonneg_left _ (by unfold D; positivity)
    linarith only [M.lower_A,show 0 ≤ (P.J : ℤ)*M.n by positivity]
  have ha : (M.A : ℤ) = 512*(P.c : ℤ)*P.J*M.n := by simp [A]
  have hj : (P.J : ℤ) = 2*(P.c : ℤ)*P.β := by simp [Param.J]
  have hn : (M.n : ℤ)^2 ≤ 32*(P.J : ℤ) := by exact_mod_cast M.hi
  have h₃ := mul_le_mul_of_nonneg_right hn (show 0 ≤ (P.c : ℤ)*P.J*M.n by positivity)
  rw [ha,D] at h₂
  have h₄ : (P.c : ℤ)*P.J^2*M.n = 4*(P.c : ℤ)^3*P.β^2*M.n := by rw [hj];ring
  linarith only [h₂,h₃,h₄,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (P.c : ℤ)^3 by positivity)]

theorem advance_lower (a b : P.Idx) : P.B a - P.m ≤ M.advance a b := by
  let D := ((M.outerF a).form (M.vecO a) : ℝ)
  let E := ((M.outerF a).form (M.vecO b) : ℝ)
  have hd : 0 < D := (M.outerF a).pos
  have hm : 16*(P.c : ℝ)*(D-E) ≤ D := by unfold D E; exact_mod_cast M.max_loss a b
  have he : 0 ≤ D-E := by
    unfold D E
    exact sub_nonneg.mpr (Int.cast_le.mpr (((M.outerF a).support.2 _ (mem_image_of_mem _ (mem_univ b))).2.1))
  have h₁ := mul_le_mul_of_nonneg_right (P.size_B a).2 he
  have h₂ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg P.m)
  have hL : (P.L : ℝ) = (P.c : ℝ) * P.m := by simp [Param.L]
  rw [hL] at h₁
  change _ ≤ P.B a * (E / D)
  rw [← mul_div_assoc,le_div_iff₀ hd]
  linarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg P.m) hd.le]

theorem advance_upper {a b : P.Idx} (h : a.2 ≠ b.2) :
    M.advance a b ≤ P.B a - 4*P.t := by
  let D := ((M.outerF a).form (M.vecO a) : ℝ)
  let E := ((M.outerF a).form (M.vecO b) : ℝ)
  have hd : 0 < D := (M.outerF a).pos
  have hm : D ≤ 4194304*(P.c : ℝ)^3*(D-E) := by unfold D E; exact_mod_cast M.min_loss h
  have he : 0 ≤ D-E := by
    unfold D E
    exact sub_nonneg.mpr (Int.cast_le.mpr (((M.outerF a).support.2 _ (mem_image_of_mem _ (mem_univ b))).2.1))
  have hl : (P.L : ℝ) ≤ P.B a := by linarith [(P.size_B a).1,Nat.cast_nonneg (α := ℝ) P.m]
  have h₁ := mul_le_mul_of_nonneg_right hl he
  have h₂ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg P.t)
  have hL : (P.L : ℝ) = 1073741824*(P.c : ℝ)^3*P.t := by exact_mod_cast P.L_eq
  rw [hL] at h₁
  change P.B a * (E / D) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ hd]
  linarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg P.t) hd.le]

theorem compare_forward (a b : P.Idx) :
    M.advance a b + P.t ≤ P.cost a b + ((P.m : ℝ)+1) ∨
    (len P.hi a : ℝ) ≤ P.cost a b := by
  by_cases h : a.2 = b.2
  · exact .inr (P.same h).ge
  left
  have hh := M.advance_upper h
  unfold Param.B at hh
  linarith [(P.cost_bounds a b).1,(P.amount a).2,Nat.cast_nonneg (α := ℝ) P.t]

theorem compare_backward (a b : P.Idx) :
    P.cost a b + P.t ≤ M.advance a b + ((P.m : ℝ)+1) := by
  linarith only [M.advance_lower a b,(P.size_B a).1,(P.cost_bounds a b).2,P.t_small]

end
end Unlayered.Pairwise.Mesh
