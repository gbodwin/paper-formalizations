import Unlayered.InnerEstimates
namespace Unlayered.Pairwise.Param
open Grid
noncomputable section
variable (P : Param)

def outerF (a : P.Idx) : Functional P.directions (P.vecO a) :=
  ⟨1, 2*P.index a, P.exposes a⟩

def B (a : P.Idx) := (len P.hi a : ℝ) + ((P.m : ℝ)+1)
def advance (a b : P.Idx) := P.B a * (P.outerF a).score (P.vecO b)

theorem t_small : 2*(P.t : ℝ) ≤ P.m := by
  have hh : 2 ≤ 1073741824*P.c^2 := by
    have h₁ := Nat.pow_pos (n := 2) P.cp
    omega
  exact_mod_cast Nat.mul_le_mul_right P.t hh

theorem size_B (a : P.Idx) :
    (P.L : ℝ)+P.m+1 ≤ P.B a ∧ P.B a ≤ 2*(P.L : ℝ) := by
  have ht : 1 ≤ (P.t : ℝ) := by exact_mod_cast P.pos
  have hm : 16*(P.m : ℝ) ≤ P.L := by
    exact_mod_cast Nat.mul_le_mul_right P.m P.large
  unfold B
  constructor <;> linarith [P.amount a,P.t_small]

theorem denominator (a : P.Idx) :
    (P.outerF a).form (P.vecO a) = (P.A : ℤ) + (P.index a : ℤ)^2 := by
  simp only [outerF, Functional.form, vecO]
  ring

theorem loss (a b : P.Idx) :
    (P.outerF a).form (P.vecO a) - (P.outerF a).form (P.vecO b) =
    ((P.index a : ℤ) - P.index b)^2 := by
  simp only [outerF,Functional.form,vecO]
  ring

theorem max_loss (a b : P.Idx) :
    16*(P.c : ℤ) * ((P.outerF a).form (P.vecO a) - (P.outerF a).form (P.vecO b))
      ≤ (P.outerF a).form (P.vecO a) := by
  rw [P.loss, P.denominator]
  have ha : (P.index a : ℤ) < P.J := by exact_mod_cast P.index_lt a
  have hb : (P.index b : ℤ) < P.J := by exact_mod_cast P.index_lt b
  have hs : ((P.index a : ℤ)-P.index b)^2 ≤ (P.J : ℤ)^2 := by
    linarith only [mul_nonneg (show 0 ≤ (P.J : ℤ)-((P.index a : ℤ)-P.index b) by omega)
      (show 0 ≤ (P.J : ℤ)+((P.index a : ℤ)-P.index b) by omega)]
  have he : (P.A : ℤ) = 16*(P.c : ℤ)*P.J^2 := by simp [A]
  rw [he]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans
    (le_add_of_nonneg_right (sq_nonneg _))

theorem min_loss {a b : P.Idx} (he : a.2 ≠ b.2) :
    (P.outerF a).form (P.vecO a) ≤ 68*(P.c : ℤ)^3 *
      ((P.outerF a).form (P.vecO a) - (P.outerF a).form (P.vecO b)) := by
  rw [P.loss,P.denominator]
  have hs : (P.β : ℤ)^2 ≤ ((P.index a : ℤ)-P.index b)^2 := by
    rcases P.separate he with h|h
    · rw [←neg_sq ((P.index a : ℤ)-P.index b)]
      exact pow_le_pow_left₀ (by positivity) (by omega) 2
    · exact pow_le_pow_left₀ (by positivity) (by omega) 2
  have ht : (P.index a : ℤ)^2 ≤ (P.J : ℤ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (P.index_lt a).le) 2
  have hj : (P.J : ℤ) = 2*(P.c : ℤ)*P.β := by simp [J]
  have ha : (P.A : ℤ) = 16*(P.c : ℤ)*P.J^2 := by simp [A]
  have hc : (P.J : ℤ)^2 ≤ (P.c : ℤ)*P.J^2 :=
    le_mul_of_one_le_left (by positivity) (by have := P.cp; omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 68*(P.c : ℤ)^3))
  have hh : 68*(P.c : ℤ)^3*P.β^2 = 17*(P.c : ℤ)*P.J^2 := by rw [hj]; ring
  linarith only [hh,ha,hc,ht]

theorem advance_lower (a b : P.Idx) : P.B a - P.m ≤ P.advance a b := by
  let D := ((P.outerF a).form (P.vecO a) : ℝ)
  let E := ((P.outerF a).form (P.vecO b) : ℝ)
  have hd : 0 < D := (P.outerF a).pos
  have hm : 16*(P.c : ℝ)*(D-E) ≤ D := by unfold D E; exact_mod_cast P.max_loss a b
  have he : 0 ≤ D-E := by
    unfold D E
    rw [← Int.cast_sub,P.loss]
    rw [Int.cast_pow]; exact sq_nonneg _
  have h₁ := mul_le_mul_of_nonneg_right (P.size_B a).2 he
  have h₂ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg P.m)
  have hL : (P.L : ℝ) = (P.c : ℝ) * P.m := by simp [L]
  rw [hL] at h₁
  change _ ≤ P.B a * (E / D)
  rw [← mul_div_assoc,le_div_iff₀ hd]
  linarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg P.m) hd.le]

theorem advance_upper {a b : P.Idx} (h : a.2 ≠ b.2) :
    P.advance a b ≤ P.B a - 4*P.t := by
  let D := ((P.outerF a).form (P.vecO a) : ℝ)
  let E := ((P.outerF a).form (P.vecO b) : ℝ)
  have hd : 0 < D := (P.outerF a).pos
  have hm : D ≤ 68*(P.c : ℝ)^3*(D-E) := by unfold D E; exact_mod_cast P.min_loss h
  have he : 0 ≤ D-E := by
    unfold D E
    rw [← Int.cast_sub,P.loss]
    rw [Int.cast_pow]; exact sq_nonneg _
  have hl : (P.L : ℝ) ≤ P.B a := by linarith [(P.size_B a).1,Nat.cast_nonneg (α := ℝ) P.m]
  have h₁ := mul_le_mul_of_nonneg_right hl he
  have h₂ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg P.t)
  have hL : (P.L : ℝ) = 1073741824*(P.c : ℝ)^3*P.t := by exact_mod_cast P.L_eq
  rw [hL] at h₁
  change P.B a * (E / D) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ hd]
  linarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg P.t) hd.le]

theorem same {a b : P.Idx} (h : a.2 = b.2) : P.cost a b = len P.hi a := by
  have he : len P.hi a = len P.hi b := (InnerGrid.translate P.hi P.divides a b h).1
  unfold cost
  rw [← he,← h,(P.innerF a).one,mul_one]

theorem compare_forward (a b : P.Idx) :
    P.advance a b + P.t ≤ P.cost a b + ((P.m : ℝ)+1) ∨
    (len P.hi a : ℝ) ≤ P.cost a b := by
  by_cases h : a.2 = b.2
  · exact .inr (P.same h).ge
  left
  have hh := P.advance_upper h
  unfold B at hh
  linarith [(P.cost_bounds a b).1,(P.amount a).2,Nat.cast_nonneg (α := ℝ) P.t]

theorem compare_backward (a b : P.Idx) :
    P.cost a b + P.t ≤ P.advance a b + ((P.m : ℝ)+1) := by
  linarith only [P.advance_lower a b,(P.size_B a).1,(P.cost_bounds a b).2,P.t_small]

end
end Unlayered.Pairwise.Param
