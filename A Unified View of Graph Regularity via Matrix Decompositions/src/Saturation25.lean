import GraphRegularity.Appendix
noncomputable section
open Finset
namespace GraphRegularity.Saturation25

theorem scalar {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    a*b ≤ min a b ∧ (a*b = min a b ↔ (a=0 ∨ a=1) ∨ (b=0 ∨ b=1)) := by
  constructor
  · exact le_min (mul_le_of_le_one_right ha.1 hb.2) (mul_le_of_le_one_left hb.1 ha.2)
  constructor
  · intro h
    rcases le_total a b with h'|h'
    · rw [min_eq_left h'] at h
      rcases mul_eq_zero.mp (show a*(b-1)=0 by linarith) with e|e
      · exact .inl (.inl e)
      · exact .inr (.inr (by linarith))
    · rw [min_eq_right h'] at h
      rcases mul_eq_zero.mp (show (a-1)*b=0 by linarith) with e|e
      · exact .inl (.inr (by linarith))
      · exact .inr (.inl e)
  · rintro ((rfl|rfl)|(rfl|rfl)) <;> simp [ha.1,ha.2,hb.1,hb.2]

variable {V : Type} [Fintype V] {d s t : V → ℝ}
def binary (f : V → ℝ) := ∀ i, f i = 0 ∨ f i = 1

theorem criterion (hd : ∀ i, 0 < d i) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    let mass := (∑ i, d i*s i) * (∑ j, d j*t j)
    let saturated := ∑ p : V × V, d p.1 * d p.2 * min (s p.1) (t p.2)
    mass ≤ saturated ∧ (mass = saturated ↔ binary s ∨ binary t) := by
  intro mass saturated
  have he : mass = ∑ p : V × V, d p.1 * d p.2 * (s p.1 * t p.2) := by
    simp only [mass,Fintype.sum_prod_type,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have hl (p : V × V) (_ : p ∈ univ) :
      d p.1*d p.2*(s p.1*t p.2) ≤ d p.1*d p.2*min (s p.1) (t p.2) :=
    mul_le_mul_of_nonneg_left (scalar (hs _) (ht _)).1 (mul_pos (hd _) (hd _)).le
  rw [he]
  refine ⟨sum_le_sum hl,?_⟩
  unfold saturated
  rw [sum_eq_sum_iff_of_le hl]
  constructor
  · intro h
    by_cases hb : binary s
    · exact .inl hb
    unfold binary at hb
    push Not at hb
    obtain ⟨i,hi,hi'⟩ := hb
    refine .inr (fun j => ?_)
    exact ((scalar (hs i) (ht j)).2.mp
      (mul_left_cancel₀ (mul_pos (hd i) (hd j)).ne' (h (i,j) (mem_univ _)))).resolve_left
        (not_or.mpr ⟨hi,hi'⟩)
  · intro h p _
    exact congrArg (fun w => d p.1*d p.2*w) ((scalar (hs _) (ht _)).2.mpr
      (h.imp (fun g => g p.1) (fun g => g p.2)))
end GraphRegularity.Saturation25
