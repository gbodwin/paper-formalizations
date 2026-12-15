import OnlineReachabilityPreservers.PineExtraction

/-! Average charges over an arbitrary nonempty part of each forbidden support. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Pine
open Finset
noncomputable section
variable {V J : Type} [DecidableEq V] [Fintype J]
variable {U S : Finset V} {F : Finset (Finset V)} {t : J → Finset V}
variable {w : J → ℝ} {x : V → ℝ}


def part (e D s : Finset V) : ℝ :=
  if s ⊆ e then ((D ∩ s).card:ℝ) / D.card else 0

theorem sum_load (e D : Finset V) (t : J → Finset V) (w : J → ℝ) :
    ∑ v ∈ D, loadAt t w e v = ∑ j, w j * (if t j ⊆ e then ((D ∩ t j).card:ℝ) else 0) := by
  unfold loadAt
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : t j ⊆ e
  · have eq : D.filter (· ∈ t j) = D ∩ t j := by ext; simp
    simp only [h,true_and,↓reduceIte,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_comm]
  simp [h]

theorem pivot {e D : Finset V} (ne : D.Nonempty)
    (good : 1 ≤ ∑ j, w j * part e D (t j)) :
    ∃ v ∈ D, 1 ≤ loadAt t w e v := by
  have base : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have eq : (∑ j, w j * part e D (t j))*D.card = ∑ v ∈ D, loadAt t w e v := by
    rw [sum_mul,sum_load]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc,part]
    split <;> simp [base.ne']
  by_contra! small
  have lt := sum_lt_sum_of_nonempty ne small
  have lo := (mul_le_mul_of_nonneg_right good base.le).trans_eq eq
  simp at lo lt
  exact lt.not_ge lo

end
end OnlineReachabilityPreservers.Pine
