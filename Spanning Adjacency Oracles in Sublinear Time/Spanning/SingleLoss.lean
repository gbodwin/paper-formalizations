import Spanning.SingleLaw

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Bounds CPU Register Finset
variable {A D : Type} [Fintype D] [Nonempty D]

def successValue (g : A → ℚ) (x : Option A) := (x.map g).getD 0
def lostValue (g : A → ℚ) (x : Option A) := (x.map g).getD 1

theorem complement (f : D → ℚ) :
    average (fun x => 1-f x) = 1-average f := by
  have c := average_const (A := D) 1
  simp only [average,sum_sub_distrib,sub_div] at c ⊢
  rw [c]

theorem interval {E : Finset A} (live : E.Nonempty) (draw : D → Option A)
    (δ : ℚ) (law : ∀ f : Option A → ℚ, (∀ x, 0 ≤ f x) → f none = 1 →
      average (fun x => f (draw x)) ≤ (∑ e ∈ E, f (some e))/E.card+δ)
    (g : A → ℚ) (unit : ∀ e, 0 ≤ g e ∧ g e ≤ 1) :
    let p := (∑ e ∈ E, g e)/(E.card:ℚ)
    let q := average (fun x => successValue g (draw x))
    p-δ ≤ q ∧ q ≤ p+δ := by
  intro p q
  constructor
  · have c := law (fun x => 1-successValue g x) (by
      intro x
      cases x with
      | none => exact sub_nonneg.mpr zero_le_one
      | some e => exact sub_nonneg.mpr (unit e).2) (sub_zero _)
    rw [complement (fun x => successValue g (draw x))] at c
    have nz : (E.card:ℚ) ≠ 0 := by exact_mod_cast live.card_pos.ne'
    simp only [successValue,Option.map_some,Option.getD_some,sum_sub_distrib,sum_const,nsmul_eq_mul,
      mul_one,sub_div,div_self nz] at c
    change 1-q ≤ 1-p+δ at c
    linarith
  · apply le_trans _ (law (lostValue g) (by
      intro x
      cases x with
      | none => exact zero_le_one
      | some e => exact (unit e).1) rfl)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro x _
    cases draw x
    · exact zero_le_one
    · exact le_rfl

end Spanning.Memory.Single
