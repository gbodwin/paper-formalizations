import OnlineReachabilityPreservers.PeelSelect

/-! Independent rational selection rates can differ at each incidence. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Peel
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {b d : ℕ}

theorem selection_count (a : α → ℕ) (A : α → Finset (Fin b)) (size : ∀ x, (A x).card = a x)
    (s : Finset α) :
    b^s.card * (∑ f : α → Fin b, if ∀ x ∈ s, f x ∈ A x then 1 else 0 : ℕ) =
      (∏ x ∈ s, a x)*Fintype.card (α → Fin b) := by
  let g (x : α) := if x ∈ s then A x else univ
  have eq : (univ.filter fun f : α → Fin b => ∀ x ∈ s, f x ∈ A x) =
      Fintype.piFinset g := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ s <;> simp [g,hi,h]
    intro h i hi
    simpa [g,hi] using h i
  have h : (∏ x, (g x).card) * b^s.card = (∏ x ∈ s, a x)*(∏ _x : α, b) := by
    have extra (w : α → ℕ) : (∏ x ∈ s, w x) = ∏ x : α, if x ∈ s then w x else 1 := by
      rw [← prod_filter]
      simp
    rw [show b^s.card = ∏ x ∈ s, (fun _ => b) x by simp,extra,extra a,
      ← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [g,hi,size]
  rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one,Fintype.card_piFinset,mul_comm,h]
  simp

/-- Clear the denominator b^(d+1) in the expected number of surviving
certificates. If a certificate is larger, the truncated exponent gives
a conservative upper bound. -/
def charge (a : α → ℕ) (b d : ℕ) (C : Finset (Finset α)) :=
  ∑ e ∈ C, b^(d+1-e.card) * ∏ x ∈ e, a x

theorem selection_loss (a : α → ℕ) (A : α → Finset (Fin b)) (size : ∀ x, (A x).card = a x)
    (C : Finset (Finset α)) (pos : 0 < b) (d : ℕ) :
    b^(d+1)*(∑ f : α → Fin b, (C.filter fun e => ∀ x ∈ e, f x ∈ A x).card) ≤
      charge a b d C * Fintype.card (α → Fin b) := by
  unfold charge
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm,mul_sum,sum_mul]
  refine sum_le_sum fun e _ => ?_
  rw [← card_eq_sum_ones,mul_assoc (b^_) (∏ x ∈ e, a x),← selection_count a A size e,
    ← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by omega))

theorem selection_gain (a : α → ℕ) (A : α → Finset (Fin b)) (size : ∀ x, (A x).card = a x)
    (U : Finset α) :
    b*(∑ f : α → Fin b, (U.filter fun x => f x ∈ A x).card) =
      (∑ x ∈ U, a x)*Fintype.card (α → Fin b) := by
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm,mul_sum,sum_mul]
  exact sum_congr rfl fun x _ => by simpa using selection_count a A size {x}

end OnlineReachabilityPreservers.Peel
