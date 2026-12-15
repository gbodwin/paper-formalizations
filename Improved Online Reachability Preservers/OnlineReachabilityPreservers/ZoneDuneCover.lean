import OnlineReachabilityPreservers.ZoneDuneMiss

/-! The first reserve pays for its own rows and all uncovered incidences. Vertices near the end of a row are charged to the tails. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}

variable {α β : Type*} [Fintype α] [DecidableEq α]

theorem average {γ : Type*} [Fintype γ] [Nonempty γ] (cost : γ → ℕ) {cap : ℕ}
    (pay : (∑ f, cost f) ≤ cap * Fintype.card γ) : ∃ f, cost f ≤ cap := by
  by_contra! high
  have lt : (∑ _ : γ, cap) < ∑ f, cost f :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => high i)
  exact (not_lt_of_ge pay) (by simpa [mul_comm] using lt)

theorem cover (H : Finset β) (weight : α → ℕ) (degree : β → ℕ)
    (U : β → Finset α) :
    ∃ f : α → Fin 5,
      25 * ((∑ i, if f i = 0 then weight i else 0) +
        ∑ y ∈ H, if ∀ i ∈ U y, f i ≠ 0 then degree y else 0) ≤
      5 * (∑ i, weight i) + 41 * H.card +
        25 * (∑ y ∈ H, (degree y - (U y).card)) := by
  let N := Fintype.card (α → Fin 5)
  let cost (f : α → Fin 5) := ∑ i, if f i = 0 then weight i else 0
  let fee (f : α → Fin 5) (y) := if ∀ i ∈ U y, f i ≠ 0 then degree y else 0
  have a : 5 * ∑ f, cost f = (∑ i, weight i) * N := reserved (by decide) weight
  have b (y) (_ : y ∈ H) :
      25 * ∑ f, fee f y ≤ 41 * N + 25 * (degree y - (U y).card) * N := by
    have piece (f : α → Fin 5) (_ : f ∈ univ) :
        fee f y ≤ (U y).card * (if ∀ i ∈ U y, f i ≠ 0 then 1 else 0) +
          (degree y - (U y).card) := by
      unfold fee
      split <;> simp; omega
    refine (Nat.mul_le_mul_left 25 (sum_le_sum piece)).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,mul_add,
      ← mul_assoc]
    exact Nat.add_le_add (missed_five _) (le_of_eq (by unfold N;ring))
  apply average (γ := α → Fin 5)
  change (∑ f, 25 * (cost f + ∑ y ∈ H, fee f y)) ≤ _ * N
  rw [← mul_sum,sum_add_distrib,mul_add,show 25 = 5 * 5 by rfl,
    mul_assoc 5 5,a,sum_comm (s := univ) (t := H),mul_sum]
  refine (Nat.add_le_add_left (sum_le_sum b) _).trans_eq ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_mul,← mul_sum]
  ring

end OnlineReachabilityPreservers.Detour.Dune
