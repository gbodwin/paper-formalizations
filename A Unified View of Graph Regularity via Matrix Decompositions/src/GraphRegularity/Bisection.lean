import GraphRegularity.Optimization
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Bisection
open GraphRegularity.Dynamic
abbrev Vertex (n : ℕ) := (Bool × Fin n) × Bool

def mate {n : ℕ} (x : Vertex n) : Vertex n := (x.1,!x.2)

def matching (n : ℕ) : Mat (Vertex n) :=
  fun p => if p.2 = mate p.1 then 1 else 0

def half (n : ℕ) : Finset (Vertex n) :=
  ({true} ×ˢ (univ : Finset (Fin n))) ×ˢ univ

theorem zero_minimum (n : ℕ) :
    (∀ x, matching n (x,x) = 0) ∧
    (∀ p, matching n p.swap = matching n p) ∧
    (∀ p, matching n p = 0 ∨ matching n p = 1) ∧
    (∑ p, matching n p) = 4 * n ∧
    (half n).card = Fintype.card (Vertex n) / 2 ∧
    GraphRegularity.Dynamic.score (matching n) (half n) = 0 ∧
    ∀ S, 0 ≤ GraphRegularity.Dynamic.score (matching n) S := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨x,b⟩
    cases b <;> simp [matching,mate]
  · rintro ⟨⟨x,b⟩,⟨y,c⟩⟩
    cases b <;> cases c <;> simp [matching,mate,eq_comm]
  · intro p
    unfold matching
    split <;> simp
  · rw [Fintype.sum_prod_type]
    simp [matching,Fintype.card_prod,Vertex]
    ring
  · simp [half,Fintype.card_prod,Vertex]
    omega
  · apply sum_eq_zero
    rintro ⟨x,y⟩ _
    by_cases h : y = mate x
    · subst y
      simp [inside,cutOf,half,mate]
    · simp [matching,h]
  · intro S
    apply sum_nonneg
    intro p _
    unfold matching
    split_ifs <;> norm_num

end GraphRegularity.Bisection

