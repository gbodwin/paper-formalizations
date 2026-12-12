import OnlineReachabilityPreservers.FullSevenCoverSavings

/-! Average one copy of the direct rule and four copies of the
saving rule. Every incidence costs exactly two units across five rules. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OpenTurn.Choices
open Finset
variable {α K : Type*} [Fintype α] [Fintype K] [DecidableEq α] [DecidableEq K]
    (c : Choices α K)

def direct (σ : Option K → Bool) (t : α) : Prop := t ∈ c.active ∧ c.mark σ t

def economy (σ : Option K → Bool) (t : α) : Prop := c.mark σ t ∧ ¬ (t ∈ c.active ∧ c.save σ t)

open scoped Classical

theorem paid (t : α) :
    (∑ σ : Option K → Bool, ((if c.direct σ t then 1 else 0) +
      4*(if c.economy σ t then 1 else 0) : ℕ)) = 2*Fintype.card (Option K → Bool) := by
  have half : 2*(∑ σ : Option K → Bool, if c.mark σ t then 1 else 0 : ℕ) =
      Fintype.card (Option K → Bool) := one_bit _ _
  by_cases ht : t ∈ c.active
  · have id (σ : Option K → Bool) :
        ((if c.direct σ t then 1 else 0) + 4*(if c.economy σ t then 1 else 0) : ℕ) +
          4*(if c.save σ t then 1 else 0) = 5*(if c.mark σ t then 1 else 0) := by
      by_cases h : c.save σ t
      · simp [direct,economy,h,ht,h.1]
      simp [direct,economy,h,ht]
      split <;> decide
    have eq := sum_congr (s₁ := univ) rfl fun σ _ => id σ
    rw [sum_add_distrib,← mul_sum,← mul_sum] at eq
    have := c.guard_count t ht
    omega
  simp only [direct,economy,ht,false_and,not_false_eq_true,and_true,ite_false,zero_add]
  rw [← mul_sum]
  omega

theorem exists_erasure (U : Finset α) (inside : c.active ⊆ U)
    (targets : ∀ t ∈ c.active, c.dest t ∈ U) :
    ∃ (σ : Option K → Bool) (D : Finset α), 5*D.card ≤ 2*U.card ∧
      ∀ t ∈ c.active, c.mark σ t → t ∈ D ∨ c.dest t ∈ D := by
  by_contra! bad
  have lower (σ : Option K → Bool) :
      2*U.card < (U.filter (c.direct σ)).card + 4*(U.filter (c.economy σ)).card := by
    have one : 2*U.card < 5*(U.filter (c.direct σ)).card := by
      by_contra! small
      obtain ⟨t,ht,m,missing,_⟩ := bad σ _ small
      exact missing (mem_filter.mpr ⟨inside ht,ht,m⟩)
    have two : 2*U.card < 5*(U.filter (c.economy σ)).card := by
      by_contra! small
      obtain ⟨t,ht,m,missing,other⟩ := bad σ _ small
      have saved : c.save σ t := by
        by_contra no
        exact missing (mem_filter.mpr ⟨inside ht,m,fun h => no h.2⟩)
      exact other (mem_filter.mpr ⟨targets t ht,saved.2.1,
        fun h => c.keep_target saved ht h.1 h.2⟩)
    omega
  have h := sum_lt_sum_of_nonempty (univ_nonempty (α := Option K → Bool)) fun σ _ => lower σ
  simp only [card_eq_sum_ones,sum_filter,mul_sum,← sum_add_distrib] at h
  rw [sum_comm (s := univ) (t := U) (f := fun σ t =>
    (if c.direct σ t then 1 else 0) + 4*(if c.economy σ t then 1 else 0))] at h
  simp only [paid,sum_const,card_univ,smul_eq_mul,mul_one] at h
  linarith

end OnlineReachabilityPreservers.OpenTurn.Choices
