import BodwinFlics.IncidenceSampling
/-! §2.4. Finite double counting. A bound for each edge yields a single
choice of all the endpoints retaining at least half the heavy edges. -/

namespace BodwinFlics
open Finset

theorem geometric_count (a : ℕ → ℕ) (M j n : ℕ)
    (h : ∀ i, i < n → 4^(j+i+1) * a (j+i) ≤ M) :
    2 * 4^j * (∑ i ∈ range n, a (j+i)) ≤ M := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have h₀ := h 0 (Nat.zero_lt_succ n)
    simp only [add_zero,pow_succ] at h₀
    have h₁ := ih (j+1) (by
      intro i hi
      rw [show j+1+i = j+(i+1) by omega]
      exact h (i+1) (by omega))
    rw [pow_succ] at h₁
    rw [sum_range_succ', add_zero]
    rw [show (∑ i ∈ range n, a (j+(i+1))) = ∑ i ∈ range n, a (j+1+i) by
      exact sum_congr rfl (fun i _ => congrArg a (by omega))]
    linarith only [h₀,h₁, Nat.zero_le M]

theorem at_most_half {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (n : ℕ)
    (events : ℕ → Finset Ω)
    (h : ∀ i, i < n → 4^(i+1) * (events i).card ≤ Fintype.card Ω) :
    2 * ((range n).biUnion events).card ≤ Fintype.card Ω := by
  have hh := geometric_count (fun i => (events i).card) (Fintype.card Ω) 0 n
    (by simpa using h)
  simp only [zero_add,pow_zero,mul_one] at hh
  exact (Nat.mul_le_mul_left 2 card_biUnion_le).trans hh

variable {E Ω : Type*} [Fintype E] [Fintype Ω]

def deleted (bad : E → Finset Ω) [DecidableEq Ω] (ω : Ω) : Finset E :=
  univ.filter (fun e => ω ∈ bad e)

theorem deleted_sum [DecidableEq Ω] (bad : E → Finset Ω) :
    ∑ ω, (deleted bad ω).card = ∑ e, (bad e).card := by
  simp only [deleted,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter]
  simp

theorem some_good_assignment [Nonempty Ω] [DecidableEq Ω] (bad : E → Finset Ω)
    (h : ∀ e, 2 * (bad e).card ≤ Fintype.card Ω) :
    ∃ ω, 2 * (deleted bad ω).card ≤ Fintype.card E := by
  by_contra! hn
  have hlo := sum_lt_sum_of_nonempty univ_nonempty (fun ω _ => hn ω)
  have hhi := sum_le_sum (s := univ) (fun e _ => h e)
  rw [← mul_sum, deleted_sum] at hlo
  rw [← mul_sum] at hhi
  have hlt := hlo.trans_le hhi
  simp [Nat.mul_comm] at hlt

theorem survivors [Nonempty Ω] [DecidableEq Ω] [DecidableEq E]
    (n : ℕ) (bad : E → ℕ → Finset Ω)
    (h : ∀ e i, i < n → 4^(i+1) * (bad e i).card ≤ Fintype.card Ω) :
    ∃ ω, Fintype.card E ≤ 2 * (univ \ deleted (fun e => (range n).biUnion (bad e)) ω).card := by
  obtain ⟨ω,hω⟩ := some_good_assignment _ (fun e => at_most_half n (bad e) (h e))
  refine ⟨ω,?_⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  omega

end BodwinFlics
