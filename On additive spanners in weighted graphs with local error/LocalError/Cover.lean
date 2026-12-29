import LocalError.Graph
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace LocalError
open Finset
variable {V I : Type} [DecidableEq V]

private theorem cover_aux (A : I → Finset V) (P : Finset I) (d p k : ℕ)
    (fuel : d * P.card ≤ k * p) :
    ∃ (R : Finset V) (Q : Finset I), R.card ≤ k ∧ Q ⊆ P ∧
      (∀ z ∈ P, z ∉ Q → ∃ v ∈ R, v ∈ A z) ∧
      ∀ v, d * (Q.filter fun z => v ∈ A z).card ≤ p := by
  induction k generalizing P with
  | zero =>
    refine ⟨∅,P,by simp,Subset.rfl,by simp,fun v => ?_⟩
    exact (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans
      (fuel.trans (by simp))
  | succ k ih =>
    by_cases h : ∀ v, d * (P.filter fun z => v ∈ A z).card ≤ p
    · exact ⟨∅,P,by simp,Subset.rfl,by simp,h⟩
    obtain ⟨v,hv⟩ := not_forall.mp h
    let S := P.filter (fun z => v ∉ A z)
    have f : d * S.card ≤ k * p := by
      have e := card_filter_add_card_filter_not (s := P) (fun z => v ∈ A z)
      rw [← e,Nat.mul_add,Nat.succ_mul] at fuel
      unfold S
      omega
    obtain ⟨R,Q,hr,hq,hc,hb⟩ := ih S f
    refine ⟨insert v R,Q,(card_insert_le _ _).trans (Nat.succ_le_succ hr),
      hq.trans (filter_subset _ _),?_,hb⟩
    intro z hz hne
    by_cases hx : v ∈ A z
    · exact ⟨v,mem_insert_self _ _,hx⟩
    obtain ⟨u,hu,ha⟩ := hc z (mem_filter.mpr ⟨hz,hx⟩) hne
    exact ⟨u,mem_insert_of_mem hu,ha⟩

/-- Greedily select a vertex hitting more than p/d outstanding sets
until none exists. The residual incidence count is at most n*p/d. -/
theorem cover [Fintype V] (A : I → Finset V) (P : Finset I) (d : ℕ) :
    ∃ (R : Finset V) (Q : Finset I), R.card ≤ d ∧ Q ⊆ P ∧
      (∀ z ∈ P, z ∉ Q → ∃ v ∈ R, v ∈ A z) ∧
      d * (∑ z ∈ Q, (A z).card) ≤ Fintype.card V * P.card := by
  obtain ⟨R,Q,hr,hq,hc,hb⟩ := cover_aux A P d P.card d le_rfl
  refine ⟨R,Q,hr,hq,hc,?_⟩
  have h := sum_le_sum (s := univ) (fun v _ => hb v)
  rw [← mul_sum] at h
  have eq : (∑ v, (Q.filter fun z => v ∈ A z).card) = ∑ z ∈ Q, (A z).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← card_filter]
    simp
  rw [eq] at h
  simpa using h
end LocalError
