import OnlineReachabilityPreservers.Bridges

/-! A counting lemma for a proposed lift of the rank obstruction.
At an auxiliary label, use a signed cost for each comparison. A main
comparison has positive cost on the two labels it crosses at each level.
An auxiliary comparison has negative cost only on its own label. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip
open Finset

variable {I : Type*}

/-- Conditions on a set of distinct comparisons indexed by their rows.
The charge of a comparison on row i at an auxiliary label a is cost a i.
The distinguished comparison on r is the river. -/
structure Balance (s : Finset I) (r : I) (cost : I → I → ℤ)
    (aux : I → Prop) (right : I → Bool) : Prop where
  apart : r ∉ s
  total : ∀ a, (∑ i ∈ s, cost a i) = cost a r
  off : ∀ a i, a ≠ i → 0 ≤ cost a i
  neg : aux r → cost r r < 0
  roles : ∀ a i, 0 < cost a i → aux a ∧ ¬ aux i
  same : ∀ a i, 0 < cost a r → cost a r = cost a i → r = i
  two : ∀ a i j, 0 < cost a i → 0 < cost a j → cost a r < cost a i + cost a j
  partner : ∀ a i, 0 < cost a i → ∃ b, 0 < cost b i ∧ right a ≠ right b ∧
    ∀ j, 0 < cost a j → 0 < cost b j → i = j
  covered : ¬ aux r → ∃ a, 0 < cost a r

namespace Balance
variable {s : Finset I} {r : I} {cost : I → I → ℤ} {aux : I → Prop}
    {right : I → Bool} (h : Balance s r cost aux right) {a i : I}

include h

theorem main : ¬ aux r := by
  intro e
  apply (h.neg e).not_ge
  rw [← h.total]
  exact sum_nonneg fun i hi => h.off r i (fun eq => h.apart (eq ▸ hi : r ∈ s))

theorem witness (pos : 0 < cost a r) : ∃ i ∈ s, 0 < cost a i := by
  by_contra! no
  exact pos.not_ge ((h.total a).symm.trans_le (sum_nonpos no))

theorem paid (hi : i ∈ s) (hit : 0 < cost a i) : a ∈ s := by
  classical
  by_contra missing
  have good (j) (hj : j ∈ s) := h.off a j (fun e => missing (e ▸ hj : a ∈ s))
  have one := single_le_sum good hi
  rw [h.total] at one
  have pos := hit.trans_le one
  by_cases ex : ∃ j ∈ s, j ≠ i ∧ 0 < cost a j
  · obtain ⟨j,hj,ne,pos'⟩ := ex
    have sub : ({j,i} : Finset I) ⊆ s := insert_subset hj (singleton_subset_iff.mpr hi)
    have bound := sum_le_sum_of_subset_of_nonneg (f := cost a) sub
      (fun j hj _ => good j hj)
    rw [sum_pair ne,h.total] at bound
    exact (h.two a j i pos' hit).not_ge bound
  push Not at ex
  have eq := sum_eq_single_of_mem i hi fun j hj ne =>
    le_antisymm (ex j hj ne) (good j hj)
  rw [h.total] at eq
  exact h.apart (h.same a i pos eq ▸ hi : r ∈ s)

end Balance
end OnlineReachabilityPreservers.WindowStrip
