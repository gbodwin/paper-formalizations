import OnlineReachabilityPreservers.LarchDebit

/-! At least one deletion pays its way when an isolated vertex can be put back. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Larch
open Finset
variable {V : Type*} [DecidableEq V] {A : Finset V} {F : Finset (Finset V)}

noncomputable def value (A : Finset V) (F : Finset (Finset V)) := ∑ v ∈ A, score (star F v)

theorem sum_swap (A : Finset V) (f : V → V → ℝ) :
    (∑ v ∈ A, ∑ x ∈ A.erase v, f v x) = ∑ x ∈ A, ∑ v ∈ A.erase x, f v x := by
  have eq (x : V) : A.erase x = A.filter (· ≠ x) := by ext; simp [and_comm]
  simp only [eq,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [ne_comm]

theorem gain (inside : ∀ e ∈ F, e ⊆ A) (ne : A.Nonempty) :
    ∃ x ∈ A, value A F ≤ value (A.erase x) (avoid F x) +
      (if star F x = ∅ then 1 else 0) := by
  have h := sum_le_sum fun v m => row_sum inside (v := v) m
  rw [← mul_sum, sum_add_distrib, sum_swap A (fun v x => score (star (avoid F x) v)),
    ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const] at h
  by_contra! bad
  exact h.not_gt (sum_lt_sum_of_nonempty ne bad)

end OnlineReachabilityPreservers.Larch
