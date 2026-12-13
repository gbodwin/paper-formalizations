import OnlineReachabilityPreservers.FrozenDegreeClipping
import OnlineReachabilityPreservers.WindowPairMaximum

/-! A local ceiling for the two entrance ranks. High multiplicity at a
small number of vertices need not enlarge every partition. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowRange
open Finset Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p k D : ℕ} {rows : Family n p}

def ceiling (p M : ℕ) := min p (6 + 2*p^2 / M)

/-- Discard at most half the mass by clipping the degrees.
The explicit ceiling below uses the second moment at half cutoff three. -/
theorem clip (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (three : 3 ≤ k) (pos : 0 < mass rows) :
    ∃ part : Family n p, (∀ i, (part i).Sublist (rows i)) ∧ mass rows ≤ 2 * mass part ∧
      ∀ v, (occurrences (fun i => (part i).toFinset) v).card ≤ ceiling p (mass rows) := by
  let M := mass rows
  let D := 6 + 2*p^2 / M
  let d (v) := (occurrences (fun i => (rows i).toFinset) v).card
  let part := clipListDegrees rows D
  obtain ⟨bound,exactSum⟩ := clipListDegrees_counts rows D ss
  have cost : D * (∑ v, (d v-D)) ≤ p*p-p + 2*M := by
    rw [mul_sum]
    refine (sum_le_sum (fun v _ => ?_)).trans (listDegree_square_sub_sum_le_halfThree rows ss free three)
    change D * (d v-D) ≤ d v*d v-d v
    by_cases hi : D ≤ d v
    · have h : 1 ≤ D := by unfold D; exact le_trans (by decide : 1 ≤ 6) (Nat.le_add_right ..)
      have le := Nat.mul_le_mul hi (Nat.sub_le_sub_left h (d v))
      rw [Nat.mul_sub _ _ 1, mul_one] at le
      exact le
    rw [Nat.sub_eq_zero_of_le (by omega : d v ≤ D),mul_zero]
    exact Nat.zero_le _
  have paid : 2*(p*p-p + 2*M) ≤ D*M := by
    have lo := Nat.lt_mul_div_succ (2*p^2) pos
    rw [mul_comm (mass rows),add_mul,one_mul,pow_two] at lo
    change 2*(p*p-p+2*M) ≤ (6 + 2*p^2/M)*M
    rw [add_mul,pow_two]
    unfold M
    omega
  have small : 2 * (∑ v, (d v-D)) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (by unfold D; exact le_trans (by decide : 1 ≤ 6) (Nat.le_add_right ..) : 0 < D)
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ cost).trans paid
  refine ⟨part,clipListDegrees_sublist rows D,?_,fun v => le_min ?_ ?_⟩
  · change mass part + (∑ v, (d v-D)) = M at exactSum
    change M ≤ 2 * mass part
    omega
  · simpa only [Fintype.card_fin] using card_le_univ (occurrences (fun i => (part i).toFinset) v)
  exact (bound v).trans_le (min_le_left ..)

end OnlineReachabilityPreservers.WindowRange
