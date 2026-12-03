import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Replace integer frequencies on a small support by a uniform multiset.
Rounding the quotas down preserves each event up to the common factor two. -/
namespace DirectedFlowCutGap.FloorFrequencyFamily

open scoped BigOperators

variable {A : Type*} [LinearOrder A]

def quota (supportSize period count : Nat) : Nat := (2*supportSize*count)/period

def family (support : Finset A) (period : Nat) (frequency : A → Nat) : List A :=
  support.sort.flatMap fun a => List.replicate (quota support.card period (frequency a)) a

private theorem sum_sorted (support : Finset A) (f : A → Nat) :
    (support.sort.map f).sum = ∑ a ∈ support, f a := by
  have eqSorted : (↑(support.sort.map f) : Multiset Nat) = support.val.map f := by
    rw [← Multiset.map_coe,Finset.sort_eq]
  exact congrArg Multiset.sum eqSorted

theorem length_family (support : Finset A) (period : Nat) (frequency : A → Nat) :
    (family support period frequency).length =
      ∑ a ∈ support, quota support.card period (frequency a) := by
  simp only [family,List.length_flatMap,List.length_replicate]
  exact sum_sorted _ _

theorem member_support {support : Finset A} {period : Nat} {frequency : A → Nat} {a : A}
    (member : a ∈ family support period frequency) : a ∈ support := by
  obtain ⟨b,hb,ha⟩ := List.mem_flatMap.mp member
  have same := (List.mem_replicate.mp ha).2
  exact (Finset.mem_sort (· ≤ ·)).mp (by simpa [same] using hb)

theorem count_family (support : Finset A) (period : Nat) (frequency : A → Nat) (event : A → Bool) :
    (family support period frequency).countP event =
      ∑ a ∈ support.filter (fun a => event a = true), quota support.card period (frequency a) := by
  simp only [family,List.countP_flatMap,List.countP_replicate,Function.comp_def]
  rw [Finset.sum_filter]
  exact sum_sorted _ _

omit [LinearOrder A] in
private theorem quotas_upper (support : Finset A) {period K : Nat}
    (frequency : A → Nat) :
    period*(∑ a ∈ support, (K*frequency a)/period) ≤ K*(∑ a ∈ support, frequency a) := by
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun a _ => by
    rw [Nat.mul_comm period]
    exact Nat.div_mul_le_self (K*frequency a) period)

omit [LinearOrder A] in
private theorem quotas_lower (support : Finset A) {period K : Nat}
    (frequency : A → Nat) (periodPositive : 0 < period) :
    K*(∑ a ∈ support, frequency a) ≤
      period*((∑ a ∈ support, (K*frequency a)/period)+support.card) := by
  have sum := Finset.sum_le_sum (s := support) (f := fun a => K*frequency a)
    (g := fun a => period*((K*frequency a)/period+1)) (fun a _ => by
    rw [Nat.mul_comm period]
    exact ((Nat.div_lt_iff_lt_mul periodPositive).mp (Nat.lt_succ_self _)).le)
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib] at sum
  simpa only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] using sum

theorem horizon (support : Finset A) {period : Nat} (frequency : A → Nat)
    (periodPositive : 0 < period) (normal : (∑ a ∈ support, frequency a) = period) :
    support.card ≤ (family support period frequency).length ∧
      (family support period frequency).length ≤ 2*support.card := by
  rw [length_family]
  let K := 2*support.card
  have upper := quotas_upper support (period := period) (K := K) frequency
  have lower := quotas_lower support (K := K) frequency periodPositive
  rw [normal,Nat.mul_comm K period] at upper lower
  have up := Nat.le_of_mul_le_mul_left upper periodPositive
  have lo := Nat.le_of_mul_le_mul_left lower periodPositive
  unfold quota
  dsimp only [K] at up lo
  omega

theorem event_bound (support : Finset A) {period : Nat} (frequency : A → Nat)
    (periodPositive : 0 < period) (normal : (∑ a ∈ support, frequency a) = period)
    (event : A → Bool) :
    period*(family support period frequency).countP event ≤
      2*(family support period frequency).length*
        (∑ a ∈ support.filter (fun a => event a = true), frequency a) := by
  rw [count_family]
  exact (quotas_upper (support.filter fun a => event a = true) (period := period) (K := 2*support.card)
    frequency).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (horizon support frequency periodPositive normal).1))

end DirectedFlowCutGap.FloorFrequencyFamily
