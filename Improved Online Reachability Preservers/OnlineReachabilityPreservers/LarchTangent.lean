import OnlineReachabilityPreservers.LarchIndependent

/-! A supporting line for powers on the nonnegative integers. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Larch
open Finset
variable {V : Type*} [DecidableEq V] {A : Finset V} {F : Finset (Finset V)}

theorem tangent {x : ℝ} (low : 0 ≤ x) (high : x ≤ 1) (d n : ℕ) :
    x ^ d + ((d : ℝ) - n) * (x ^ d * (1 - x)) ≤ x ^ n := by
  have cut : 0 ≤ 1 - x := sub_nonneg.mpr high
  rcases le_total d n with h|h
  · induction n, h using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have a := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one low high hn) cut
      rw [Nat.cast_succ,pow_succ]
      linarith
  suffices ∀ m : ℕ, m ≤ d → x^d + (m : ℝ)*(x^d*(1-x)) ≤ x^(d-m) by
    have k := this (d-n) (by omega)
    rwa [Nat.cast_sub h, Nat.sub_sub_self h] at k
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro h
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one low high
      (show d-(m+1) ≤ d by omega)) cut
    have b := ih (by omega)
    rw [show d-m = d-(m+1)+1 by omega,pow_succ] at b
    rw [Nat.cast_succ]
    linarith

theorem degree_sum (inside : ∀ e ∈ F, e ⊆ A) :
    (∑ v ∈ A, (star F v).card) = ∑ e ∈ F, e.card := by
  calc
    _ = ∑ v ∈ A, ∑ e ∈ F, (if v ∈ e then 1 else 0 : ℕ) := by
      simp only [← sum_filter, sum_const,smul_eq_mul,mul_one,star]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun e m => ?_
      have eq : A.filter (· ∈ e) = e := by
        ext v
        exact mem_filter.trans ⟨And.right,fun h => ⟨inside _ m h,h⟩⟩
      rw [← sum_filter,eq]
      simp

end OnlineReachabilityPreservers.Larch
