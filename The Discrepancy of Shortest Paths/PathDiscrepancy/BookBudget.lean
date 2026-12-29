import PathDiscrepancy.EntropyCurve
import PathDiscrepancy.EntropyInput

namespace PathDiscrepancy.Entropy
open Finset
universe u
noncomputable def fee (n L a : ℕ) :=
  if n = 0 then 0 else curve ((n:ℝ)*L^2/(a:ℝ)^2)

theorem fee_le {n L a Q p : ℕ} (positive : 0 < L) (ha : 0 < a)
    (b : Q * (n * L^2) ≤ p * a^2 ∨ Q * (n * L^2)^5 ≤ p * (a^2)^5) :
    (Q:ℝ) * fee n L a ≤ 245760 * p := by
  unfold fee
  split
  · rw [mul_zero]; positivity
  rename_i ne
  have t := curve_le (show 0 < (n:ℝ)*L^2/(a:ℝ)^2 by positivity)
  have tr (v : ℝ) (k : curve ((n:ℝ)*L^2/(a:ℝ)^2) ≤ 245760*v)
      (l : (Q:ℝ)*v ≤ p) : (Q:ℝ) * curve ((n:ℝ)*L^2/(a:ℝ)^2) ≤ 245760*p := by
    apply (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg Q)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left l (by norm_num)
  rcases b with h|h
  · apply tr _ t.1
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h)
  apply tr _ t.2
  rw [div_pow,← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h)

/-- [51] Proposition 4.16 on finite indexed groups, with common
denominator L. Zero rows cost nothing. Repeated sets can be assigned
their least tolerance. C is an absolute positive integer majorant. -/
def Book (C : ℕ) : Prop :=
  ∀ {X : Type u} [DecidableEq X] (A : Finset X) (J : Finset ℕ)
    (F : ℕ → Finset (Finset X)) (L : ℕ) (a : ℕ → ℕ), 0 < L →
    (∀ i ∈ J, 0 < a i) → (∀ i ∈ J, ∀ S ∈ F i, S ⊆ A) →
    5 * (C:ℝ) * (∑ i ∈ J, ∑ S ∈ F i, fee S.card L (a i)) ≤ A.card →
    ∃ D ⊆ A, 10 * (A \ D).card ≤ 9*A.card ∧
      ∃ c : X → Bool, ∀ i ∈ J, ∀ S ∈ F i, L * (linearAnswer D S c).natAbs ≤ a i

theorem from_book {C : ℕ} (ext : Book.{u} C) : Quantitative.{u} (5*C*245760) := by
  intro X inst A J F Q L p a hQ hL ha hyp pay
  refine ext A J F L a hL ha (fun i hi S hs => (hyp i hi S hs).1) ?_
  have b : (Q:ℝ) * (∑ i ∈ J, ∑ S ∈ F i, fee S.card L (a i)) ≤
      245760 * ((∑ i ∈ J, (F i).card * p i : ℕ) : ℝ) := by
    rw [Nat.cast_sum,mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    apply (sum_le_sum (s := F i) (fun S hs => fee_le hL (ha i hi) (hyp i hi S hs).2)).trans
    rw [sum_const,nsmul_eq_mul,Nat.cast_mul,mul_left_comm]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Q by positivity)
  rw [mul_comm _ (Q:ℝ),mul_left_comm]
  apply (mul_le_mul_of_nonneg_left b (by positivity)).trans
  rw [← mul_assoc]
  exact_mod_cast pay

end PathDiscrepancy.Entropy
