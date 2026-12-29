import Spanning.Bounded

/-! Aggregate trial counts without a bound on the inverse accuracy parameter.
Each trial is allowed to depend on the full history. More than one kind
of successful or failed transition can occur. -/
namespace Spanning.Sampling
open Finset

structure Source (S I : Type) where
  choices : S → Finset I
  mass : S → I → ℚ
  result : S → I → Bool
  next : S → I → S

namespace Source
variable {S I : Type} (a : Source S I)

def progress (s : S) :=
  ∑ i ∈ a.choices s, if a.result s i then a.mass s i else 0

structure Law : Prop where
  nonneg : ∀ s, ∀ i ∈ a.choices s, 0 ≤ a.mass s i
  total : ∀ s, ∑ i ∈ a.choices s, a.mass s i = 1
  returns : ∀ s, 1/4 ≤ a.progress s

def missing : ℕ → ℕ → S → ℚ
| 0, d, _ => if d = 0 then 0 else 1
| _+1, 0, _ => 0
| t+1, d+1, s => ∑ i ∈ a.choices s, a.mass s i *
    missing t (if a.result s i then d else d+1) (a.next s i)

theorem exponential (h : a.Law) (t d : ℕ) (s : S) :
    a.missing t d s * (8/7)^t ≤ 2^d := by
  induction t generalizing d s with
  | zero =>
    rw [missing,pow_zero,mul_one]
    split
    · exact pow_nonneg (by norm_num) _
    · exact one_le_pow₀ (by norm_num)
  | succ t ih =>
    cases d with
    | zero => simp [missing]
    | succ d =>
      have step : ∀ i ∈ a.choices s, a.mass s i *
          a.missing t (if a.result s i then d else d+1) (a.next s i) * (8/7)^t ≤
          a.mass s i * 2^(d+1) - (if a.result s i then a.mass s i else 0) * 2^d := by
        intro i hi
        rw [mul_assoc]
        apply le_trans (mul_le_mul_of_nonneg_left (ih _ _) (h.nonneg s i hi))
        split <;> exact le_of_eq (by ring)
      rw [missing,pow_succ (8/7:ℚ),← mul_assoc,sum_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (sum_le_sum step) (by norm_num))
      rw [sum_sub_distrib,← sum_mul,← sum_mul,h.total]
      have b := mul_le_mul_of_nonneg_right (h.returns s) (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) d)
      unfold progress at b
      rw [pow_succ]
      linarith

theorem enough (h : a.Law) (j d : ℕ) (s : S) :
    a.missing (8*(d+j)) d s * 2^j ≤ 1 := by
  have dom : (2:ℚ)^(d+j) ≤ (8/7:ℚ)^(8*(d+j)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have nn : 0 ≤ a.missing (8*(d+j)) d s := by
    clear dom
    generalize 8*(d+j) = t
    induction t generalizing s d with
    | zero => rw [missing]; split <;> simp
    | succ t ih =>
      cases d with
      | zero => simp [missing]
      | succ d =>
        rw [missing]
        exact sum_nonneg fun i hi => mul_nonneg (h.nonneg s i hi) (ih _ _)
  apply le_of_mul_le_mul_right _ (pow_pos (by norm_num : (0:ℚ)<2) d)
  rw [one_mul,mul_assoc,← pow_add,Nat.add_comm j d]
  exact (mul_le_mul_of_nonneg_left dom nn).trans (a.exponential h _ _ _)

end Source
end Spanning.Sampling
