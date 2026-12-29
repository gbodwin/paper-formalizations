import Spanning.Sampling

/-! The rejected mass of each independent repetition multiplies the
probability of reaching the next trial. No independence across buckets needed. -/
namespace Spanning.Sampling

def returned (p a : ℚ) : ℕ → ℚ
| 0 => 0
| k+1 => a + (1-p) * returned p a k

theorem normalize (p a : ℚ) (pos : 0 < p) (k : ℕ) :
    returned p a k = (1-(1-p)^k) * (a/p) := by
  induction k with
  | zero => simp [returned]
  | succ k ih =>
    rw [returned,ih,pow_succ]
    field_simp
    ring

theorem no_return (p : ℚ) (lo : 1/2 ≤ p) (hi : p ≤ 1) (k : ℕ) :
    0 ≤ (1-p)^k ∧ (1-p)^k * 2^k ≤ 1 := by
  have nn : 0 ≤ 1-p := sub_nonneg.mpr hi
  refine ⟨pow_nonneg nn _,?_⟩
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg nn (by decide)) (by linarith)

open Finset
theorem finite_trials {A : Type} {E : Finset A} {m : A → ℕ}
    (live : E.Nonempty) (valid : ∀ e ∈ E, 1 ≤ m e ∧ m e ≤ 2) (k : ℕ) :
    let D := total E m
    let p := ∑ e ∈ E, kept D (m e)
    (1-p)^k * 2^k ≤ 1 ∧
      ∀ e ∈ E, returned p (kept D (m e)) k = (1-(1-p)^k) / E.card := by
  intro D p
  obtain ⟨⟨lo,hi⟩,unif⟩ := edge_sampling live valid
  refine ⟨(no_return p lo hi k).2,fun e he => ?_⟩
  have pp : 0 < p := lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1/2) lo
  rw [normalize p _ pp,unif e he,mul_one_div]

end Spanning.Sampling
