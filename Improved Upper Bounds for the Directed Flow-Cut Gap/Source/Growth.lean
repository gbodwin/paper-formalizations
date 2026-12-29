import Source.Main
noncomputable section
namespace Directed.Source

def Mild (A : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, 1 ≤ A n ∧ A n ^ k ≤ n
def tier (c : ℝ) (t : ℕ) : ℝ := 2^⌈c*t⌉₊
def Rate (P : ℕ → ℝ → ℝ → Prop) (c : ℝ) : Prop :=
  ∃ A, Mild A ∧ ∃ N, ∀ n ≥ N, ∀ t : ℕ, P n (2^t) (A n * tier c t)

theorem grow {A : ℕ → ℝ} (a : Mild A) {z : ℝ} (b : 1 ≤ z)
    {f : ℕ → ℕ} (l : ∀ n, n ≤ f n) (u : ∀ n ≥ 6, f n ≤ n^3) :
    Mild (fun n => z * A (f n)) := by
  intro k
  obtain ⟨m,t⟩ := a (4*k)
  obtain ⟨w,hw⟩ := exists_nat_gt (z^(4*k))
  refine ⟨max 6 (max w m),fun n h => ?_⟩
  obtain ⟨one,p⟩ := t (f n) ((by omega : m ≤ n).trans (l n))
  have y : 0 ≤ A (f n) := by linarith
  have x : 0 ≤ z := by linarith
  have r := one_le_mul_of_one_le_of_one_le b one
  refine ⟨r,(pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg n) (by decide : 4 ≠ 0)).mp ?_⟩
  rw [← pow_mul,Nat.mul_comm k 4,mul_pow]
  have q : z ^ (4*k) ≤ n := hw.le.trans (by exact_mod_cast (by omega : w ≤ n))
  have v : (f n:ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast u n (by omega)
  exact (mul_le_mul q (p.trans v) (by positivity) (by positivity)).trans_eq (by ring)

theorem tier_one (c : ℝ) (t : ℕ) : 1 ≤ tier c t := one_le_pow₀ (by norm_num)
theorem tier_add (c : ℝ) (t s : ℕ) : tier c (t+s) ≤ tier c t * tier c s := by
  unfold tier
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  apply Nat.ceil_le.mpr
  push_cast
  rw [mul_add]
  exact add_le_add (Nat.le_ceil _) (Nat.le_ceil _)

theorem ratio_tier {c : ℝ} (hc : 0 ≤ c) (d : ℕ) :
    ∃ b : ℕ, (2:ℝ)^d ≤ tier (c/(1+c)) d * 2^b ∧ tier c b ≤ tier (c/(1+c)) d := by
  let p := ⌈c/(1+c)*d⌉₊
  refine ⟨d-p,?_,?_⟩
  · unfold tier
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by change d ≤ p+(d-p); omega)
  apply pow_le_pow_right₀ (by norm_num)
  change ⌈c*↑(d-p)⌉₊ ≤ p
  apply Nat.ceil_le.mpr
  by_cases a : p ≤ d
  · have r : c*d ≤ (p:ℝ)*(1+c) := by
      apply (div_le_iff₀ (by positivity)).mp
      rw [mul_div_right_comm]
      exact Nat.le_ceil _
    rw [Nat.cast_sub a]
    linarith
  rw [Nat.sub_eq_zero_of_le (by omega : d ≤ p)]
  simp
end Directed.Source
