import Unlayered.Saturation
import Unlayered.StretchUpper
namespace Unlayered

def SubLog (k : ℕ → ℕ) :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, 2^(B*k n) < n

def Theorem1Upper : Prop :=
  ∀ n : ℕ, ∀ G : Graph n, ∃ H : Graph n, (edges H).card ≤ 2*n ∧
    Multiplicative G H (2*(n.log2+1))

def Theorem1Lower : Prop :=
  ∀ k : ℕ → ℕ, SubLog k → ∀ b : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ G : Graph n,
    ∀ H : Graph n, (edges H).card ≤ b*n → ¬ Multiplicative G H (k n)

theorem logarithmic_lower : Theorem1Lower := by
  intro k hk b
  let d := 4*(b+1)+1
  obtain ⟨N,hN⟩ := hk (d+2)
  refine ⟨max N (4*d),?_⟩
  intro n hn
  have hm : 4*d^(max (k n) 1) ≤ n := by
    by_cases h : 1 ≤ k n
    · rw [max_eq_left h]
      have h₁ : 4 ≤ 2^(2*k n) := by
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2*k n)
      have h₂ : d^(k n) ≤ 2^(d*k n) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      refine (Nat.mul_le_mul h₁ h₂).trans ?_
      rw [← pow_add,add_comm,← add_mul]
      exact (hN n (by omega)).le
    · rw [max_eq_right (by omega : k n ≤ 1),pow_one]
      omega
  obtain ⟨G,hl,he⟩ := Stretch.dense b (max (k n) 1) n (le_max_right ..) hm
  exact ⟨G,fun H hh h => (he.trans_le (Stretch.obstruct hl _ (le_max_left ..) H h)).not_ge hh⟩

/-- The cited logarithmic stretch threshold, for unweighted finite graphs. -/
theorem theorem1 : Theorem1Upper ∧ Theorem1Lower :=
  ⟨fun _ => Stretch.upper,logarithmic_lower⟩
end Unlayered
