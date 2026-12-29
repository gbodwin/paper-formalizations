import TokenProof.Finish
namespace TokenProof

theorem tuning (ε : ℝ) (he : 0 < ε) :
    ∃ h : ℕ, 0 < h ∧ (∀ a d : ℕ, Band a h d → (d : ℝ) ≤ (1+ε)*a) ∧
      ∀ n : ℕ, (load h n : ℝ) ≤ ((h : ℝ)+1)*(1+ε)^n := by
  obtain ⟨h,h₁⟩ := exists_nat_gt (1/ε)
  have hp : 0 < (h : ℝ) := (by positivity : (0:ℝ) < 1/ε).trans h₁
  have hh : 0 < h := by exact_mod_cast hp
  have u : (h:ℝ)+1 ≤ (1+ε)*h := by
    have := (div_lt_iff₀ he).mp h₁
    linarith
  refine ⟨h, hh, ?_, ?_⟩
  · intro a d b
    apply le_of_mul_le_mul_left _ hp
    calc
      _ ≤ ((h:ℝ)+1)*a := by exact_mod_cast b.2
      _ ≤ (1+ε)*h*a := mul_le_mul_of_nonneg_right u (by positivity)
      _ = _ := by ring
  · intro n
    apply le_of_mul_le_mul_right _ (pow_pos hp n)
    have l : load h n*h^n ≤ (h+1)^(n+1) :=
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ h)).trans (growth hh n)
    calc
      _ ≤ ((h:ℝ)+1)^(n+1) := by exact_mod_cast l
      _ = ((h:ℝ)+1)*((h:ℝ)+1)^n := by rw [pow_succ']
      _ ≤ ((h:ℝ)+1)*((1+ε)*h)^n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u n) (by positivity)
      _ = _ := by rw [mul_pow,mul_assoc]

end TokenProof
