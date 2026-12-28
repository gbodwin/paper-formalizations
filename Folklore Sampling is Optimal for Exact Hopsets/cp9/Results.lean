import Exact
namespace BH

/-- Finite strengthening of T7. The range includes budgets greater than n². -/
theorem theorem7 (n p : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V), Fintype.card V = n ∧ Undirected G ∧
      ∀ (H : Finset (V × V)) (D : ℕ), H.card ≤ p → Exact G H D →
        n*n ≤ 10240*p*D*D := by
  obtain ⟨V,inst,G,card,und,hard⟩ := exact_lower n p hn
  refine ⟨V,inst,G,card,und,?_⟩
  intro H D hs sol
  have a := hard H D hs sol
  have h₀ : 1 ≤ (10*p).sqrt := Nat.le_sqrt.mpr (by omega)
  have h₁ : n ≤ 32*(10*p).sqrt*D :=
    a.trans (Nat.mul_le_mul_right D (by omega))
  have h₂ := Nat.mul_le_mul h₁ h₁
  linarith only [h₂,Nat.mul_le_mul_right (1024*D*D) (Nat.sqrt_le (10*p))]

/-- T5 with explicit constant for each linear budget, uniform over all n ≥ 2. -/
theorem theorem5 (C n : ℕ) (hC : 1 ≤ C) (hn : 2 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V), Fintype.card V = n ∧ Undirected G ∧
      ∀ (H : Finset (V × V)) (D : ℕ), H.card ≤ C*n → Exact G H D →
        n ≤ 10240*C*D*D := by
  obtain ⟨V,inst,G,card,und,hard⟩ := theorem7 n (C*n) hn (Nat.mul_pos hC (by omega))
  refine ⟨V,inst,G,card,und,?_⟩
  intro H D hs sol
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  linarith only [hard H D hs sol]

end BH
#check BH.theorem7
#check BH.theorem5
#print axioms BH.theorem7
#print axioms BH.theorem5
