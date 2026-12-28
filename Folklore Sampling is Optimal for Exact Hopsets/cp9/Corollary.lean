import Shortcut
namespace BH
open Sample

def A : ℕ := 64^4*160^3

/-- Finite strengthening valid throughout both regimes in T8. -/
theorem theorem8 (n p : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    ∃ (V : Type) (_ : Fintype V) (E : V → V → Prop) (h : V → ℕ),
      Fintype.card V = n ∧ Layered E h ∧
      ∀ (H : Finset (V × V)) D, H.card ≤ p → Shortcut E H D →
      n^4 ≤ A*p^3*D^4 ∧ ∀ a : ℕ, n ≤ a*p → n^5 ≤ A*a*p^4*D^4 := by
  obtain ⟨V,inst,E,h,hc,layer,hard⟩ := shortcut_lower n p hn
  refine ⟨V,inst,E,h,hc,layer,?_⟩
  intro H D hH sol
  have hh := Nat.pow_le_pow_left (hard H D hH sol) 4
  have halg := Nat.mul_le_mul_right (64^4*D^4) (Nat.pow_le_pow_left (side_small p hp) 3)
  have h₁ : n^4 ≤ A*p^3*D^4 := by
    unfold A
    linarith only [hh,halg]
  refine ⟨h₁,?_⟩
  intro a ha
  linarith only [Nat.mul_le_mul h₁ ha]

theorem theorem6 (n C : ℕ) (hn : 2 ≤ n) (hC : 1 ≤ C) :
    ∃ (V : Type) (_ : Fintype V) (E : V → V → Prop) (h : V → ℕ),
      Fintype.card V = n ∧ Layered E h ∧
      ∀ (H : Finset (V × V)) D, H.card ≤ C*n → Shortcut E H D →
      n ≤ A*C^3*D^4 := by
  obtain ⟨V,inst,E,h,hc,layer,hard⟩ := theorem8 n (C*n) hn (Nat.mul_pos hC (by omega))
  refine ⟨V,inst,E,h,hc,layer,?_⟩
  intro H D hH sol
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^3 by exact Nat.pow_pos (by omega))
  linarith only [(hard H D hH sol).1]

theorem corollary1 (n C : ℕ) (hn : 2 ≤ n) (hC : 1 ≤ C) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V),
      Fintype.card V = n ∧ Undirected G ∧ (∀ u v w, G u v w → w=1) ∧
      ∀ (H : Finset (V × V)) D, H.card ≤ C*n → Exact G H D →
      n ≤ A*(2*C)^3*D^4 := by
  obtain ⟨V,inst,E,h,hc,layer,hard⟩ := theorem6 n (2*C) hn (by omega)
  refine ⟨V,inst,unit E,hc,?_,fun _ _ _ e => e.2,?_⟩
  · intro u v w e
    refine ⟨⟨Or.symm e.1,e.2⟩,by rw [e.2]; decide,?_,fun _ a => e.2.trans a.2.symm⟩
    intro eq
    subst v
    have := layer (e.1.elim id id)
    omega
  intro H D hH sol
  obtain ⟨K,hk,q⟩ := unit_transfer layer sol
  exact hard K D (by rw [mul_assoc]; omega) q

end BH
#check BH.theorem8
#check BH.theorem6
#check BH.corollary1
#print axioms BH.theorem8
#print axioms BH.theorem6
#print axioms BH.corollary1
