import OnlineReachabilityPreservers.HingeCounts

/-! A small linear allowance on each of the two forests leaves
enough mass for both budget reductions and the final pruning. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hinge
open Finset Raffle Tangle SharedBins
variable {V I Ω T : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  [Fintype Ω] [Nonempty Ω] [Fintype T] {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)}
  {D M : ℕ}

theorem reserve (F : T → List (Step I V)) (j : T → I) (x : T → V)
    (X : I → Finset V) (ok : Balanced c u) (trees : ∀ t, Forest (F t)) (big : 30 ≤ D)
    (fit : ∀ i, (X i).card ≤ q i*D)
    (cheap : 200*cost F q (Fintype.card (V → Ω)) ≤ Fintype.card (V → Ω)*M) :
    ∃ (f : V → Ω) (Z : I → Finset V), (∀ i, Z i ⊆ X i) ∧
      (∀ i b, load (Z i) (c i ∘ f) b ≤ D) ∧
      (∀ t, x t ∈ Z (j t) → event c (F t) f ≠ 1) ∧
      180*(∑ i, (X i).card) ≤ 200*(∑ i, (Z i).card) + M := by
  obtain ⟨f,Z,sub,cap,away,h⟩ := Tangle.quota F j x X ok trees big
  refine ⟨f,Z,sub,cap,away,?_⟩
  simp only [min_eq_right (fit _)] at h
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := V → Ω))
  nlinarith only [h,cheap]

end OnlineReachabilityPreservers.Hinge
