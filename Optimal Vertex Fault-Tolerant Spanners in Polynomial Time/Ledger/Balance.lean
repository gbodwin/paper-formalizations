import PolynomialVFT.Sampling
noncomputable section
namespace PolynomialVFT.Ledger
open Finset
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] [Fintype V] {q : ℕ}

theorem fix_one (v : V) (a : Fin q) (P : (V → Fin q) → Prop) :
    q * count (fun r : V → Fin q => r v = a ∧ P r) =
      count (fun r => P (Function.update r v a)) := by
  let g := fun z : (V → Fin q) × Fin q =>
    if z.1 v = a ∧ P z.1 then 1 else (0 : ℕ)
  calc
    _ = ∑ z, g z := by
      rw [Fintype.sum_prod_type,count_def,card_filter,mul_sum]
      simp [g]
      apply sum_congr rfl
      intro r _
      split <;> simp_all
    _ = ∑ z, g (exchange V q v z) := ((exchange V q v).sum_comp g).symm
    _ = _ := by
      rw [Fintype.sum_prod_type,count_def,card_filter]
      apply sum_congr rfl
      intro r _
      simp only [g,exchange,Equiv.coe_fn_mk,Function.update_self]
      rw [sum_eq_single a]
      · simp
      · intro b _ h; simp [h]
      · simp

theorem pair_mass (x y : V) (hne : x ≠ y) (a b : Fin q) :
    q^2 * count (fun h : V → Fin q => h x = a ∧ h y = b) = Fintype.card (V → Fin q) := by
  rw [pow_two,mul_assoc,fix_one x a (fun h => h y = b)]
  simp only [Function.update_of_ne hne.symm]
  have hb := fix_one y b (fun _ => True)
  simp only [and_true] at hb
  rw [hb]
  simp [count]

/-- Even the uniform law of all functions, with perfect two-coordinate
marginals and a power-of-two alphabet, allows unbounded worst fibers.
This addresses the deduction from independence, not the cited theorem. -/
theorem independent_bad (C : ℕ) :
    ∃ d : ℕ, let q := 2^d
    (∀ x y : Fin q, x ≠ y → ∀ a b : Fin q, q^2 *
      count (fun h : Fin q → Fin q => h x = a ∧ h y = b) = Fintype.card (Fin q → Fin q)) ∧
    ∃ (h : Fin q → Fin q) (a : Fin q), C*q < q*count (fun x => h x = a) := by
  refine ⟨C+1,fun x y => pair_mass x y,?_⟩
  let q := 2^(C+1)
  let a : Fin q := ⟨0,by unfold q;positivity⟩
  have hc : C < q := lt_trans (Nat.lt_succ_self C) (Nat.lt_two_pow_self)
  refine ⟨fun _ => a,a,?_⟩
  simpa [count] using hc
end PolynomialVFT.Ledger
