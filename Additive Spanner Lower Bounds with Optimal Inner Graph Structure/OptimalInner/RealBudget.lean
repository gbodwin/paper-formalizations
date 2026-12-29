import OptimalInner.FixedBudget
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Theorem 1.5 with the author-confirmed quantifiers. For every fixed
positive real edge budget C, one K works at arbitrarily large orders.
The power inequality n < K δ^14 is the denominator-cleared lower bound
on the real additive error δ. -/
namespace OptimalInner

theorem Weighted.upper_mono {E V : Type} [DecidableEq E] {H : Weighted V E}
    {G : V → V → Prop} {δ η : ℝ} (h : H.Upper G δ) (le : δ ≤ η) : H.Upper G η := by
  intro x y n w
  obtain ⟨cost,s,r,b⟩ := h x y n w
  exact ⟨cost,s,r,by linarith⟩

theorem theorem_1_5 (C : ℝ) (_hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, ∃ G : Graph (Pipe.Point Clique.End),
      M < G.nodes.card ∧
      ∀ (E : Type) [DecidableEq E] [Fintype E] (H : Weighted (Pipe.Point Clique.End) E),
        (Fintype.card E : ℝ) ≤ C*G.nodes.card → H.Noncontracting G.adj →
        ∀ δ : ℝ, H.Upper G.adj δ → 0 < δ ∧ (G.nodes.card : ℝ) < K*δ^14 := by
  obtain ⟨c,hc⟩ := exists_nat_gt C
  obtain ⟨K,hK,fam⟩ := Clique.fixed_budget c
  have pos : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨K,pos,?_⟩
  intro M
  obtain ⟨G,b,large,order,cost⟩ := fam M
  refine ⟨G,large,?_⟩
  intro E _ _ H few lower δ upper
  have limit : Fintype.card E ≤ c*G.nodes.card := by
    exact_mod_cast (few.trans (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg _)))
  have above : (b : ℝ) < δ := by
    by_contra! fail
    exact cost E H limit lower (Weighted.upper_mono upper fail)
  have sz : (G.nodes.card : ℝ) ≤ K*(b : ℝ)^14 := by exact_mod_cast order
  exact ⟨lt_of_le_of_lt (Nat.cast_nonneg _) above,
    sz.trans_lt (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ above
      (Nat.cast_nonneg _) (by decide : (14:ℕ) ≠ 0)) pos)⟩

end OptimalInner
