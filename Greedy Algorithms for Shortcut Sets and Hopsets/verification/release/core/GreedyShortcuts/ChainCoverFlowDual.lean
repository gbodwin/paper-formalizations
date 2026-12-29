import GreedyShortcuts.ChainCoverFlowCompetitor

/-! A feasible integral flow can be checked against vertex prices. Residual
forward and backward arcs must have nonnegative reduced cost. The proof
comparing arbitrary feasible flows uses the identical balance equations. -/
namespace GreedyShortcuts.ChainCoverFlow

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop} {cap value : ℕ}

namespace Flow

noncomputable def reducedCost (price : Vertex V → ℤ) (x y : Vertex V) : ℤ :=
  cost x y + price x - price y

def PriceCertificate (f : Flow G cap value) (price : Vertex V → ℤ) : Prop :=
  ∀ x y, (f.amount x y < capacity G cap x y → 0 ≤ reducedCost price x y) ∧
    (0 < f.amount x y → reducedCost price x y ≤ 0)

private def amountDifference (f g : Flow G cap value) (x y : Vertex V) : ℤ :=
  (g.amount x y : ℤ) - f.amount x y

private theorem difference_balanced (f g : Flow G cap value) (x : Vertex V) :
    (∑ y, amountDifference f g x y) = ∑ y, amountDifference f g y x := by
  have hf : ((∑ y, f.amount x y : ℕ) : ℤ) + (if x = .sink then value else 0 : ℕ) =
      ((∑ y, f.amount y x : ℕ) : ℤ) + (if x = .source then value else 0 : ℕ) := by
    exact_mod_cast f.balance x
  have hg : ((∑ y, g.amount x y : ℕ) : ℤ) + (if x = .sink then value else 0 : ℕ) =
      ((∑ y, g.amount y x : ℕ) : ℤ) + (if x = .source then value else 0 : ℕ) := by
    exact_mod_cast g.balance x
  simp only [amountDifference,Finset.sum_sub_distrib,←Nat.cast_sum]
  omega

private theorem sum_price_difference (f g : Flow G cap value) (price : Vertex V → ℤ) :
    (∑ x, ∑ y, amountDifference f g x y * (price x - price y)) = 0 := by
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  have hin :
      (∑ x, ∑ y, amountDifference f g x y * price y) =
        ∑ y, (∑ x, amountDifference f g x y) * price y := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [hin]
  simp only [difference_balanced f g, sub_self]

theorem minCost_of_prices (f : Flow G cap value) (price : Vertex V → ℤ)
    (h : f.PriceCertificate price) : f.IsMinCost := by
  intro g
  have hnonneg (x y : Vertex V) : 0 ≤ amountDifference f g x y * reducedCost price x y := by
    by_cases hd : f.amount x y < g.amount x y
    · have hp : 0 ≤ amountDifference f g x y := by unfold amountDifference; omega
      exact mul_nonneg hp ((h x y).1 (hd.trans_le (g.bounded x y)))
    · by_cases he : f.amount x y = g.amount x y
      · simp [amountDifference,he]
      · have hp : amountDifference f g x y ≤ 0 := by unfold amountDifference; omega
        have hf : 0 < f.amount x y := by omega
        exact mul_nonneg_of_nonpos_of_nonpos hp ((h x y).2 hf)
  have hsum : 0 ≤ ∑ x, ∑ y, amountDifference f g x y * reducedCost price x y :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => hnonneg x y))
  have hdiff :
      (∑ x, ∑ y, amountDifference f g x y * reducedCost price x y) =
        g.totalCost - f.totalCost := by
    calc
      _ = (∑ x, ∑ y, amountDifference f g x y * cost x y) +
          (∑ x, ∑ y, amountDifference f g x y * (price x - price y)) := by
        simp only [reducedCost,add_sub_assoc,mul_add,Finset.sum_add_distrib]
      _ = _ := by
        rw [sum_price_difference,add_zero]
        simp only [amountDifference,sub_mul,Finset.sum_sub_distrib,totalCost]
  rw [hdiff] at hsum
  exact Int.sub_nonneg.mp hsum

end Flow
end GreedyShortcuts.ChainCoverFlow
