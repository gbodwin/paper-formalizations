import GreedyShortcuts.DAGBalance
import GreedyShortcuts.UndirectedBenchmark

/-! The same explicit logarithmic constant works for both finite
nonnegative-weight versions of Theorem 1.7. -/
namespace GreedyShortcuts.WeightedLogBudget

open DirectedPaths WeightedPaths
open scoped NNReal

/-- The floor of the printed comparison budget for base two and constant
`1/16`. The interpretation at `n≤1` is supplied by the finite benchmarks. -/
noncomputable def comparisonBudget (n m : ℕ) : ℕ :=
  ⌊(m : ℝ)/(16*Real.logb 2 (n:ℝ))⌋₊

theorem comparisonBudget_fits (n m : ℕ) (hn : 2 ≤ n) :
    (Nat.log 2 (n^3)+1)*(4*comparisonBudget n m) ≤ m := by
  let l := Real.logb 2 (n : ℝ)
  have hlog : ((Nat.log 2 (n^3)+1 : ℕ) : ℝ) ≤ 4*l := DAGBalance.log_cube_bound n hn
  have h₁ : (1 : ℝ) ≤ ((Nat.log 2 (n^3)+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have hl : 0 < 16*l := by linarith
  have hf : (comparisonBudget n m : ℝ) ≤ (m:ℝ)/(16*l) :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg m) hl.le)
  have hm := (le_div_iff₀ hl).mp hf
  have hh := mul_le_mul_of_nonneg_right hlog (show (0:ℝ) ≤ 4*(comparisonBudget n m:ℝ) by positivity)
  exact_mod_cast (show ((Nat.log 2 (n^3)+1 : ℕ) : ℝ)*(4*(comparisonBudget n m:ℝ)) ≤ (m:ℝ) from
    hh.trans (by linarith))

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem directed_output_card (G : V → V → Prop) (w : V → V → ℝ≥0)
    (m β : ℕ) (hn : 2 ≤ Fintype.card V) (hG : (WeightedBenchmark.edges G).card ≤ m)
    (hβ : 1 ≤ β)
    (hcompare : 2*WeightedBenchmark.exopt V (2*m) (comparisonBudget (Fintype.card V) m) ≤ β) :
    (WeightedGreedy.output G w β hβ).card ≤ m := by
  have hbudget := comparisonBudget_fits (Fintype.card V) m hn
  exact WeightedBenchmark.output_card_of_universal_bound G w m _ _ β hG hβ hcompare
    (WeightedBenchmark.exopt_spec _ _) (by nlinarith)

theorem undirected_output_card (G : V → V → Prop) (w : V → V → ℝ≥0)
    (hG : ∀ ⦃s t⦄, G s t → G t s) (hw : ∀ s t, w s t = w t s)
    (m β : ℕ) (hn : 2 ≤ Fintype.card V) (hsize : (UndirectedBenchmark.edges G).card ≤ m)
    (hβ : 1 ≤ β)
    (hcompare : 2*UndirectedBenchmark.exopt V (2*m) (comparisonBudget (Fintype.card V) m) ≤ β) :
    (Undirected.output G w hG β hβ).card ≤ m :=
  UndirectedBenchmark.output_card_of_universal_bound G w hG hw m _ _ β hsize hβ hcompare
    (UndirectedBenchmark.exopt_spec _ _) (comparisonBudget_fits (Fintype.card V) m hn)

end GreedyShortcuts.WeightedLogBudget
