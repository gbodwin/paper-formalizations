import DirectedFlowCutGap.WeakDecompositionDyadicBudgets
import DirectedFlowCutGap.RationalUniversalEdgeFactor
import Mathlib.Data.NNRat.Floor

/-! Enumerate all exceptional bands with one exact factor evaluation per
relevant dyadic budget. The cutoff comes from saturation of the factor. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal NNRat
open WeakDecomposition

def dyadicBandLimit (n : Nat) : Nat := (n * (n - 1)).log2 + 1

theorem dyadic_stability_at_limit {n i : Nat} (beyond : dyadicBandLimit n ≤ i) :
    efg n ((2 : ℝ≥0) ^ (i + 2)) = efg n ((2 : ℝ≥0) ^ i) := by
  let cap := n * (n - 1)
  have below : cap ≤ (2 : Nat) ^ i := by
    by_cases zero : cap = 0
    · simp [zero]
    · exact ((Nat.log2_lt zero).mp (show cap.log2 < i from beyond)).le
  have leftBound : (cap : ℝ≥0) ≤ (2 : ℝ≥0) ^ i := by exact_mod_cast below
  have rightBound : (cap : ℝ≥0) ≤ (2 : ℝ≥0) ^ (i + 2) :=
    leftBound.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  exact (efg_saturated n _ rightBound).trans (efg_saturated n _ leftBound).symm

def dyadicProfile (n : Nat) : Vector Nat (dyadicBandLimit n + 2) :=
  Vector.ofFn fun i => RationalUniversalEdgeFactor.compute n ((2 : ℚ≥0) ^ i.val)

theorem dyadicProfile_value {n i : Nat} (inside : i < dyadicBandLimit n + 2) :
    ((dyadicProfile n).toArray[i]?).getD 0 = efg n ((2 : ℝ≥0) ^ i) := by
  have inArray : i < (dyadicProfile n).toArray.size := by simpa only [Vector.size_toArray] using inside
  rw [Array.getElem?_eq_getElem inArray, Option.getD_some]
  simpa only [dyadicProfile, Vector.toArray_ofFn, Array.getElem_ofFn, NNRat.cast_pow, NNRat.cast_ofNat] using
    RationalUniversalEdgeFactor.compute_eq n ((2 : ℚ≥0) ^ i)

/-- A finite catalogue of all the exceptional nonnegative dyadic budgets.
Each exact value needed for the catalogue is computed once. -/
def exceptionalDyadicBands (n : Nat) : Finset Nat :=
  let values := (dyadicProfile n).toArray
  (Finset.range (dyadicBandLimit n)).filter fun i =>
    2 * values[i]?.getD 0 < values[i + 2]?.getD 0

theorem mem_exceptionalDyadicBands (n i : Nat) :
    i ∈ exceptionalDyadicBands n ↔ 2 * efg n ((2 : ℝ≥0) ^ i) < efg n ((2 : ℝ≥0) ^ (i + 2)) := by
  unfold exceptionalDyadicBands
  rw [Finset.mem_filter, Finset.mem_range]
  by_cases inside : i < dyadicBandLimit n
  · rw [dyadicProfile_value (by omega : i < dyadicBandLimit n + 2),
      dyadicProfile_value (by omega : i + 2 < dyadicBandLimit n + 2)]
    simp only [inside, true_and]
  · have stable := dyadic_stability_at_limit (not_lt.mp inside)
    rw [stable]
    omega

theorem exceptionalDyadicBands_card {n : Nat} (enough : 2 ≤ n) :
    (exceptionalDyadicBands n).card ≤ 2 * (n - 1).log2 := by
  have same : exceptionalDyadicBands n =
      (Finset.range (dyadicBandLimit n)).filter fun i =>
        2 * efg n ((2 : ℝ≥0) ^ i) < efg n ((2 : ℝ≥0) ^ (i + 2)) := by
    classical
    ext i
    rw [mem_exceptionalDyadicBands, Finset.mem_filter, Finset.mem_range]
    by_cases inside : i < dyadicBandLimit n
    · simp only [inside, true_and]
    · rw [dyadic_stability_at_limit (not_lt.mp inside)]
      omega
  rw [same]
  exact dyadic_exception_total_count enough (dyadicBandLimit n)

noncomputable def dyadicBand (W : ℝ≥0) : Nat := (⌊(W : ℝ)⌋₊).log2

def rationalDyadicBand (W : ℚ≥0) : Nat := (⌊W⌋₊).log2

theorem rationalDyadicBand_eq (W : ℚ≥0) : rationalDyadicBand W = dyadicBand (W : ℝ≥0) := by
  change (⌊W⌋₊).log2 = (⌊(W : ℝ)⌋₊).log2
  rw [NNRat.floor_cast]

theorem dyadicBand_bounds {W : ℝ≥0} (enough : 1 ≤ W) :
    (2 : ℝ≥0) ^ dyadicBand W ≤ W ∧ W < (2 : ℝ≥0) ^ (dyadicBand W + 1) := by
  let k := ⌊(W : ℝ)⌋₊
  have one : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast enough
  have positive : k ≠ 0 := by
    have atLeastOne : 1 ≤ k := Nat.le_floor (by simpa only [Nat.cast_one] using one)
    omega
  obtain ⟨lower, upper⟩ := (Nat.log2_eq_iff positive).mp rfl
  change (2 : ℝ≥0) ^ k.log2 ≤ W ∧ W < (2 : ℝ≥0) ^ (k.log2 + 1)
  constructor
  · have numerical : (2 : ℝ) ^ k.log2 ≤ (k : ℝ) := by exact_mod_cast lower
    exact_mod_cast numerical.trans (Nat.floor_le W.coe_nonneg)
  · have numerical : ((k + 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ (k.log2 + 1) := by
      exact_mod_cast Nat.succ_le_of_lt upper
    have original : (W : ℝ) < ((k + 1 : Nat) : ℝ) := Nat.lt_succ_floor _
    exact_mod_cast original.trans_le numerical

/-- Decide one band using two exact factor queries. Above the catalogue's
saturation threshold, the comparison holds without a factor query. -/
def rationalDyadicStable (n : Nat) (W : ℚ≥0) : Bool :=
  if 1 ≤ W then
    let band := rationalDyadicBand W
    if dyadicBandLimit n ≤ band then true else
      decide (RationalUniversalEdgeFactor.compute n ((2 : ℚ≥0) ^ (band + 2)) ≤
        2 * RationalUniversalEdgeFactor.compute n ((2 : ℚ≥0) ^ band))
  else false

theorem rationalDyadicStable_eq (n : Nat) (W : ℚ≥0) :
    rationalDyadicStable n W = true ↔
      1 ≤ (W : ℝ≥0) ∧ dyadicBand (W : ℝ≥0) ∉ exceptionalDyadicBands n := by
  have weight : 1 ≤ W ↔ 1 ≤ (W : ℝ≥0) := by exact_mod_cast Iff.rfl
  by_cases one : 1 ≤ W
  · rw [rationalDyadicStable, ite_eq_left one, rationalDyadicBand_eq, and_iff_right (weight.mp one),
      mem_exceptionalDyadicBands, not_lt]
    dsimp only
    split
    · rename_i beyond
      rw [dyadic_stability_at_limit beyond]
      exact iff_of_true rfl (by omega)
    · simp only [decide_eq_true_eq, RationalUniversalEdgeFactor.compute_eq, NNRat.cast_pow, NNRat.cast_ofNat]
  · simp [rationalDyadicStable, one, (not_congr weight).mp one]

/-- Every input below unit mass or outside the finite catalogue has an
original-factor family at the vertex-count horizon. -/
theorem edge_uniform_or_exception {n : Nat} (positive : 0 < n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let W := totalEdgeWeight G w
    (1 ≤ W ∧ dyadicBand W ∈ exceptionalDyadicBands n) ∨
    ∃ T ≤ edgeHorizon n W, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
          16 * (efg n W : ℝ) * (w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  dsimp only
  by_cases small : W < 1
  · right
    refine ⟨1, edgeHorizon_pos .., Nat.one_pos, fun _ => ∅,
      fun _ => ⟨Finset.empty_subset _, TinyEdgePreprocessing.empty_cut_of_total_lt_one G w small⟩, ?_⟩
    intro e
    simp
    positivity
  · have enough : 1 ≤ W := le_of_not_gt small
    let band := dyadicBand W
    by_cases exception : band ∈ exceptionalDyadicBands n
    · exact Or.inl ⟨enough, exception⟩
    · have stable := le_of_not_gt (fun grows => exception ((mem_exceptionalDyadicBands n band).mpr grows))
      have bounds := dyadicBand_bounds enough
      exact Or.inr (edge_uniform_in_stable_dyadic_band positive G w band bounds.1 bounds.2.le stable)

end DirectedFlowCutGap.ExactFlowCutGap
