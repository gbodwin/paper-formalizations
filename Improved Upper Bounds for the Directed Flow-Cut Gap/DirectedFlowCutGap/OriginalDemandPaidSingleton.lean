import DirectedFlowCutGap.RationalFactorTunedResidual
import DirectedFlowCutGap.MeasuredCertifiedPaidFactor

/-! Check whether one cut can satisfy the original demands and a given
edgewise allowance. The maximal affordable set is decisive. -/
namespace DirectedFlowCutGap.OriginalDemandPaidSingleton

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge arcSet_value checkDemandCut checkDemandCut_original_iff)
open RationalFactorTunedResidual (paidEdges)
open ExactFlowCutGap (efg)

def select {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ) :
    Option (Finset (Edge n)) :=
  let paid := paidEdges A w factor
  if checkDemandCut A (demands A w) paid then some paid else none

theorem select_spec {n factor : ℕ} {A : Adjacency n} {w : Weights n} {cut : Finset (Edge n)} :
    select A w factor = some cut ↔
      cut = paidEdges A w factor ∧ Good A w cut := by
  unfold select
  dsimp only
  by_cases valid : Good A w (paidEdges A w factor)
  · simp only [(checkDemandCut_original_iff A w _).mpr valid, ite_true,
      Option.some.injEq]
    constructor
    · intro same
      exact ⟨same.symm, same ▸ valid⟩
    · exact fun certified => certified.1.symm
  · have blocked : checkDemandCut A (demands A w) (paidEdges A w factor) = false :=
      Bool.eq_false_iff.mpr (fun checked => valid ((checkDemandCut_original_iff A w _).mp checked))
    simp only [blocked, Bool.false_eq_true, ite_false, reduceCtorEq, false_iff]
    rintro ⟨rfl, good⟩
    exact valid good

theorem select_exists_iff {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ) :
    (select A w factor).isSome = true ↔
      ∃ cut : Finset (Edge n), Good A w cut ∧
        ∀ e ∈ cut, 1 ≤ 8 * (factor : ℚ≥0) * originalWeight A w e := by
  constructor
  · intro selected
    obtain ⟨cut, found⟩ := Option.isSome_iff_exists.mp selected
    obtain ⟨rfl, good⟩ := select_spec.mp found
    exact ⟨_, good, fun _ member => (Finset.mem_filter.mp member).2⟩
  · rintro ⟨cut, good, affordable⟩
    have subset : cut ⊆ paidEdges A w factor := by
      intro e member
      exact Finset.mem_filter.mpr ⟨by rw [arcSet_value]; exact good.1 member, affordable e member⟩
    have paidGood : Good A w (paidEdges A w factor) := by
      refine ⟨?_, fun s t demand => edgeCutsPair_mono subset (good.2 s t demand)⟩
      rw [← arcSet_value]
      exact Finset.filter_subset _ _
    exact Option.isSome_iff_exists.mpr ⟨_, select_spec.mpr ⟨rfl, paidGood⟩⟩

/-- Use the checked lower bound when an exact universal factor is unavailable. -/
def selectCertified {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) :=
  select A w (MeasuredCertifiedPaidFactor.prepare A w).1.1

theorem selectCertified_sound {n : ℕ} {A : Adjacency n} {w : Weights n} {cut : Finset (Edge n)}
    (selected : selectCertified A w = some cut) :
    Good A w cut ∧ ∀ e ∈ cut, (1 : ℝ) ≤
      8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let factor := (MeasuredCertifiedPaidFactor.prepare A w).1.1
  have lower : factor ≤ efg n (totalEdgeWeight (graph A) (weights w)) := by
    simp only [factor, MeasuredCertifiedPaidFactor.prepare_value]
    rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast]
    exact RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)
  obtain ⟨same, valid⟩ := select_spec.mp selected
  refine ⟨valid, fun e member => ?_⟩
  rw [same] at member
  have affordable : (1 : ℝ) ≤ 8 * (factor : ℝ) * (originalWeight A w e : ℝ) := by
    exact_mod_cast (Finset.mem_filter.mp member).2
  refine affordable.trans ?_
  rw [mul_right_comm]
  gcongr

end DirectedFlowCutGap.OriginalDemandPaidSingleton
