import DirectedFlowCutGap.CertifiedPaidCorridorMask

namespace DirectedFlowCutGap.CertifiedDensePaidExample

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open StoredCorridorCutMask (toCut)
open ExactFlowCutGap (efg)

private def raw (q : ℚ≥0) : BinaryRational.Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

def adjacency : Adjacency 4 := Vector.ofFn fun s => Vector.ofFn fun t => decide (s ≠ t)

def weights : Weights 4 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if s = t then BinaryRational.zero
  else if (s,t) = (0,1) then raw (1/128)
  else if (s,t) = (1,0) then BinaryRational.one
  else raw (1/2)

private theorem originalCell (s t : Fin 4) : originalWeight adjacency weights (s,t) =
    if s = t then 0 else if (s,t) = (0,1) then 1/128 else if (s,t) = (1,0) then 1 else 1/2 := by
  by_cases diagonal : s = t
  · simp [originalWeight, adjacency, diagonal]
  · by_cases tiny : (s,t) = (0,1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj tiny
      simp [originalWeight, RationalEdgeDecomposition.weightQ, BinaryFractionalWalkOracle.decodeCost,
        RationalEdgeThresholds.cost, adjacency, weights, raw]
    · by_cases unit : (s,t) = (1,0)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj unit
        simp [originalWeight, RationalEdgeDecomposition.weightQ, BinaryFractionalWalkOracle.decodeCost,
          RationalEdgeThresholds.cost, adjacency, weights, RawNonnegativeRational.Code.value, RawNonnegativeRational.Code.one]
      · have notTiny : ¬ (s = 0 ∧ t = 1) := fun both => tiny (Prod.ext both.1 both.2)
        have notUnit : ¬ (s = 1 ∧ t = 0) := fun both => unit (Prod.ext both.1 both.2)
        simp [originalWeight, RationalEdgeDecomposition.weightQ, BinaryFractionalWalkOracle.decodeCost,
          RationalEdgeThresholds.cost, adjacency, weights, diagonal, notTiny, notUnit, raw]

private theorem originalMass : originalTotal adjacency weights = 769/128 := by
  unfold originalTotal
  rw [Fintype.sum_prod_type]
  simp only [originalCell]
  norm_num [Fin.sum_univ_succ]

private theorem aboveUnit : 1 < originalTotal adjacency weights := by
  rw [originalMass]
  norm_num

/-- The concrete dense graph certifies a single original cut. The proof uses
only the graph's dimension and original mass to establish program acceptance. -/
theorem dense_certificate : ∃ mask, (CertifiedPaidCorridorMask.tryMask adjacency weights).1 = some mask ∧
    Good adjacency weights (toCut mask) ∧ ∀ e ∈ toCut mask, (1 : ℝ) ≤
      16 * (originalWeight adjacency weights e : ℝ) *
        (efg 4 (totalEdgeWeight (graph adjacency) (RationalEdgeThresholds.weights weights)) : ℝ) := by
  have result := CertifiedPaidCorridorMask.tryMask_complete_of_above_unit adjacency weights (by decide) aboveUnit
  cases output : (CertifiedPaidCorridorMask.tryMask adjacency weights).1 with
  | none => simp [output] at result
  | some mask =>
    exact ⟨mask, rfl, CertifiedPaidCorridorMask.tryMask_sound adjacency weights output⟩

end DirectedFlowCutGap.CertifiedDensePaidExample
