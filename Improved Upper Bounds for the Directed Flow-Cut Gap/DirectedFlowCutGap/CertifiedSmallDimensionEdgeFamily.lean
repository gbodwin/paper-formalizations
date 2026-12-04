import DirectedFlowCutGap.CertifiedPaidCorridorMask

/-! A single program selects a certified singleton when available and the
original-budget family otherwise. The original unit-budget branch fills the
only gap in the seventeen-vertex uniform horizon. -/
namespace DirectedFlowCutGap.CertifiedSmallDimensionEdgeFamily

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (toCut)
open ExactFlowCutGap (efg)

private theorem mask_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (CertifiedPaidCorridorMask.tryMaskBinary A w).1 = (CertifiedPaidCorridorMask.tryMask A w).1 := by
  rw [CertifiedPaidCorridorMask.tryMaskBinary_refines, CertifiedPaidCorridorMask.tryMaskFast_value]

def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  match (CertifiedPaidCorridorMask.tryMaskBinary A w).1 with
  | some mask => [toCut mask]
  | none => RationalOriginalEdgeSampler.cuts A w

theorem cuts_spec {n : ℕ} (A : Adjacency n) (w : Weights n) :
    let chosen := cuts A w
    0 < chosen.length ∧ (∀ X ∈ chosen, Good A w X) ∧
      ∀ e, (chosen.countP (fun X => decide (e ∈ X)) : ℝ) / (chosen.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  unfold cuts
  cases selected : (CertifiedPaidCorridorMask.tryMaskBinary A w).1 with
  | none =>
    obtain ⟨positive, valid, marginal⟩ := RationalOriginalEdgeSampler.cuts_spec A w
    refine ⟨positive, valid, fun e => (marginal e).trans ?_⟩
    gcongr
    norm_num
  | some mask =>
    obtain ⟨valid, marginal⟩ := CertifiedPaidCorridorMask.tryMask_sound A w
      ((mask_value A w).symm.trans selected)
    refine ⟨by simp, ?_, fun e => ?_⟩
    · intro X member
      rw [List.mem_singleton] at member
      exact member.symm ▸ valid
    · by_cases included : e ∈ toCut mask
      · simpa [included] using marginal e included
      · have nonnegative : (0 : ℝ) ≤
            16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by positivity
        simpa [included] using nonnegative

/-- This dimension range needs at most twice the vertex count, irrespective
of arc density or original total. The zero-vertex input has one empty cut. -/
theorem cuts_short {n : ℕ} (A : Adjacency n) (w : Weights n) (dimension : n ≤ 17) :
    (cuts A w).length ≤ max 1 (2*n) := by
  unfold cuts
  cases selected : (CertifiedPaidCorridorMask.tryMaskBinary A w).1 with
  | some mask => exact le_max_left ..
  | none =>
    have refused : (CertifiedPaidCorridorMask.tryMask A w).1 = none := (mask_value A w).symm.trans selected
    have unreachable : (CertifiedPaidCorridorMask.tryMask A w).1.isSome ≠ true := by simp [refused]
    have unit : originalTotal A w = 1 := by
      by_contra different
      rcases lt_or_gt_of_ne different with below | above
      · exact unreachable (CertifiedPaidCorridorMask.tryMask_complete_of_small_budget A w below)
      · exact unreachable (CertifiedPaidCorridorMask.tryMask_complete_of_above_unit A w dimension above)
    have vertices : 2 ≤ n := by
      by_contra! few
      exact unreachable (CertifiedPaidCorridorMask.tryMask_complete_of_size A w (by omega))
    exact (RationalOriginalEdgeSampler.cuts_unit A w vertices unit).2.trans (le_max_right ..)

end DirectedFlowCutGap.CertifiedSmallDimensionEdgeFamily
