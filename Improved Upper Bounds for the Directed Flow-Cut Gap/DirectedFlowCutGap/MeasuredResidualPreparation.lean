import DirectedFlowCutGap.MeasuredHeavyMask
import DirectedFlowCutGap.MeasuredNormalizedSurplus

/-! The measured original-frame residual preparation returns an indexed
paid mask and the ordered residual quota family. Lifting its members
through the paid mask is separate from building the residual family. -/
namespace DirectedFlowCutGap.MeasuredResidualPreparation

open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalNearUnitEdgeFamily (mandatory)
open MeasuredCommonArcs (maskSupport)
open HeavyResidualSurplusQuota (heavy remove)
open NormalizedSurplusQuota (Band)

abbrev Prepared (n : Nat) := Adjacency n × List (Finset (Edge n))

def prepare {n : Nat} (A : Adjacency n) (w : Weights n) : Option (Prepared n) × Nat :=
  let paid := MeasuredHeavyMask.scan A w
  let residual := MeasuredNormalizedSurplus.prepare paid.1.2 w
  (residual.1.map (paid.1.1, ·), paid.2 + residual.2 + 3)

def budget (n width : Nat) : Nat :=
  MeasuredHeavyMask.budget n width + MeasuredNormalizedSurplus.budget n width + 3

def admitted {n : Nat} (A : Adjacency n) (w : Weights n) : Prop :=
  let residual := remove A (heavy A w)
  Band n (originalTotal residual w) (mandatory residual w).card

instance {n : Nat} (A : Adjacency n) (w : Weights n) : Decidable (admitted A w) :=
  inferInstanceAs (Decidable (Band n (originalTotal (remove A (heavy A w)) w)
    (mandatory (remove A (heavy A w)) w).card))

theorem prepare_spec {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let paid := MeasuredHeavyMask.scan A w
    let residual := remove A (heavy A w)
    maskSupport paid.1.1 = heavy A w ∧
      (prepare A w).1 =
        (if admitted A w then some (paid.1.1, NormalizedSurplusQuota.cuts residual w) else none) ∧
      (prepare A w).2 ≤ budget n width := by
  let paid := MeasuredHeavyMask.scan A w
  let residual := remove A (heavy A w)
  obtain ⟨support, exactGraph, scanCost⟩ := MeasuredHeavyMask.scan_spec A w fit
  obtain ⟨family, cost⟩ := MeasuredNormalizedSurplus.prepare_spec paid.1.2 w one size fit
  have source :
      (MeasuredNormalizedSurplus.prepare paid.1.2 w).1 =
        (if admitted A w then some (NormalizedSurplusQuota.cuts residual w) else none) := by
    refine family.trans ?_
    rw [exactGraph]
    rfl
  refine ⟨support, ?_, Nat.add_le_add_right (Nat.add_le_add scanCost cost) 3⟩
  change (MeasuredNormalizedSurplus.prepare paid.1.2 w).1.map (paid.1.1, ·) = _
  rw [source]
  split <;> rfl

end DirectedFlowCutGap.MeasuredResidualPreparation
