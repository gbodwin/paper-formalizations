import DirectedFlowCutGap.SortedHeavyResidual

/-! Run the established measured residual sampler before lifting the
reached cut. The literal suffix and the sampler's own fee are preserved. -/
namespace DirectedFlowCutGap.SortedHeavyResidual

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open AutomaticMeteredLabels (labels)
open LabelledSurplusDraw (build)

private def joinDraw {n : Nat} (H : Finset (Edge n)) (drawn : Draw n) : Draw n :=
  drawn.map fun ((cut, fee), tape) => ((cut.map (· ∪ H), fee), tape)

private theorem selected {n : Nat} (H : Finset (Edge n))
    (family : Fin (2*n) → Finset (Edge n)) (trials : Nat) (tape : Bits) :
    EncodedSolverBits.run (BinaryFamilySampler.chooseAt (fun i => family i ∪ H) trials) tape =
      joinDraw H (EncodedSolverBits.run (BinaryFamilySampler.chooseAt family trials) tape) := by
  have mapped : (List.ofFn family).map (· ∪ H) = List.ofFn (fun i => family i ∪ H) :=
    List.map_ofFn ..
  rw [BinaryFamilySampler.chooseAt_eq, BinaryFamilySampler.chooseAt_eq,
    ← mapped, BinaryFamilySampler.choose_map, EncodedSolverBits.run_map]
  rfl

def selectedDraw {n width : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits)
    (positive : 1 ≤ width) (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    Option (Draw n) :=
  if 4 ≤ n ∧ 1 < RationalEdgeDecomposition.originalTotal A w then
    let residualDraw := AutomaticSortedLabels.typedDraw (residual A w) w trials tape positive fits
    residualDraw.1.map (joinDraw (paidArcs A w))
  else none

theorem selected_value {n width : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits)
    (positive : 1 ≤ width) (size : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    selectedDraw A w trials tape positive fits = draw A w trials tape := by
  by_cases band : 4 ≤ n ∧ 1 < RationalEdgeDecomposition.originalTotal A w
  · rw [selectedDraw, ite_eq_left band]
    dsimp only
    rw [(AutomaticSortedLabels.typed_spec (residual A w) w trials tape positive size fits).1]
    unfold draw accepted LocalSpanDraw.drawSorted
    simp only [decide_eq_true band, Bool.true_and]
    split
    · exact congrArg some
        (selected (paidArcs A w) (build (residual A w) w (labels (residual A w))) trials tape).symm
    · rfl
  · simp only [selectedDraw, ite_eq_right band, draw, accepted, decide_eq_false_iff_not.mpr band,
      Bool.false_and, Bool.false_eq_true, ite_false]

end DirectedFlowCutGap.SortedHeavyResidual
