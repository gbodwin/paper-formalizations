import DirectedFlowCutGap.MeasuredUnitBudgetPreparation
import DirectedFlowCutGap.RationalOriginalEdgeFamily
import DirectedFlowCutGap.StoredCorridorCandidates
import DirectedFlowCutGap.BinaryVectorAccess

/-! Use stored exclusion flags to prepare the original fallback corridor.
The reached input reads pay their binary index checks. -/
namespace DirectedFlowCutGap.MeasuredFallbackLightMask

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalWeight)
open MeasuredUnitBudgetPreparation (arcFraction arcFraction_value arcFraction_stored)

private def inspect {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction)
    (e : Edge n) : Bool × Nat :=
  let present := BinaryVectorAccess.readMatrix A e.1 e.2
  let weight := if present.1 then BinaryVectorAccess.readMatrix w e.1 e.2
    else (BinaryRational.zero,0)
  let checked := BinaryRational.le cutoff weight.1
  (!checked.1,present.2+weight.2+checked.2+4)

private theorem readWeight_value {n : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    (if (BinaryVectorAccess.readMatrix A e.1 e.2).1 then BinaryVectorAccess.readMatrix w e.1 e.2
      else (BinaryRational.zero,0)).1 = arcFraction A w e := by
  simp only [BinaryVectorAccess.readMatrix_value,arcFraction]
  split <;> simp only [BinaryVectorAccess.readMatrix_value]

private theorem inspect_value {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction)
    (e : Edge n) :
    (inspect A w cutoff e).1 = decide (originalWeight A w e < (decode cutoff).value) := by
  apply Bool.eq_iff_iff.mpr
  simp only [inspect,readWeight_value,Bool.not_eq_true',Bool.eq_false_iff,BinaryRational.le_decode,
    ne_eq,RawNonnegativeRational.Code.le_eq_true,arcFraction_value,not_le,decide_eq_true_eq]

private def cellBudget (width : Nat) : Nat := 4*BinaryVectorAccess.budget width+2048*(width+1)^2+4

private theorem inspect_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction)
    (e : Edge n) (positive : 1 ≤ width) (dim : n.size ≤ width)
    (fit : StoredBounded w[e.1.val][e.2.val] width) (cutoffFit : StoredBounded cutoff width) :
    (inspect A w cutoff e).2 ≤ cellBudget width := by
  let present := BinaryVectorAccess.readMatrix A e.1 e.2
  let weight := if present.1 then BinaryVectorAccess.readMatrix w e.1 e.2
    else (BinaryRational.zero,0)
  have tests : present.2 ≤ 2*BinaryVectorAccess.budget width :=
    BinaryVectorAccess.readMatrix_paid A e.1 e.2 dim dim
  have load : weight.2 ≤ 2*BinaryVectorAccess.budget width := by
    unfold weight
    split
    · exact BinaryVectorAccess.readMatrix_paid w e.1 e.2 dim dim
    · exact Nat.zero_le _
  have weightFit : StoredBounded weight.1 width := by
    rw [show weight.1 = arcFraction A w e from readWeight_value A w e]
    exact arcFraction_stored A w e positive fit
  have compare := BinaryRational.le_charge cutoffFit weightFit
  change present.2+weight.2+(BinaryRational.le cutoff weight.1).2+4 ≤ cellBudget width
  unfold cellBudget
  omega

def build {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) : Adjacency n × Nat :=
  MeasuredDirectDemandMask.table (fun s t => inspect A w cutoff (s,t))

theorem build_flags {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction)
    (s t : Fin n) :
    (build A w cutoff).1[s.val][t.val] = decide (originalWeight A w (s,t) < (decode cutoff).value) := by
  rw [build,MeasuredDirectDemandMask.table_cell,inspect_value]

def budget (n width : Nat) : Nat := MeasuredDirectDemandMask.tableBudget n (cellBudget width)

theorem build_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction)
    (positive : 1 ≤ width) (dim : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (cutoffFit : StoredBounded cutoff width) :
    (build A w cutoff).2 ≤ budget n width := by
  exact MeasuredDirectDemandMask.table_paid _ (fun s t =>
    inspect_paid A w cutoff (s,t) positive dim (fit (s,t)) cutoffFit)

def prepare {n : Nat} (A : Adjacency n) (w : Weights n) (D : List (Edge n)) (cutoff : Fraction) :
    List (Edge n) × Nat :=
  let built := build A w cutoff
  let scanned := StoredCorridorCandidates.buildReversedMasked A D built.1
  (scanned.1,built.2+scanned.2)

theorem prepare_exact {n k : Nat} (A : Adjacency n) (w : Weights n) (D : List (Edge n))
    (cutoff : Fraction) (factor : ℚ≥0) (exactCutoff : (decode cutoff).value = RationalOriginalEdgeFamily.floor k factor) :
    (prepare A w D cutoff).1 =
      (RationalExactEdgeOracle.allowedCorridorArcs A D (RationalOriginalEdgeFamily.light A w factor k)).reverse := by
  refine StoredCorridorCandidates.buildReversedMasked_value A D (build A w cutoff).1 _ ?_
  intro s t
  rw [build_flags,exactCutoff]
  simp only [RationalOriginalEdgeFamily.light,Finset.mem_filter,Finset.mem_univ,true_and]

theorem prepare_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (D : List (Edge n))
    (cutoff : Fraction) (positive : 1 ≤ width) (dim : n.size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) (cutoffFit : StoredBounded cutoff width) :
    (prepare A w D cutoff).2 ≤ budget n width+StoredCorridorCandidates.maskedReversedBudget n D.length :=
  Nat.add_le_add (build_paid A w cutoff positive dim fit cutoffFit)
    (StoredCorridorCandidates.buildReversedMasked_paid A D (build A w cutoff).1)

end DirectedFlowCutGap.MeasuredFallbackLightMask
