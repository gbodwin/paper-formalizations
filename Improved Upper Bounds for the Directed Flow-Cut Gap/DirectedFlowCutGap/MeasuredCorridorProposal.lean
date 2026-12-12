import DirectedFlowCutGap.MeasuredCorridorProposalPrice
import DirectedFlowCutGap.RationalClippedThresholdDistance
import DirectedFlowCutGap.MeasuredGroupedCutMask
import DirectedFlowCutGap.MeasuredDirectDemandClosure
import DirectedFlowCutGap.RawWeightedMasses

/-! A shared proposal mask feeds the arc test, residual closure and binary
price comparison. The input list is supplied in edge coordinates. -/
namespace DirectedFlowCutGap.MeasuredCorridorProposal

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph adjacent adjacent_value)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights demands)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalClippedThresholdDistance (rows prepareRows demandsPrepared)
open MeasuredDirectDemandClosure (packedChecks packedChecksBudget)
open NNRatStoredBounds (Bounded)

private def actual {n : ℕ} (A mask : Adjacency n) : Bool × ℕ :=
  let check := fun e : Edge n =>
    let bit := adjacent mask e.1 e.2
    let arc := adjacent A e.1 e.2
    (!bit.1 || arc.1,bit.2+arc.2+4)
  let checks := (RetainedTapeInput.allPairs n).map check
  (checks.all Prod.fst,(checks.map Prod.snd).sum)

private theorem actual_value {n : ℕ} (A : Adjacency n) (X : Finset (Edge n)) :
    (actual A (DirectDemandWire.mask X)).1 = true ↔ X ⊆ graphEdges (graph A) := by
  simp only [actual,List.all_eq_true,List.forall_mem_map,RetainedTapeInput.mem_allPairs,
    forall_true_left,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro ready e selected
    apply (mem_graphEdges _ _).mpr
    exact (adjacent_value A e.1 e.2).mp ((ready e).resolve_left (by
      simp [adjacent,EncodedArrayStorage.readCallback,DirectDemandWire.mask,selected]))
  · intro good e
    by_cases selected : e ∈ X
    · exact Or.inr ((adjacent_value A e.1 e.2).mpr ((mem_graphEdges _ _).mp (good selected)))
    · exact Or.inl (by simp [adjacent,EncodedArrayStorage.readCallback,DirectDemandWire.mask,selected])

private theorem actual_paid {n : ℕ} (A mask : Adjacency n) :
    (actual A mask).2 ≤ n*n*40 := by
  simp [actual,adjacent,EncodedArrayStorage.readCallback,Function.comp_def,
    RetainedTapeInput.allPairs]

def prepare {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Edge n) × ℕ :=
  let distances := prepareRows A w
  let pairs := demandsPrepared distances.1
  (pairs.1,distances.2+pairs.2)

theorem prepare_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (prepare A w).1 = demands A w :=
  (RationalClippedThresholdDistance.demandsPrepared_value (rows A w)).trans
    (RationalClippedThresholdDistance.thresholdDemands_eq A w)

def preparationBudget (n B : ℕ) : ℕ :=
  n*CachedDistanceTable.columnWork n B+n+1+(n*n*(2048*(n*(B+2)+2)^2+7)+1)

theorem prepare_paid {n B : ℕ} (A : Adjacency n) (w : Weights n)
    (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] B) :
    (prepare A w).2 ≤ preparationBudget n B := by
  apply Nat.add_le_add (RationalClippedThresholdDistance.prepareRows_paid A w fits)
  change (demandsPrepared (rows A w)).2 ≤ n*n*(2048*(n*(B+2)+2)^2+7)+1
  simpa only [Nat.add_assoc] using RationalClippedThresholdDistance.demandsPrepared_paid (rows A w)
    (by omega : 1 ≤ n*(B+2)+1) (RationalClippedThresholdDistance.preparedRows_width A w fits)

def checkOn {n : ℕ} (A : Adjacency n) (w : Weights n) (D : List (Edge n))
    (a : ℕ) (c : Edge n → ℚ≥0) (edges : List (Edge n)) : Bool × ℕ :=
  let mask := MeasuredGroupedCutMask.mask edges
  let valid := actual A mask.1
  let separated := packedChecks A D mask.1
  let priced := MeasuredCorridorProposalPrice.check (originalWeight A w) c a mask.1
  (valid.1 && separated.1 && priced.1,mask.2+valid.2+separated.2+priced.2+6)

theorem checkOn_value {n : ℕ} (A : Adjacency n) (w : Weights n) (a : ℕ)
    (c : Edge n → ℚ≥0) (edges : List (Edge n)) :
    (checkOn A w (prepare A w).1 a c edges).1 =
      RationalCheckedCorridorOracle.validate A w a c edges.toFinset := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkOn,prepare_value,MeasuredGroupedCutMask.mask_value,Bool.and_eq_true,
    actual_value,MeasuredDirectDemandClosure.packedChecks_value,MeasuredDirectDemandClosure.checks_value,
    MeasuredCorridorProposalPrice.check_value,decide_eq_true_eq,
    RationalCheckedCorridorOracle.validate_iff,Good]

def budget (n B : ℕ) : ℕ :=
  MeasuredGroupedCutMask.maskBudget n+n*n*40+packedChecksBudget n (n*n)+
    MeasuredCorridorProposalPrice.budget n B+6

theorem checkOn_paid {n B : ℕ} (A : Adjacency n) (w : Weights n) (a : ℕ)
    (c : Edge n → ℚ≥0) (edges : List (Edge n)) (count : edges.length ≤ n*n)
    (weightsFit : ∀ e, Bounded (originalWeight A w e) B)
    (pricesFit : ∀ e, Bounded (c e) B) (factorFit : a.size ≤ B) :
    (checkOn A w (prepare A w).1 a c edges).2 ≤ budget n B := by
  have pairCap : (prepare A w).1.length ≤ n*n :=
    RationalClippedThresholdDistance.demandsPrepared_length_le (rows A w)
  have closure := (MeasuredDirectDemandClosure.packedChecks_paid A (prepare A w).1
    (MeasuredGroupedCutMask.mask edges).1).trans
      (MeasuredDirectDemandClosure.packedChecksBudget_mono le_rfl pairCap)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (MeasuredGroupedCutMask.mask_paid edges count) (actual_paid A _)) closure)
      (MeasuredCorridorProposalPrice.check_paid _ _ _ _ weightsFit pricesFit factorFit)) _

end DirectedFlowCutGap.MeasuredCorridorProposal
