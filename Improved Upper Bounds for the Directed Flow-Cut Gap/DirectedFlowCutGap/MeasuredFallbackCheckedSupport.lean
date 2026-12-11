import DirectedFlowCutGap.MeasuredFallbackEndpointMask
import DirectedFlowCutGap.MeasuredFallbackSupport
import DirectedFlowCutGap.BinaryVectorAccess
import DirectedFlowCutGap.MeasuredDirectDemandMask

/-! Prepare zero arcs and positive nonloops together. The binary endpoint
counter consumes the same stored nonloop flags. -/
namespace DirectedFlowCutGap.MeasuredFallbackCheckedSupport

open scoped NNRat
open BinaryArithmetic (Bits value)
open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childCeiling childBudget_le)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalWeight)
open MeasuredUnitBudgetPreparation (arcFraction_value)
open MeasuredCommonArcs (maskSupport)

private def inspect {n : Nat} (A : Adjacency n) (w : Weights n) (s t : Fin n) : (Bool × Bool) × Nat :=
  let actual := BinaryVectorAccess.readMatrix A s t
  if actual.1 then
    let weight := BinaryVectorAccess.readMatrix w s t
    let tested := BinaryRational.isZero weight.1
    if tested.1 then ((true,false),actual.2+weight.2+tested.2+2)
    else
      let loop := MeasuredDirectDemandMask.labelEq s t
      ((false,!loop.1),actual.2+weight.2+tested.2+loop.2+3)
  else ((true,false),actual.2+1)

private theorem inspect_value {n : Nat} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    (inspect A w s t).1.1 = decide (originalWeight A w (s,t)=0) ∧
      (inspect A w s t).1.2 = decide (s ≠ t ∧ 0 < originalWeight A w (s,t)) := by
  have field := arcFraction_value A w (s,t)
  unfold MeasuredUnitBudgetPreparation.arcFraction at field
  by_cases present : A[s.val][t.val] = true
  · simp only [present,ite_true] at field
    have tested : (BinaryRational.isZero w[s.val][t.val]).1=true ↔ originalWeight A w (s,t)=0 := by
      rw [BinaryRational.isZero_decode,← RawNonnegativeRational.Code.value_eq_zero,field]
    simp only [inspect,BinaryVectorAccess.readMatrix_value,present,ite_true]
    by_cases zero : originalWeight A w (s,t)=0
    · simp [tested.mpr zero,zero]
    · have nonzero : (BinaryRational.isZero w[s.val][t.val]).1 = false := Bool.eq_false_iff.mpr (fun h => zero (tested.mp h))
      simp only [nonzero,Bool.false_eq_true,ite_false,MeasuredDirectDemandMask.labelEq_value]
      by_cases same : s=t
      · subst s
        simp [zero]
      · simp [same,zero,pos_iff_ne_zero]
  · have absent : A[s.val][t.val] = false := Bool.eq_false_iff.mpr present
    simp only [absent,ite_false,Bool.false_eq_true,BinaryRational.decode_zero,RawNonnegativeRational.Code.value_zero] at field
    simp [inspect,absent,← field]

private def cellBudget (n width : Nat) : Nat :=
  4*BinaryVectorAccess.budget width+4*(width+1)+MeasuredDirectDemandMask.comparisonCap n+3

private theorem inspect_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (s t : Fin n)
    (dim : n.size ≤ width) (fit : StoredBounded w[s.val][t.val] width) :
    (inspect A w s t).2 ≤ cellBudget n width := by
  let present := BinaryVectorAccess.readMatrix A s t
  let weight := BinaryVectorAccess.readMatrix w s t
  have checked : present.2 ≤ 2*BinaryVectorAccess.budget width :=
    BinaryVectorAccess.readMatrix_paid A s t dim dim
  have loaded : weight.2 ≤ 2*BinaryVectorAccess.budget width :=
    BinaryVectorAccess.readMatrix_paid w s t dim dim
  have stored : StoredBounded weight.1 width := by simpa [weight] using fit
  have zero := BinaryRational.isZero_charge stored
  have loop := MeasuredDirectDemandMask.labelEq_paid s t
  change (if present.1 then
      if (BinaryRational.isZero weight.1).1 then ((true,false),present.2+weight.2+(BinaryRational.isZero weight.1).2+2)
      else ((false,!(MeasuredDirectDemandMask.labelEq s t).1),
        present.2+weight.2+(BinaryRational.isZero weight.1).2+(MeasuredDirectDemandMask.labelEq s t).2+3)
      else ((true,false),present.2+1)).2 ≤ cellBudget n width
  unfold cellBudget
  split
  · split <;> simp only <;> omega
  · exact (Nat.add_le_add_right checked 1).trans (by omega)

structure Data (n : Nat) where
  zero : Finset (Edge n)
  nonloops : Adjacency n
  work : Nat

private def row {n : Nat} (A : Adjacency n) (w : Weights n) (s : Fin n) :=
  runWithChildWork (fun t => let cell := inspect A w s t; ((cell.1,0),cell.2))

private def graphFlags {n : Nat} (A : Adjacency n) (w : Weights n) :=
  runWithChildWork (fun s => let built := row A w s; ((built.1.1,0),built.2))

def buildWithFlags {n : Nat} (A : Adjacency n) (w : Weights n) : Data n × Adjacency n :=
  let all := graphFlags A w
  let fields := all.1.1
  let zero := fields.map (fun cells => cells.map Prod.fst)
  let nonloops := fields.map (fun cells => cells.map Prod.snd)
  (⟨maskSupport zero,nonloops,all.2+6*n*n+4⟩,zero)

def build {n : Nat} (A : Adjacency n) (w : Weights n) : Data n := (buildWithFlags A w).1

theorem flags_value {n : Nat} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    (buildWithFlags A w).2[s.val][t.val] = decide (originalWeight A w (s,t)=0) := by
  simp only [buildWithFlags,Vector.getElem_map,graphFlags,row,runWithChildWork_value,
    Vector.getElem_ofFn,(inspect_value A w s t).1]

theorem build_zero {n : Nat} (A : Adjacency n) (w : Weights n) :
    (build A w).zero = (MeasuredFallbackSupport.build A w).zero := by
  rw [MeasuredFallbackSupport.build_zero]
  ext e
  rcases e with ⟨s,t⟩
  simp only [build,buildWithFlags,MeasuredCommonArcs.mem_maskSupport,Vector.getElem_map,graphFlags,row,
    runWithChildWork_value,Vector.getElem_ofFn,(inspect_value A w s t).1,
    decide_eq_true_eq,Finset.mem_filter,Finset.mem_univ,true_and]

theorem build_nonloops {n : Nat} (A : Adjacency n) (w : Weights n) :
    maskSupport (build A w).nonloops = (MeasuredFallbackSupport.build A w).nonloops := by
  rw [MeasuredFallbackSupport.build_nonloops]
  ext e
  rcases e with ⟨s,t⟩
  simp only [build,buildWithFlags,MeasuredCommonArcs.mem_maskSupport,Vector.getElem_map,graphFlags,row,
    runWithChildWork_value,Vector.getElem_ofFn,(inspect_value A w s t).2,
    decide_eq_true_eq,Finset.mem_filter,Finset.mem_univ,true_and]

def budget (n width : Nat) : Nat :=
  childCeiling n 0 (childCeiling n 0 (cellBudget n width))+6*n*n+4

theorem build_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (dim : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (build A w).work ≤ budget n width := by
  have rowFee (s : Fin n) : (row A w s).2 ≤ childCeiling n 0 (cellBudget n width) :=
    (runWithChildWork_paid (cap := 0) (childCap := cellBudget n width) _ (fun _ => le_rfl)
      (fun t => inspect_paid A w s t dim (fit (s,t)))).trans (childBudget_le n 0 _)
  have allFee : (graphFlags A w).2 ≤ childCeiling n 0 (childCeiling n 0 (cellBudget n width)) :=
    (runWithChildWork_paid (cap := 0) (childCap := childCeiling n 0 (cellBudget n width))
      (fun s => let built := row A w s; ((built.1.1,0),built.2))
      (fun _ => le_rfl) rowFee).trans (childBudget_le n 0 _)
  exact Nat.add_le_add_right (Nat.add_le_add_right allFee _) _

def cap {n : Nat} (support : Data n) : Bits × Nat :=
  MeasuredFallbackEndpointMask.run support.nonloops

theorem cap_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    value (cap (build A w)).1 = RationalInstanceEdgeFactor.endpointCap A w := by
  rw [cap,(MeasuredFallbackEndpointMask.run_spec _).1,build_nonloops]
  exact MeasuredFallbackSupport.build_cap A w

theorem cap_paid {n : Nat} (support : Data n) :
    (cap support).2 ≤ MeasuredFallbackEndpointMask.budget n :=
  (MeasuredFallbackEndpointMask.run_spec _).2.2

end DirectedFlowCutGap.MeasuredFallbackCheckedSupport
