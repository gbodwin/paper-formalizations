import DirectedFlowCutGap.MeasuredFallbackBudgetDispatch
import DirectedFlowCutGap.MeasuredFallbackResidualGuard

/-! Feed the checked singleton and residual-budget decisions into the
literal fallback. The large-budget test retains its earlier behavior. -/
namespace DirectedFlowCutGap.MeasuredFallbackResidualDispatch

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)

def selectWithBudget {n : Nat} (A : Adjacency n) (w : Weights n)
    (checked : MeasuredFallbackResidualGuard.Result n) (large : Unit → Bool × Nat) : Result n × Nat :=
  match checked.singleton with
  | some cut => (⟨[cut],0,0,0,0⟩,0)
  | none =>
    if checked.useResidual then (MeasuredFallbackBisectionConstruction.processed A w,0)
    else
      let choice := large ()
      let result := if choice.1 then MeasuredFallbackBisectionConstruction.processed A w
        else MeasuredFallbackBisectionConstruction.ordinary A w
      (result,choice.2)

def select {n : Nat} (A : Adjacency n) (w : Weights n)
    (checked : MeasuredFallbackResidualGuard.Result n) : Result n :=
  (selectWithBudget A w checked (fun _ => (RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w,0))).1

theorem selectWithBudget_value {n : Nat} (A : Adjacency n) (w : Weights n)
    (checked : MeasuredFallbackResidualGuard.Result n) (large : Unit → Bool × Nat)
    (same : (large ()).1 = RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w) :
    (selectWithBudget A w checked large).1 = select A w checked := by
  cases found : checked.singleton with
  | some cut => simp only [select,selectWithBudget,found]
  | none =>
    by_cases reached : checked.useResidual = true
    · simp only [select,selectWithBudget,found,ite_eq_left reached]
    · simp only [select,selectWithBudget,found,ite_eq_right reached,same]

theorem selectWithBudget_paid {n cap : Nat} (A : Adjacency n) (w : Weights n)
    (checked : MeasuredFallbackResidualGuard.Result n) (large : Unit → Bool × Nat)
    (paid : (large ()).2 ≤ cap) : (selectWithBudget A w checked large).2 ≤ cap := by
  dsimp only [selectWithBudget]
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · exact paid

private theorem select_value {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    select A w (MeasuredFallbackResidualGuard.run A w) = MeasuredFallbackBudgetDispatch.afterShort A w := by
  let checked := MeasuredFallbackResidualGuard.run A w
  obtain ⟨singleton,fallback⟩ := MeasuredFallbackResidualGuard.run_shape A w fit
  cases found : checked.singleton with
  | some cut =>
    have old : RationalResidualGuardedEdgeFamily.singleton A w = some cut := singleton.symm.trans found
    change select A w checked = _
    simp only [select,selectWithBudget,MeasuredFallbackBudgetDispatch.afterShort,found,old]
  | none =>
    have old : RationalResidualGuardedEdgeFamily.singleton A w = none := singleton.symm.trans found
    have decision : checked.useResidual = RationalResidualGuardedEdgeFamily.useResidualBudget A w := fallback found
    change select A w checked = _
    simp only [select,selectWithBudget,MeasuredFallbackBudgetDispatch.afterShort,found,old,decision]
    split <;> rfl

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  let short := MeasuredFallbackShortGuard.prepare A w
  match short.1 with
  | some cuts => (cuts,short.2)
  | none =>
    let checked := MeasuredFallbackResidualGuard.run A w
    let chosen := select A w checked
    (chosen.cuts,short.2+checked.work+chosen.recorded)

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).1 = RationalOriginalEdgeSampler.cuts A w := by
  obtain ⟨_,_,_,fit⟩ := MeasuredFallbackBudgetDispatch.input_width w
  rw [← MeasuredFallbackBudgetDispatch.cuts_value]
  cases short : (MeasuredFallbackShortGuard.prepare A w).1
  · simp only [cuts,MeasuredFallbackBudgetDispatch.cuts,short,select_value A w fit]
  · simp only [cuts,MeasuredFallbackBudgetDispatch.cuts,short]

theorem cuts_delta {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cuts A w).2 ≤ (MeasuredFallbackBudgetDispatch.cuts A w).2+MeasuredFallbackResidualGuard.budget n width := by
  have paid := MeasuredFallbackResidualGuard.run_paid A w one size fit
  cases short : (MeasuredFallbackShortGuard.prepare A w).1
  · simp only [cuts,MeasuredFallbackBudgetDispatch.cuts,short,select_value A w fit]
    omega
  · simp only [cuts,MeasuredFallbackBudgetDispatch.cuts,short,Nat.le_add_right]

def drawSource (source tape : Bits) :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork (fun A w => cuts A w) source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ cuts_value

theorem drawSource_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    (drawSource source tape).2=0 := by
  simp only [drawSource,MeasuredGuardedAlignedDraw.drawSourceWithWork,
    MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,invalid,Option.map_none]

private def residualEnvelope (length : Nat) : Nat :=
  (Finset.range (length+1)).sup fun n => MeasuredFallbackResidualGuard.budget n (length+1)

def sourceBudget (length : Nat) : Nat :=
  MeasuredFallbackBudgetDispatch.sourceBudget length+residualEnvelope length

theorem cuts_source_paid {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (cuts A w).2 ≤ sourceBudget source.length := by
  obtain ⟨dimension,fields⟩ := MeasuredRescaleWire.unpack_fields decoded
  have size : n.size ≤ source.length+1 :=
    (Nat.size_le.mpr n.lt_two_pow_self).trans (dimension.trans (Nat.le_succ _))
  have fit (e : Edge n) : StoredBounded w[e.1.val][e.2.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono (fields e.1 e.2) (Nat.le_succ _)
  have covered : MeasuredFallbackResidualGuard.budget n (source.length+1) ≤ residualEnvelope source.length :=
    Finset.le_sup (f := fun vertices => MeasuredFallbackResidualGuard.budget vertices (source.length+1))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le dimension))
  have prior : (MeasuredFallbackBudgetDispatch.cuts A w).2 ≤
      MeasuredFallbackBudgetDispatch.sourceBudget source.length :=
    MeasuredFallbackBudgetDispatch.cuts_source_paid decoded
  unfold sourceBudget
  calc
    (cuts A w).2 ≤ (MeasuredFallbackBudgetDispatch.cuts A w).2+
        MeasuredFallbackResidualGuard.budget n (source.length+1) :=
      cuts_delta A w (Nat.le_add_left 1 source.length) size fit
    _ ≤ _ := Nat.add_le_add prior covered

theorem drawSource_paid (source tape : Bits) : (drawSource source tape).2 ≤ sourceBudget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    rw [drawSource_invalid decoded]
    exact Nat.zero_le _
  | some input =>
    rcases input with ⟨n,A,w⟩
    exact MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid (fun A w => cuts A w)
      (tape := tape) decoded (cuts_source_paid decoded)

theorem drawSource_total_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget source.length := by
  have charged := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← drawSource_value source tape] at charged
  exact Nat.add_le_add charged (drawSource_paid source tape)

end DirectedFlowCutGap.MeasuredFallbackResidualDispatch
