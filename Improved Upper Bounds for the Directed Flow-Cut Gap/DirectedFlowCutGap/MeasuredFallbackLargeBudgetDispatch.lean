import DirectedFlowCutGap.MeasuredFallbackResidualDispatch
import DirectedFlowCutGap.MeasuredFallbackLargeBudgetCheck

/-! Measure the remaining large-budget decision in the literal fallback.
The test reuses the stored original mass and factor certificate and runs
only after the short, singleton, and residual branches decline. -/
namespace DirectedFlowCutGap.MeasuredFallbackLargeBudgetDispatch

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)
open MeasuredFallbackResidualDispatch (select selectWithBudget selectWithBudget_value selectWithBudget_paid)
open MeasuredFallbackLargeBudgetCheck (withOriginal budgetAt)

private def reached {n : Nat} (A : Adjacency n) (w : Weights n)
    (checked : MeasuredFallbackResidualGuard.Result n) : Result n × Nat :=
  selectWithBudget A w checked (fun _ => withOriginal n checked.original)

private theorem reached_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (reached A w (MeasuredFallbackResidualGuard.run A w)).1 =
      select A w (MeasuredFallbackResidualGuard.run A w) := by
  apply selectWithBudget_value
  rw [MeasuredFallbackResidualGuard.run_original]
  exact MeasuredFallbackLargeBudgetCheck.withOriginal_value A w

private theorem reached_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (reached A w (MeasuredFallbackResidualGuard.run A w)).2 ≤ budgetAt n width := by
  apply selectWithBudget_paid
  rw [MeasuredFallbackResidualGuard.run_original]
  exact MeasuredFallbackLargeBudgetCheck.withOriginal_paid A w one size fit

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  let short := MeasuredFallbackShortGuard.prepare A w
  match short.1 with
  | some result => (result,short.2)
  | none =>
    let residual := MeasuredFallbackResidualGuard.run A w
    let chosen := reached A w residual
    (chosen.1.cuts,short.2+residual.work+chosen.1.recorded+chosen.2)

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).1 = RationalOriginalEdgeSampler.cuts A w := by
  rw [← MeasuredFallbackResidualDispatch.cuts_value]
  cases short : (MeasuredFallbackShortGuard.prepare A w).1
  · simp only [cuts,MeasuredFallbackResidualDispatch.cuts,short,reached_value]
  · simp only [cuts,MeasuredFallbackResidualDispatch.cuts,short]

theorem cuts_delta {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cuts A w).2 ≤ (MeasuredFallbackResidualDispatch.cuts A w).2+budgetAt n width := by
  cases short : (MeasuredFallbackShortGuard.prepare A w).1
  · simp only [cuts,MeasuredFallbackResidualDispatch.cuts,short,reached_value]
    exact Nat.add_le_add_left (reached_paid A w one size fit) _
  · simp only [cuts,MeasuredFallbackResidualDispatch.cuts,short,Nat.le_add_right]

def drawSource (source tape : Bits) :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork (fun A w => cuts A w) source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ cuts_value

theorem drawSource_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    (drawSource source tape).2=0 := by
  simp only [drawSource,MeasuredGuardedAlignedDraw.drawSourceWithWork,
    MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,invalid,Option.map_none]

def sourceBudget (length : Nat) : Nat :=
  MeasuredFallbackResidualDispatch.sourceBudget length+budgetAt length (length+1)

theorem cuts_source_paid {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (cuts A w).2 ≤ sourceBudget source.length := by
  obtain ⟨dimension,fields⟩ := MeasuredRescaleWire.unpack_fields decoded
  have size : n.size ≤ source.length+1 :=
    (Nat.size_le.mpr n.lt_two_pow_self).trans (dimension.trans (Nat.le_succ _))
  have fit (e : Edge n) : StoredBounded w[e.1.val][e.2.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono (fields e.1 e.2) (Nat.le_succ _)
  have prior := MeasuredFallbackResidualDispatch.cuts_source_paid decoded
  have charged := MeasuredFallbackLargeBudgetCheck.budgetAt_mono dimension (Nat.le_refl (source.length+1))
  exact (cuts_delta A w (Nat.le_add_left 1 source.length) size fit).trans (Nat.add_le_add prior charged)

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

end DirectedFlowCutGap.MeasuredFallbackLargeBudgetDispatch
