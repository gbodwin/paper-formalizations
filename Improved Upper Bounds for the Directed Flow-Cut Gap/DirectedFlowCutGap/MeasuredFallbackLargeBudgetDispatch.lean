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
open MeasuredFallbackMassBackend (Backend checked)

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

private theorem reached_using {n : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n) :
    reached A w (MeasuredFallbackResidualGuard.runUsing backend A w) =
      reached A w (MeasuredFallbackResidualGuard.run A w) := by
  let checked := MeasuredFallbackResidualGuard.runUsing backend A w
  let old := MeasuredFallbackResidualGuard.run A w
  have decisions := MeasuredFallbackResidualGuard.runUsing_shape backend A w
  have chosen : checked.singleton = old.singleton := congrArg Prod.fst decisions
  have residual : checked.useResidual = old.useResidual := congrArg Prod.snd decisions
  have fields := MeasuredFallbackResidualMass.buildUsing_shape backend A w
  have mass : (MeasuredFallbackResidualMass.buildUsing backend A w).mass = (MeasuredFallbackResidualMass.build A w).mass :=
    congrArg (fun (tuple : BinaryRational.Fraction × Bool × Nat) => tuple.1) fields
  have lower : (MeasuredFallbackResidualMass.buildUsing backend A w).lower = (MeasuredFallbackResidualMass.build A w).lower :=
    congrArg (fun (tuple : BinaryRational.Fraction × Bool × Nat) => tuple.2.2) fields
  have originalMass : checked.original.mass = old.original.mass := by
    dsimp only [checked,old]
    rw [MeasuredFallbackResidualGuard.runUsing_original,MeasuredFallbackResidualGuard.run_original,mass]
  have originalLower : checked.original.lower = old.original.lower := by
    dsimp only [checked,old]
    rw [MeasuredFallbackResidualGuard.runUsing_original,MeasuredFallbackResidualGuard.run_original,lower]
  change reached A w checked = reached A w old
  simp only [reached,selectWithBudget,chosen,residual,withOriginal,originalMass,originalLower]
  rfl

private theorem reached_checked {n : Nat} (A : Adjacency n) (w : Weights n) :
    reached A w (MeasuredFallbackResidualGuard.runChecked A w) =
      reached A w (MeasuredFallbackResidualGuard.run A w) :=
  reached_using checked A w

def cutsWithShortUsing {n : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n)
    (short : Option (List (Finset (Edge n))) × Nat) : List (Finset (Edge n)) × Nat :=
  match short.1 with
  | some result => (result,short.2)
  | none =>
    let residual := MeasuredFallbackResidualGuard.runUsing backend A w
    let chosen := reached A w residual
    (chosen.1.cuts,short.2+residual.work+chosen.1.recorded+chosen.2)

def cutsWithShort {n : Nat} (A : Adjacency n) (w : Weights n)
    (short : Option (List (Finset (Edge n))) × Nat) : List (Finset (Edge n)) × Nat :=
  cutsWithShortUsing checked A w short

theorem cutsWithShortUsing_value {n : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n)
    (short : Option (List (Finset (Edge n))) × Nat)
    (same : short.1 = (MeasuredFallbackShortGuard.prepare A w).1) :
    (cutsWithShortUsing backend A w short).1 = (cuts A w).1 := by
  cases selected : (MeasuredFallbackShortGuard.prepare A w).1
  · simp only [cutsWithShortUsing,cuts,same,selected,reached_using]
  · simp only [cutsWithShortUsing,cuts,same,selected]

theorem cutsWithShortUsing_delta {n width cap : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n)
    (short : Option (List (Finset (Edge n))) × Nat)
    (same : short.1 = (MeasuredFallbackShortGuard.prepare A w).1) (paid : short.2 ≤ cap) (size : n.size ≤ width) :
    (cutsWithShortUsing backend A w short).2 ≤ (cuts A w).2+cap+2*backend.budget n width := by
  have addresses := MeasuredFallbackResidualGuard.runUsing_work backend A w size
  cases selected : (MeasuredFallbackShortGuard.prepare A w).1
  · simp only [cutsWithShortUsing,cuts,same,selected,reached_using]
    omega
  · simp only [cutsWithShortUsing,cuts,same,selected]
    omega

def cutsChecked {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  cutsWithShort A w (MeasuredFallbackShortGuard.prepare A w)

theorem cutsWithShort_value {n : Nat} (A : Adjacency n) (w : Weights n)
    (short : Option (List (Finset (Edge n))) × Nat)
    (same : short.1 = (MeasuredFallbackShortGuard.prepare A w).1) :
    (cutsWithShort A w short).1 = (cutsChecked A w).1 := by
  simp only [cutsWithShort,cutsWithShortUsing,cutsChecked,same]
  split <;> rfl

theorem cutsWithShort_delta {n cap : Nat} (A : Adjacency n) (w : Weights n)
    (short : Option (List (Finset (Edge n))) × Nat)
    (same : short.1 = (MeasuredFallbackShortGuard.prepare A w).1) (paid : short.2 ≤ cap) :
    (cutsWithShort A w short).2 ≤ (cutsChecked A w).2+cap := by
  cases chosen : (MeasuredFallbackShortGuard.prepare A w).1 <;>
    simp only [cutsWithShort,cutsWithShortUsing,cutsChecked,same,chosen] <;> omega

theorem cutsChecked_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cutsChecked A w).1 = RationalOriginalEdgeSampler.cuts A w := by
  rw [← cuts_value]
  cases short : (MeasuredFallbackShortGuard.prepare A w).1
  · simp only [cutsChecked,cutsWithShort,cutsWithShortUsing,cuts,short,reached_using]
  · simp only [cutsChecked,cutsWithShort,cutsWithShortUsing,cuts,short]

theorem cutsChecked_delta {n width : Nat} (A : Adjacency n) (w : Weights n) (size : n.size ≤ width) :
    (cutsChecked A w).2 ≤ (cuts A w).2+2*MeasuredFallbackCheckedMass.budget n width := by
  have addresses := MeasuredFallbackResidualGuard.runChecked_work A w size
  change (MeasuredFallbackResidualGuard.runUsing checked A w).work ≤ _ at addresses
  cases short : (MeasuredFallbackShortGuard.prepare A w).1
  · simp only [cutsChecked,cutsWithShort,cutsWithShortUsing,cuts,short,reached_using]
    omega
  · simp only [cutsChecked,cutsWithShort,cutsWithShortUsing,cuts,short,Nat.le_add_right]

def drawCheckedSource (source tape : Bits) :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork (fun A w => cutsChecked A w) source tape

theorem drawCheckedSource_value (source tape : Bits) :
    (drawCheckedSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ cutsChecked_value

theorem drawCheckedSource_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    (drawCheckedSource source tape).2=0 := by
  simp only [drawCheckedSource,MeasuredGuardedAlignedDraw.drawSourceWithWork,
    MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,invalid,Option.map_none]

def checkedSourceBudget (length : Nat) : Nat :=
  sourceBudget length+2*MeasuredFallbackCheckedMass.budget length length

theorem cutsChecked_source_paid {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (cutsChecked A w).2 ≤ checkedSourceBudget source.length := by
  have dim := (MeasuredRescaleWire.unpack_fields decoded).1
  have size : n.size ≤ source.length := (Nat.size_le.mpr n.lt_two_pow_self).trans dim
  have addresses := MeasuredFallbackCheckedMass.budget_mono dim (Nat.le_refl source.length)
  exact (cutsChecked_delta A w size).trans
    (Nat.add_le_add (cuts_source_paid decoded) (Nat.mul_le_mul_left 2 addresses))

theorem drawCheckedSource_paid (source tape : Bits) : (drawCheckedSource source tape).2 ≤ checkedSourceBudget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    rw [drawCheckedSource_invalid decoded]
    exact Nat.zero_le _
  | some input =>
    rcases input with ⟨n,A,w⟩
    exact MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid (fun A w => cutsChecked A w)
      (tape := tape) decoded (cutsChecked_source_paid decoded)

theorem drawCheckedSource_total_paid (source tape : Bits) :
    let result := drawCheckedSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+checkedSourceBudget source.length := by
  have charged := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← drawCheckedSource_value source tape] at charged
  exact Nat.add_le_add charged (drawCheckedSource_paid source tape)

end DirectedFlowCutGap.MeasuredFallbackLargeBudgetDispatch
