import DirectedFlowCutGap.MeasuredFallbackCheckedShortDraw

/-! Route the literal fallback mass scans through binary-addressed row
traversal. Short, residual, and large-budget decisions keep their exact
previous semantics. -/
namespace DirectedFlowCutGap.MeasuredFallbackBitAddressedDraw

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackMassBackend (bitAddressed)
open MeasuredFallbackLargeBudgetDispatch (cutsWithShortUsing cutsWithShortUsing_value cutsWithShortUsing_delta)
open MeasuredFallbackShortMassDispatch (prepareUsing prepareUsing_value prepareUsing_paid budgetUsing budgetUsing_mono)

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  cutsWithShortUsing bitAddressed A w (prepareUsing bitAddressed A w)

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).1 = RationalOriginalEdgeSampler.cuts A w := by
  obtain ⟨_,one,size,fit⟩ := MeasuredFallbackBudgetDispatch.input_width w
  exact (cutsWithShortUsing_value bitAddressed A w _ (prepareUsing_value bitAddressed A w one size fit)).trans
    (MeasuredFallbackLargeBudgetDispatch.cuts_value A w)

theorem cuts_delta {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cuts A w).2 ≤ (MeasuredFallbackLargeBudgetDispatch.cuts A w).2+
      budgetUsing bitAddressed n width+2*bitAddressed.budget n width :=
  cutsWithShortUsing_delta bitAddressed A w _ (prepareUsing_value bitAddressed A w one size fit)
    (prepareUsing_paid bitAddressed A w one size fit) size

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
  MeasuredFallbackLargeBudgetDispatch.sourceBudget length+budgetUsing bitAddressed length (length+1)+
    2*bitAddressed.budget length (length+1)

theorem cuts_source_paid {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (cuts A w).2 ≤ sourceBudget source.length := by
  obtain ⟨dim,fields⟩ := MeasuredRescaleWire.unpack_fields decoded
  have size : n.size ≤ source.length+1 :=
    (Nat.size_le.mpr n.lt_two_pow_self).trans (dim.trans (Nat.le_succ _))
  have fit (e : Edge n) : StoredBounded w[e.1.val][e.2.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono (fields e.1 e.2) (Nat.le_succ _)
  have prior := MeasuredFallbackLargeBudgetDispatch.cuts_source_paid decoded
  have classified := budgetUsing_mono bitAddressed dim (Nat.le_refl (source.length+1))
  have residual := bitAddressed.budgetMono dim (Nat.le_refl (source.length+1))
  exact (cuts_delta A w (Nat.le_add_left 1 source.length) size fit).trans
    (Nat.add_le_add (Nat.add_le_add prior classified) (Nat.mul_le_mul_left 2 residual))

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

end DirectedFlowCutGap.MeasuredFallbackBitAddressedDraw
