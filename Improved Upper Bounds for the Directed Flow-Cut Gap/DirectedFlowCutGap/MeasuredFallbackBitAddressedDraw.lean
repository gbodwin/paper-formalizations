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
open MeasuredFallbackMassBackend (Backend bitAddressed)
open MeasuredFallbackLargeBudgetDispatch (cutsWithShortUsing cutsWithShortUsing_value cutsWithShortUsing_delta)
open MeasuredFallbackShortMassDispatch (prepareUsing prepareUsing_value prepareUsing_paid budgetUsing budgetUsing_mono)

def cutsUsing {n : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  cutsWithShortUsing backend A w (prepareUsing backend A w)

theorem cutsUsing_value {n : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n) :
    (cutsUsing backend A w).1 = RationalOriginalEdgeSampler.cuts A w := by
  obtain ⟨_,one,size,fit⟩ := MeasuredFallbackBudgetDispatch.input_width w
  exact (cutsWithShortUsing_value backend A w _ (prepareUsing_value backend A w one size fit)).trans
    (MeasuredFallbackLargeBudgetDispatch.cuts_value A w)

theorem cutsUsing_delta {n width : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cutsUsing backend A w).2 ≤ (MeasuredFallbackLargeBudgetDispatch.cuts A w).2+
      budgetUsing backend n width+2*backend.budget n width :=
  cutsWithShortUsing_delta backend A w _ (prepareUsing_value backend A w one size fit)
    (prepareUsing_paid backend A w one size fit) size

def drawSourceUsing (backend : Backend) (source tape : Bits) :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork (fun A w => cutsUsing backend A w) source tape

theorem drawSourceUsing_value (backend : Backend) (source tape : Bits) :
    (drawSourceUsing backend source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ (cutsUsing_value backend)

theorem drawSourceUsing_invalid {source tape : Bits} (backend : Backend) (invalid : MeasuredRescaleWire.unpack source = none) :
    (drawSourceUsing backend source tape).2=0 := by
  simp only [drawSourceUsing,MeasuredGuardedAlignedDraw.drawSourceWithWork,
    MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,invalid,Option.map_none]

def sourceBudgetUsing (backend : Backend) (length : Nat) : Nat :=
  MeasuredFallbackLargeBudgetDispatch.sourceBudget length+budgetUsing backend length (length+1)+
    2*backend.budget length (length+1)

theorem cutsUsing_source_paid {source : Bits} (backend : Backend) {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (cutsUsing backend A w).2 ≤ sourceBudgetUsing backend source.length := by
  obtain ⟨dim,fields⟩ := MeasuredRescaleWire.unpack_fields decoded
  have size : n.size ≤ source.length+1 :=
    (Nat.size_le.mpr n.lt_two_pow_self).trans (dim.trans (Nat.le_succ _))
  have fit (e : Edge n) : StoredBounded w[e.1.val][e.2.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono (fields e.1 e.2) (Nat.le_succ _)
  have prior := MeasuredFallbackLargeBudgetDispatch.cuts_source_paid decoded
  have classified := budgetUsing_mono backend dim (Nat.le_refl (source.length+1))
  have residual := backend.budgetMono dim (Nat.le_refl (source.length+1))
  exact (cutsUsing_delta backend A w (Nat.le_add_left 1 source.length) size fit).trans
    (Nat.add_le_add (Nat.add_le_add prior classified) (Nat.mul_le_mul_left 2 residual))

theorem drawSourceUsing_paid (backend : Backend) (source tape : Bits) : (drawSourceUsing backend source tape).2 ≤ sourceBudgetUsing backend source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    rw [drawSourceUsing_invalid backend decoded]
    exact Nat.zero_le _
  | some input =>
    rcases input with ⟨n,A,w⟩
    exact MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid (fun A w => cutsUsing backend A w)
      (tape := tape) decoded (cutsUsing_source_paid backend decoded)

theorem drawSourceUsing_total_paid (backend : Backend) (source tape : Bits) :
    let result := drawSourceUsing backend source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudgetUsing backend source.length := by
  have charged := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← drawSourceUsing_value backend source tape] at charged
  exact Nat.add_le_add charged (drawSourceUsing_paid backend source tape)

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) := cutsUsing bitAddressed A w

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).1 = RationalOriginalEdgeSampler.cuts A w :=
  cutsUsing_value bitAddressed A w

theorem cuts_delta {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cuts A w).2 ≤ (MeasuredFallbackLargeBudgetDispatch.cuts A w).2+
      budgetUsing bitAddressed n width+2*bitAddressed.budget n width :=
  cutsUsing_delta bitAddressed A w one size fit

def drawSource (source tape : Bits) := drawSourceUsing bitAddressed source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  drawSourceUsing_value bitAddressed source tape

theorem drawSource_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    (drawSource source tape).2=0 :=
  drawSourceUsing_invalid bitAddressed invalid

def sourceBudget (length : Nat) : Nat := sourceBudgetUsing bitAddressed length

theorem cuts_source_paid {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (cuts A w).2 ≤ sourceBudget source.length :=
  cutsUsing_source_paid bitAddressed decoded

theorem drawSource_paid (source tape : Bits) : (drawSource source tape).2 ≤ sourceBudget source.length :=
  drawSourceUsing_paid bitAddressed source tape

theorem drawSource_total_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget source.length :=
  drawSourceUsing_total_paid bitAddressed source tape

end DirectedFlowCutGap.MeasuredFallbackBitAddressedDraw
