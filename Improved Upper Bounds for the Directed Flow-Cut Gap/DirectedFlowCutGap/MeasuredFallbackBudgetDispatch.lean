import DirectedFlowCutGap.MeasuredFallbackShortGuard
import DirectedFlowCutGap.MeasuredFallbackBisectionConstruction

/-! Retain the measured unit and near-unit dispatch in the literal fallback.
After both checks refuse, continue with the same exact singleton and factor
branches. -/
namespace DirectedFlowCutGap.MeasuredFallbackBudgetDispatch

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalTotal)
open RationalNearUnitEdgeFamily (NearBudget)
open MeasuredFallbackConstruction (Result)

def afterShort {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  match RationalResidualGuardedEdgeFamily.singleton A w with
  | some cut => ⟨[cut],0,0,0,0⟩
  | none =>
    if RationalResidualGuardedEdgeFamily.useResidualBudget A w then MeasuredFallbackBisectionConstruction.processed A w
    else if RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w then MeasuredFallbackBisectionConstruction.processed A w
    else MeasuredFallbackBisectionConstruction.ordinary A w

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  let short := MeasuredFallbackShortGuard.prepare A w
  match short.1 with
  | some cuts => (cuts,short.2)
  | none =>
    let fallback := afterShort A w
    (fallback.cuts,short.2+fallback.recorded)

theorem input_width {n : Nat} (w : Weights n) :
    ∃ width : Nat, 1 ≤ width ∧ n.size ≤ width ∧
      ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width := by
  let need (e : Edge n) := max w[e.1.val][e.2.val].num.length w[e.1.val][e.2.val].den.length
  let maximum := (Finset.univ : Finset (Edge n)).sup need
  refine ⟨max (n.size+1) maximum,(Nat.succ_pos _).trans_le (le_max_left ..),
    (Nat.le_succ _).trans (le_max_left ..),fun e => ?_⟩
  have bound := (Finset.le_sup (f := need) (Finset.mem_univ e)).trans (le_max_right (n.size+1) maximum)
  exact ⟨(le_max_left ..).trans bound,(le_max_right ..).trans bound⟩
theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).1 = RationalOriginalEdgeSampler.cuts A w := by
  obtain ⟨width,one,size,fit⟩ := input_width w
  rw [← MeasuredFallbackBisectionConstruction.cuts_value]
  unfold cuts MeasuredFallbackBisectionConstruction.cuts MeasuredFallbackIndexedConstruction.select
    MeasuredFallbackFamilyDispatch.select
  dsimp only
  rw [MeasuredFallbackShortGuard.prepare_value A w one size fit]
  by_cases unit : 2 ≤ n ∧ originalTotal A w = 1
  · simp only [ite_eq_left unit]
  · by_cases near : 2 ≤ n ∧ NearBudget n (originalTotal A w)
    · simp only [ite_eq_right unit,ite_eq_left near]
    · simp only [ite_eq_right unit,ite_eq_right near]
      rfl

def budget {n : Nat} (A : Adjacency n) (w : Weights n) (width : Nat) : Nat :=
  MeasuredFallbackShortGuard.budget n width+MeasuredFallbackBisectionConstruction.budget A w width

theorem afterShort_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (afterShort A w).recorded ≤ MeasuredFallbackBisectionConstruction.budget A w width := by
  have processed : (MeasuredFallbackBisectionConstruction.processed A w).recorded ≤
      MeasuredFallbackBisectionConstruction.budget A w width :=
    (MeasuredFallbackBisectionConstruction.processed_delta A w).trans
    (Nat.add_le_add_right ((MeasuredFallbackIndexedConstruction.processed_paid A w fit).trans (le_max_right ..)) _)
  have original : (MeasuredFallbackBisectionConstruction.ordinary A w).recorded ≤
      MeasuredFallbackBisectionConstruction.budget A w width :=
    (MeasuredFallbackBisectionConstruction.ordinary_delta A w).trans
    (Nat.add_le_add_right ((MeasuredFallbackIndexedConstruction.ordinary_paid A w fit).trans (le_max_left ..)) _)
  dsimp only [afterShort]
  split
  · exact Nat.zero_le _
  · split
    · exact processed
    · split
      · exact processed
      · exact original

theorem cuts_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cuts A w).2 ≤ budget A w width := by
  have short := MeasuredFallbackShortGuard.prepare_paid A w one size fit
  dsimp only [cuts,budget]
  split
  · exact short.trans (Nat.le_add_right ..)
  · exact Nat.add_le_add short (afterShort_paid A w fit)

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
  MeasuredFallbackShortGuard.budget length (length+1)+MeasuredFallbackBisectionConstruction.sourceBudget length

theorem cuts_source_paid {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (cuts A w).2 ≤ sourceBudget source.length := by
  have dim := (MeasuredRescaleWire.unpack_fields decoded).1
  have size : n.size ≤ source.length :=
    (Nat.size_le.mpr n.lt_two_pow_self).trans dim
  have fit (e : Edge n) := (MeasuredRescaleWire.unpack_fields decoded).2 e.1 e.2
  have guard := MeasuredFallbackShortGuard.prepare_paid A w (Nat.le_add_left 1 source.length)
    (size.trans (Nat.le_succ _)) (fun e => BinaryFractionalWalkBounds.stored_mono (fit e) (Nat.le_succ _))
  have fallback := afterShort_paid A w fit
  have typed : (cuts A w).2 ≤ MeasuredFallbackShortGuard.budget n (source.length+1)+
      MeasuredFallbackBisectionConstruction.budget A w source.length := by
    dsimp only [cuts]
    split
    · exact guard.trans (Nat.le_add_right ..)
    · exact Nat.add_le_add guard fallback
  exact typed.trans (Nat.add_le_add (MeasuredFallbackShortGuard.budget_mono dim (Nat.le_refl _))
    (Nat.add_le_add (MeasuredFallbackIndexedConstruction.budget_le decoded)
      (MeasuredFactorBisectionControl.searchBudget_mono dim)))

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

end DirectedFlowCutGap.MeasuredFallbackBudgetDispatch
