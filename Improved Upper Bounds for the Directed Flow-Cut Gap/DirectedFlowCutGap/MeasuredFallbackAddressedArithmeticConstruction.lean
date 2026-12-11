import DirectedFlowCutGap.MeasuredFallbackSearchConstruction

/-! Run addressed scalar bisection in the reached original literal fallback. -/
namespace DirectedFlowCutGap.MeasuredFallbackAddressedArithmeticConstruction

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)
open MeasuredFactorBisectionControl (addressedArithmeticBudget)

private abbrev control := MeasuredFallbackFactorSearch.addressedArithmeticControl

def ordinary {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackSearchConstruction.ordinary control A w

theorem ordinary_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts :=
  MeasuredFallbackSearchConstruction.ordinary_value control A w

def processed {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackSearchConstruction.processed control A w

theorem processed_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (processed A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts :=
  MeasuredFallbackSearchConstruction.processed_value control A w

theorem ordinary_delta {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).recorded ≤ (MeasuredFallbackIndexedConstruction.ordinary A w).recorded+addressedArithmeticBudget n :=
  MeasuredFallbackSearchConstruction.ordinary_delta control A w

theorem processed_delta {n : Nat} (A : Adjacency n) (w : Weights n) :
    (processed A w).recorded ≤ (MeasuredFallbackIndexedConstruction.processed A w).recorded+addressedArithmeticBudget n :=
  MeasuredFallbackSearchConstruction.processed_delta control A w

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackSearchConstruction.cuts control A w

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  MeasuredFallbackSearchConstruction.cuts_value control A w

def budget {n : Nat} (A : Adjacency n) (w : Weights n) (width : Nat) : Nat :=
  MeasuredFallbackSearchConstruction.budget control A w width

theorem cuts_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cuts A w).recorded ≤ budget A w width :=
  MeasuredFallbackSearchConstruction.cuts_paid control A w fit

def drawSource (source tape : Bits) :=
  MeasuredFallbackSearchConstruction.drawSource control source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredFallbackSearchConstruction.drawSource_value control source tape

def sourceBudget (length : Nat) : Nat :=
  MeasuredFallbackSearchConstruction.sourceBudget control length

theorem drawSource_paid (source tape : Bits) : (drawSource source tape).2 ≤ sourceBudget source.length :=
  MeasuredFallbackSearchConstruction.drawSource_paid control source tape

theorem drawSource_total_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget source.length :=
  MeasuredFallbackSearchConstruction.drawSource_total_paid control source tape

end DirectedFlowCutGap.MeasuredFallbackAddressedArithmeticConstruction
