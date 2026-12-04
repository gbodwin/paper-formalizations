import DirectedFlowCutGap.BinaryEdgeFamilyControls
import DirectedFlowCutGap.MeasuredUnitBudgetPreparation
import DirectedFlowCutGap.RationalOriginalEdgeFamily

namespace DirectedFlowCutGap.StoredCorridorHorizon

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RawNonnegativeRational (Code)
open BinaryRational (StoredBounded)
open MeasuredUnitBudgetPreparation (arcMass arcMass_value arcMass_bounds)

variable {n : ℕ}

def build (A : Adjacency n) (w : Weights n) (k factor : ℕ) : ℕ × ℕ :=
  let sum := arcMass A w
  let raw := BinaryRawRational.decode sum.1
  let scaled := BinaryRawRational.mul (Code.ofNat (2*factor)) raw.1
  let shifted := BinaryRawRational.add scaled.1 (Code.ofNat (n*n))
  let horizon := BinaryEdgeFamilyControls.compute k shifted.1
  (horizon.horizon, sum.2 + raw.2 + scaled.2 + shifted.2 + horizon.paid + 4)

theorem build_value (A : Adjacency n) (w : Weights n) (k factor : ℕ) :
    (build A w k factor).1 = RationalOriginalEdgeFamily.horizon A w factor k := by
  simp only [build, RationalOriginalEdgeFamily.horizon, BinaryEdgeFamilyControls.compute_horizon,
    BinaryRawRational.add_value, BinaryRawRational.mul_value, BinaryRawRational.decode_value,
    Code.value_add, Code.value_mul, Code.value_ofNat, arcMass_value, Nat.cast_mul, Nat.cast_ofNat, pow_two]

def parameterWidth (n factor : ℕ) : ℕ :=
  max (2*factor).size (n*n).size

def budget (n k factor width : ℕ) : ℕ :=
  let B := n*n*(width+1)+1
  let M := parameterWidth n factor
  BinaryFractionalRows.sumBound (n*n) width + 40*(B+1)^2 +
    2 * BinaryRawRational.budget (M+B) + BinaryEdgeFamilyControls.budget k (M+B+M+1) + 4

theorem build_paid (A : Adjacency n) (w : Weights n) (k factor : ℕ) {width : ℕ}
    (positive : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (build A w k factor).2 ≤ budget n k factor width := by
  let B := n*n*(width+1)+1
  let M := parameterWidth n factor
  let sum := arcMass A w
  let raw := BinaryRawRational.decode sum.1
  let scaled := BinaryRawRational.mul (Code.ofNat (2*factor)) raw.1
  let shifted := BinaryRawRational.add scaled.1 (Code.ofNat (n*n))
  obtain ⟨stored, sumFee⟩ := arcMass_bounds A w positive fit
  have rawFit : raw.1.Bounded B := by
    rw [show raw.1 = BinaryRational.decode sum.1 from BinaryRawRational.decode_value sum.1]
    exact BinaryFractionalRows.stored_raw_bound stored
  have natFit (m : ℕ) : (Code.ofNat m).Bounded m.size := ⟨(Nat.lt_size_self m).le, Nat.one_le_two_pow⟩
  have factorFit : (Code.ofNat (2*factor)).Bounded M :=
    Code.bounded_mono (natFit _) (le_max_left _ _)
  have nFit : (Code.ofNat (n*n)).Bounded M :=
    Code.bounded_mono (natFit _) (le_max_right _ _)
  have scaledFit : scaled.1.Bounded (M+B) := by
    rw [show scaled.1 = (Code.ofNat (2*factor)).mul raw.1 from BinaryRawRational.mul_value _ _]
    exact Code.bounded_mul factorFit rawFit
  have shiftedFit : shifted.1.Bounded (M+B+M+1) := by
    rw [show shifted.1 = scaled.1.add (Code.ofNat (n*n)) from BinaryRawRational.add_value _ _]
    exact Code.bounded_add scaledFit nFit
  have wideFactor := Code.bounded_mono factorFit (Nat.le_add_right M B)
  have wideRaw := Code.bounded_mono rawFit (Nat.le_add_left B M)
  have wideN := Code.bounded_mono nFit (Nat.le_add_right M B)
  have rawFee := BinaryRawRational.decode_paid stored
  have mulFee : scaled.2 ≤ BinaryRawRational.budget (M+B) := BinaryRawRational.mul_paid wideFactor wideRaw
  have addFee : shifted.2 ≤ BinaryRawRational.budget (M+B) := BinaryRawRational.add_paid scaledFit wideN
  have counter := BinaryEdgeFamilyControls.compute_paid (n := k) shifted.1 shiftedFit
  have sumCost : sum.2 ≤ BinaryFractionalRows.sumBound (n*n) width := sumFee
  have rawCost : raw.2 ≤ 40*(B+1)^2 := rawFee
  change sum.2 + raw.2 + scaled.2 + shifted.2 + (BinaryEdgeFamilyControls.compute k shifted.1).paid + 4 ≤
    BinaryFractionalRows.sumBound (n*n) width + 40*(B+1)^2 +
      2 * BinaryRawRational.budget (M+B) + BinaryEdgeFamilyControls.budget k (M+B+M+1) + 4
  omega

end DirectedFlowCutGap.StoredCorridorHorizon
