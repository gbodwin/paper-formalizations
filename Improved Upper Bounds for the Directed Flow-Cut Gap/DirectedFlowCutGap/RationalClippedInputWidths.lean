import DirectedFlowCutGap.RationalTunableEdgeFamily
import DirectedFlowCutGap.NNRatStoredBounds

/-! Derive the rational widths after clipped reweighting from the
actual input fractions and the binary precision. -/
namespace DirectedFlowCutGap.RationalClippedInputWidths

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights cost)
open RationalEdgeDecomposition (originalWeight weightQ)
open RationalTunableEdgeFamily (processed adjusted cutoff scale)
open RationalExactEdgeOracle (Edge)
open NNRatStoredBounds (Bounded mono add_bounded div_bounded zero_bounded one_bounded mul_bounded)
open RawNonnegativeRational (Code)

def width (precision input : ℕ) : ℕ := precision.size+1+precision.size+input

private theorem scale_bounded (precision : ℕ) :
    Bounded (scale precision) (precision.size+1+precision.size) := by
  have raw : (Code.ofNat precision).Bounded precision.size :=
    ⟨Nat.le_of_lt (Nat.size_le.mp le_rfl),Nat.one_le_two_pow⟩
  have natural : Bounded (precision : ℚ≥0) precision.size := by
    simpa only [Code.value_ofNat] using NNRatStoredBounds.value_bounded raw
  simpa only [scale,Nat.add_zero] using div_bounded (add_bounded natural one_bounded) natural

private theorem weight_bounded {n input : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n)
    (field : StoredBounded w[e.1.val][e.2.val] input) : Bounded (originalWeight A w e) input := by
  unfold originalWeight
  split
  · change Bounded (BinaryRational.decode w[e.1.val][e.2.val]).value input
    exact NNRatStoredBounds.value_bounded (BinaryFractionalRows.stored_raw_bound field)
  · exact mono zero_bounded (Nat.zero_le _)

private theorem processed_weight {n : ℕ} (precision : ℕ) (A : Adjacency n) (w : Weights n) (e : Edge n) :
    originalWeight A (processed precision w) e = adjusted (n := n) precision (originalWeight A w e) := by
  obtain ⟨s,t⟩ := e
  by_cases arc : A[s.val][t.val] = true
  · simp [processed,originalWeight,arc,weightQ,BinaryFractionalWalkOracle.decodeCost,cost,BinaryRawRational.encode_eq]
  · simp [originalWeight,adjusted,arc]

theorem bounded {n input : ℕ} (A : Adjacency n) (w : Weights n) (precision : ℕ) (e : Edge n)
    (field : StoredBounded w[e.1.val][e.2.val] input) :
    Bounded (originalWeight A (processed precision w) e) (width precision input) := by
  rw [processed_weight]
  unfold adjusted
  split
  · exact mono zero_bounded (Nat.zero_le _)
  · exact mul_bounded (scale_bounded precision) (weight_bounded A w e field)

end DirectedFlowCutGap.RationalClippedInputWidths
