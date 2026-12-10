import DirectedFlowCutGap.RationalLargeBudgetEdgeFamily
import DirectedFlowCutGap.BinaryRationalNormalize
import DirectedFlowCutGap.BinaryFractionalRows
import DirectedFlowCutGap.RetainedTapeInput

/-! Drop and double the entire encoded table, retaining the reference's
normalized binary cells and charging the reached scalar arithmetic. -/
namespace DirectedFlowCutGap.MeasuredFallbackProcessedWeights

open scoped NNRat
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RawNonnegativeRational (Code)

private def twice : Fraction := ⟨[false,true],[true],by decide⟩

private theorem twice_value : (decode twice).value = (2 : ℚ≥0) := by
  change (2 : ℚ≥0)/1=2
  rw [div_one]

private theorem twice_fit : StoredBounded twice 2 := by constructor <;> decide

private def threshold (n : Nat) : Fraction × Nat :=
  let count := BinaryRawRational.encode (Code.ofNat (2*n))
  let inverse := BinaryRational.div BinaryRational.one count.1
  (inverse.1,count.2+inverse.2)

private theorem threshold_value (n : Nat) : (decode (threshold n).1).value = (2*(n : ℚ≥0))⁻¹ := by
  simp only [threshold,BinaryRational.div_decode,BinaryRational.decode_one,BinaryRawRational.encode_value,
    Code.value_div,Code.value_one,Code.value_ofNat,Nat.cast_mul,Nat.cast_ofNat,one_div]

def thresholdBudget (n : Nat) : Nat := 40*(2*n+2)^2+2048*(2*n+2)^2

private theorem threshold_paid (n : Nat) :
    StoredBounded (threshold n).1 (2*n+2) ∧ (threshold n).2 ≤ thresholdBudget n := by
  let count := BinaryRawRational.encode (Code.ofNat (2*n))
  have code : (Code.ofNat (2*n)).Bounded (2*n) := ⟨(2*n).lt_two_pow_self.le,Nat.one_le_two_pow⟩
  have countFit : StoredBounded count.1 (2*n+1) := BinaryRawRational.encode_width code
  have cost : count.2 ≤ 40*(2*n+2)^2 := BinaryRawRational.encode_paid code
  have countRaw : (decode count.1).Bounded (2*n) := by simpa only [count,BinaryRawRational.encode_value] using code
  have oneRaw : (decode BinaryRational.one).Bounded 1 := by constructor <;> decide
  have oneFit : StoredBounded BinaryRational.one (2*n+1) := by
    constructor <;> simp [BinaryRational.one]
  have width : StoredBounded (BinaryRational.div BinaryRational.one count.1).1 (2*n+2) := by
    simpa only [Nat.add_comm 1 (2*n),Nat.add_assoc] using BinaryRational.div_stored_bounded oneRaw countRaw
  exact ⟨width,Nat.add_le_add cost (BinaryRational.div_charge oneFit countFit)⟩

private def cell (cutoff input : Fraction) : Fraction × Nat :=
  let light := BinaryRational.le input cutoff
  if light.1 then (BinaryRational.zero,light.2+1)
  else
    let doubled := BinaryRational.mul twice input
    let raw := BinaryRawRational.decode doubled.1
    let reduced := BinaryRationalNormalize.normalize raw.1
    let word := BinaryRawRational.encode reduced.1
    (word.1,light.2+doubled.2+raw.2+reduced.2+word.2+1)

private theorem cell_value (cutoff input : Fraction) : (cell cutoff input).1 =
    (BinaryRawRational.encode (Code.ofNNRat (if (decode input).value ≤ (decode cutoff).value
      then 0 else 2*(decode input).value))).1 := by
  have test : (BinaryRational.le input cutoff).1=true ↔ (decode input).value ≤ (decode cutoff).value := by
    rw [BinaryRational.le_decode,Code.le_eq_true]
  by_cases below : (decode input).value ≤ (decode cutoff).value
  · simp only [cell,ite_eq_left (test.mpr below),ite_eq_left below]
    rfl
  · simp only [cell,ite_eq_right (fun h => below (test.mp h)),ite_eq_right below,BinaryRawRational.decode_value,
      BinaryRationalNormalize.normalize_value,BinaryRational.mul_decode,Code.value_mul,twice_value]

def build {n : Nat} (w : Weights n) : Weights n × Nat :=
  let cutoff := threshold n
  let rows : Vector (Vector (Fraction × Nat) n) n := Vector.ofFn fun u => Vector.ofFn fun v =>
    cell cutoff.1 w[u.val][v.val]
  let result : Weights n := Vector.ofFn fun u => Vector.ofFn fun v => rows[u.val][v.val].1
  let fees := (RetainedTapeInput.allPairs n).map fun e => rows[e.1.val][e.2.val].2
  (result,cutoff.2+fees.sum)

theorem build_value {n : Nat} (w : Weights n) : (build w).1 = RationalLargeBudgetEdgeFamily.processed w := by
  apply Vector.ext
  intro u hu
  apply Vector.ext
  intro v hv
  simp only [build,RationalLargeBudgetEdgeFamily.processed,Vector.getElem_ofFn,cell_value,threshold_value]
  rfl

def cellBudget (width : Nat) : Nat :=
  let B := width+3
  2*(2048*(width+1)^2)+40*(B+1)^2+BinaryRationalNormalize.budget B+40*(B+2)^2+1

set_option maxHeartbeats 1200000 in
private theorem cell_paid {cutoff input : Fraction} {width : Nat} (small : 2 ≤ width)
    (fit : StoredBounded input width) (cutoffFit : StoredBounded cutoff width) :
    StoredBounded (cell cutoff input).1 (width+4) ∧ (cell cutoff input).2 ≤ cellBudget width := by
  let B := width+3
  let doubled := BinaryRational.mul twice input
  let raw := BinaryRawRational.decode doubled.1
  let reduced := BinaryRationalNormalize.normalize raw.1
  have compared := BinaryRational.le_charge fit cutoffFit
  have twiceWide := BinaryFractionalWalkBounds.stored_mono twice_fit small
  have multiplied : doubled.2 ≤ 2048*(width+1)^2 := BinaryRational.mul_charge twiceWide fit
  have wide : StoredBounded doubled.1 B := by
    simpa only [B,Nat.add_comm 2 width,Nat.add_assoc] using BinaryRational.mul_stored_bounded
      (BinaryFractionalRows.stored_raw_bound twice_fit) (BinaryFractionalRows.stored_raw_bound fit)
  have rawFit : raw.1.Bounded B := by
    rw [show raw.1 = decode doubled.1 from BinaryRawRational.decode_value doubled.1]
    exact BinaryFractionalRows.stored_raw_bound wide
  have decoded : raw.2 ≤ 40*(B+1)^2 := BinaryRawRational.decode_paid wide
  have reducedFit : reduced.1.Bounded B := BinaryRationalNormalize.normalize_width rawFit
  have normalized : reduced.2 ≤ BinaryRationalNormalize.budget B := BinaryRationalNormalize.normalize_paid rawFit
  have coded := BinaryRawRational.encode_paid reducedFit
  unfold cell
  dsimp only
  split
  · refine ⟨BinaryFractionalWalkBounds.stored_mono BinaryFractionalWalkBounds.zero_stored (by omega),?_⟩
    unfold cellBudget
    dsimp [B]
    omega
  · constructor
    · change StoredBounded (BinaryRawRational.encode reduced.1).1 (B+1)
      exact @BinaryRawRational.encode_width reduced.1 B reducedFit
    · change (BinaryRational.le input cutoff).2+doubled.2+raw.2+reduced.2+(BinaryRawRational.encode reduced.1).2+1 ≤
        2*(2048*(width+1)^2)+40*(B+1)^2+BinaryRationalNormalize.budget B+40*(B+2)^2+1
      omega

def widthFor (n width : Nat) : Nat := max (2*n+2) width

def budget (n width : Nat) : Nat := thresholdBudget n+n*n*cellBudget (widthFor n width)

theorem build_paid {n width : Nat} (w : Weights n) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (∀ e : Edge n, StoredBounded (build w).1[e.1.val][e.2.val] (widthFor n width+4)) ∧
      (build w).2 ≤ budget n width := by
  let W := widthFor n width
  obtain ⟨thresholdFit,thresholdWork⟩ := threshold_paid n
  have small : 2 ≤ W := (show 2 ≤ 2*n+2 by omega).trans (le_max_left ..)
  have wide := BinaryFractionalWalkBounds.stored_mono thresholdFit (le_max_left _ width)
  have each (e : Edge n) := cell_paid small (BinaryFractionalWalkBounds.stored_mono (fit e) (le_max_right _ _)) wide
  refine ⟨?_,?_⟩
  · intro e
    simpa only [build,Vector.getElem_ofFn] using (each e).1
  · let fees := (RetainedTapeInput.allPairs n).map (fun e => (cell (threshold n).1 w[e.1.val][e.2.val]).2)
    have feeBound : ∀ x ∈ fees, x ≤ cellBudget W := by
      intro x seen
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp seen
      exact (each e).2
    have count : fees.length=n*n := by simp [fees,RetainedTapeInput.allPairs]
    have paid := List.sum_le_length_nsmul _ _ feeBound
    rw [count,nsmul_eq_mul] at paid
    simpa only [build,Vector.getElem_ofFn,Fin.eta] using (show (threshold n).2+fees.sum ≤ budget n width from
      Nat.add_le_add thresholdWork paid)

end DirectedFlowCutGap.MeasuredFallbackProcessedWeights
