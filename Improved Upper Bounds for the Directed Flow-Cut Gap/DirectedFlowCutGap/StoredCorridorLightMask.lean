import DirectedFlowCutGap.MeasuredDirectDemandMask
import DirectedFlowCutGap.RationalOriginalEdgeFamily

namespace DirectedFlowCutGap.StoredCorridorLightMask

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency adjacent)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalWeight)
open RationalOriginalEdgeFamily (floor light)
open BinaryRational (Fraction StoredBounded decode zero)
open MeasuredDirectDemandMask (table table_cell tableBudget table_paid)

variable {n : ℕ}

private def word (present : Bool) (weight : Fraction) : Fraction :=
  if present then weight else zero

private theorem word_value (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    (decode (word (adjacent A s t).1 w[s.val][t.val])).value = originalWeight A w (s,t) := by
  by_cases actual : A[s.val][t.val] = true <;>
    simp [word, adjacent, EncodedArrayStorage.readCallback, actual, originalWeight,
      RationalEdgeDecomposition.weightQ, RationalEdgeThresholds.cost, BinaryFractionalWalkOracle.decodeCost]

private def cell (A : Adjacency n) (w : Weights n) (cutoff : Fraction) (s t : Fin n) : Bool × ℕ :=
  let observed := adjacent A s t
  let cmp := BinaryRational.le cutoff (word observed.1 w[s.val][t.val])
  (!cmp.1, cmp.2 + observed.2 + 4)

private theorem cell_value (A : Adjacency n) (w : Weights n) (cutoff : Fraction) (s t : Fin n) :
    (cell A w cutoff s t).1 = decide (originalWeight A w (s,t) < (decode cutoff).value) := by
  apply Bool.eq_iff_iff.mpr
  rw [cell]
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, BinaryRational.le_decode,
    RawNonnegativeRational.Code.le_eq_true, word_value, decide_eq_true_eq, not_le]

def build (A : Adjacency n) (w : Weights n) (cutoff : Fraction) : Adjacency n × ℕ :=
  table (cell A w cutoff)

theorem build_value (A : Adjacency n) (w : Weights n) (cutoff : Fraction) (α : ℚ≥0) (k : ℕ)
    (cutoffExact : (decode cutoff).value = floor k α) (s t : Fin n) :
    (build A w cutoff).1[s.val][t.val] = decide ((s,t) ∈ light A w α k) := by
  rw [build, table_cell, cell_value, cutoffExact]
  simp [light]

def budget (n width : ℕ) : ℕ := tableBudget n (2048*(width+1)^2+22)

theorem build_paid (A : Adjacency n) (w : Weights n) (cutoff : Fraction) {width : ℕ}
    (positive : 1 ≤ width) (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (cutoffFit : StoredBounded cutoff width) :
    (build A w cutoff).2 ≤ budget n width := by
  have wordFit (s t : Fin n) : StoredBounded (word (adjacent A s t).1 w[s.val][t.val]) width := by
    unfold word
    split
    · exact fit s t
    · exact BinaryFractionalWalkBounds.stored_mono BinaryFractionalWalkBounds.zero_stored positive
  unfold build budget
  apply table_paid
  intro s t
  exact Nat.add_le_add_right (Nat.add_le_add_right (BinaryRational.le_charge cutoffFit (wordFit s t)) 18) 4

end DirectedFlowCutGap.StoredCorridorLightMask
