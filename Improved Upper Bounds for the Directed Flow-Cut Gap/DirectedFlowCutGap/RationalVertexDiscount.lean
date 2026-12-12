import DirectedFlowCutGap.VertexDiscountBalance
import DirectedFlowCutGap.RationalTunableEdgeFamily

/-! Check the uniform discount with rational arithmetic on the
actual arcs. No exact factor computation is required by the test. -/
namespace DirectedFlowCutGap.RationalVertexDiscount

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph decodeCost)
open RationalEdgeThresholds (Weights weights cost)
open RationalEdgeDecomposition (weightQ originalTotal)
open RationalTunableEdgeFamily (originalTotal_value)
open VertexDiscountFamily (uniform uniform_eq Family flat_family)

variable {n : ℕ}

def lower (n : ℕ) (x : ℚ≥0) : ℚ≥0 :=
  let bottom := (2*(n : ℚ≥0))⁻¹
  if x ≤ bottom then 0 else min 1 (max bottom (2*x-(n : ℚ≥0)⁻¹))

private theorem sub_cast (x y : ℚ≥0) :
    ((x-y : ℚ≥0) : ℝ≥0) = (x : ℝ≥0) - (y : ℝ≥0) := by
  rcases le_total x y with h | h
  · rw [tsub_eq_zero_of_le h,NNRat.cast_zero,tsub_eq_zero_of_le (NNRat.cast_le.mpr h)]
  · apply (eq_tsub_iff_add_eq_of_le (NNRat.cast_le.mpr h)).mpr
    rw [← NNRat.cast_add,tsub_add_cancel_of_le h]

theorem lower_cast (n : ℕ) (x : ℚ≥0) :
    (lower n x : ℝ≥0) = if (x : ℝ≥0) ≤ VertexDiscountPaths.floorAt n then 0
      else min 1 (max (VertexDiscountPaths.floorAt n) (2*(x : ℝ≥0)-(n : ℝ≥0)⁻¹)) := by
  let d := (2*(n : ℚ≥0))⁻¹
  let r := 2*x-(n : ℚ≥0)⁻¹
  have hd : (d : ℝ≥0) = VertexDiscountPaths.floorAt n := by
    simp [d,VertexDiscountPaths.floorAt]
  have hr : (r : ℝ≥0) = 2*(x : ℝ≥0)-(n : ℝ≥0)⁻¹ := by
    simp [r,sub_cast]
  have hm : ((max d r : ℚ≥0) : ℝ≥0) = max (d : ℝ≥0) (r : ℝ≥0) := by
    simp only [max_def,NNRat.cast_le,apply_ite (fun a : ℚ≥0 => (a : ℝ≥0))]
  have hl : ((min 1 (max d r) : ℚ≥0) : ℝ≥0) = min 1 (max (d : ℝ≥0) (r : ℝ≥0)) := by
    rw [← hm]
    have one : ((1 : ℚ≥0) : ℝ≥0) = 1 := NNRat.cast_one
    conv_rhs => rw [← one]
    simp only [min_def,NNRat.cast_le,apply_ite (fun a : ℚ≥0 => (a : ℝ≥0))]
  simp only [← hd,← hr,NNRat.cast_le,← hl]
  change ((if x ≤ d then 0 else min 1 (max d r) : ℚ≥0) : ℝ≥0) = _
  split <;> simp

def matrix (w : Weights n) : Weights n :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat
      (lower n (weightQ w (i,j))))).1

theorem matrix_eq (w : Weights n) : weights (matrix w) = uniform (weights w) := by
  funext e
  obtain ⟨i,j⟩ := e
  have eq : weights (matrix w) (i,j) = (lower n (weightQ w (i,j)) : ℝ≥0) := by
    simp [matrix,weights,decodeCost,cost,BinaryRawRational.encode_eq]
  rw [eq,lower_cast,uniform_eq]
  rfl

def accept (A : Adjacency n) (w : Weights n) : Bool :=
  decide (originalTotal A (matrix w) ≤ originalTotal A w)

theorem accept_iff (A : Adjacency n) (w : Weights n) :
    accept A w = true ↔
      totalEdgeWeight (graph A) (uniform (weights w)) ≤ totalEdgeWeight (graph A) (weights w) := by
  rw [accept,decide_eq_true_eq,← NNRat.cast_le (K := ℝ≥0),originalTotal_value,originalTotal_value,matrix_eq]

theorem accepted (pos : 0 < n) (A : Adjacency n) (w : Weights n)
    (ok : accept A w = true) : Family (graph A) (weights w) :=
  flat_family pos (graph A) (weights w) ((accept_iff A w).mp ok)

end DirectedFlowCutGap.RationalVertexDiscount
