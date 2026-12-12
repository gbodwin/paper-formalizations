import DirectedFlowCutGap.PotentialDiscountFamily
import DirectedFlowCutGap.RationalClippedThresholdDistance

/-! A rational test for the direction-dependent discount. Check
local potential changes only on actual arcs and check the endpoint
order on the original demand list. -/
namespace DirectedFlowCutGap.RationalPotentialDiscount

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph decodeCost)
open RationalEdgeThresholds (Weights weights cost demands_iff)
open RationalEdgeDecomposition (weightQ originalTotal)
open RationalExactEdgeOracle (arcSet arcSet_value)
open RationalTunableEdgeFamily (originalTotal_value)
open RationalClippedThresholdDistance (thresholdDemands_eq)
open VertexDiscountPaths (floorAt)
open VertexDiscountFamily (Family)
open PotentialDiscountPaths (Arc adjusted)
open PotentialDiscountFamily (shift shift_family)

variable {n : ℕ}

def floorQ (n : ℕ) := (2*(n : ℚ≥0))⁻¹

def offset (h : Fin n → ℚ≥0) (e : Arc n) : ℚ≥0 :=
  max (floorQ n) ((n : ℚ≥0)⁻¹+h e.1-h e.2)

def lower (h : Fin n → ℚ≥0) (e : Arc n) (x : ℚ≥0) : ℚ≥0 :=
  let d := offset h e
  if 2*x ≤ d then 0 else min 1 (max (floorQ n) (2*x-d))

private theorem sub_cast (x y : ℚ≥0) :
    ((x-y : ℚ≥0) : ℝ≥0) = (x : ℝ≥0) - (y : ℝ≥0) := by
  rcases le_total x y with h | h
  · rw [tsub_eq_zero_of_le h,NNRat.cast_zero,tsub_eq_zero_of_le (NNRat.cast_le.mpr h)]
  · apply (eq_tsub_iff_add_eq_of_le (NNRat.cast_le.mpr h)).mpr
    rw [← NNRat.cast_add,tsub_add_cancel_of_le h]

noncomputable def realH (h : Fin n → ℚ≥0) (i : Fin n) : ℝ≥0 := h i

theorem floor_cast (n : ℕ) : (floorQ n : ℝ≥0) = floorAt n := by
  simp [floorQ,floorAt]

theorem offset_cast (h : Fin n → ℚ≥0) (e : Arc n) :
    (offset h e : ℝ≥0) = shift n (realH h) e := by
  simp [offset,sub_cast,shift,realH,floor_cast]

theorem lower_cast (h : Fin n → ℚ≥0) (e : Arc n) (w : Weights n) :
    (lower h e (weightQ w e) : ℝ≥0) = adjusted (weights w) (shift n (realH h)) e := by
  have hw : (weightQ w e : ℝ≥0) = weights w e := rfl
  have guard : 2*weightQ w e ≤ offset h e ↔
      2*weights w e ≤ shift n (realH h) e := by
    rw [← NNRat.cast_le (K:=ℝ≥0),offset_cast,NNRat.cast_mul,hw]
    simp
  simp only [lower,adjusted,PotentialDiscountPaths.raw,VertexDiscountPaths.residual,
    VertexDiscountPaths.discount,Pi.zero_apply,add_zero,guard]
  split
  · simp
  · simp [floor_cast,sub_cast,offset_cast,hw]

def matrix (h : Fin n → ℚ≥0) (w : Weights n) : Weights n :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat
      (lower h (i,j) (weightQ w (i,j))))).1

theorem matrix_eq (h : Fin n → ℚ≥0) (w : Weights n) :
    weights (matrix h w) = adjusted (weights w) (shift n (realH h)) := by
  funext e
  obtain ⟨i,j⟩ := e
  rw [← lower_cast]
  simp [matrix,weights,decodeCost,cost,BinaryRawRational.encode_eq]

def steps (A : Adjacency n) (h : Fin n → ℚ≥0) : Bool :=
  decide (∀ e ∈ arcSet A, floorQ n + h e.2 ≤ (n : ℚ≥0)⁻¹ + h e.1)

def ordered (A : Adjacency n) (w : Weights n) (h : Fin n → ℚ≥0) : Bool :=
  (RationalClippedThresholdDistance.thresholdDemands A w).all fun e => decide (h e.1 ≤ h e.2)

def accept (A : Adjacency n) (w : Weights n) (h : Fin n → ℚ≥0) : Bool :=
  steps A h && ordered A w h && decide (originalTotal A (matrix h w) ≤ originalTotal A w)

theorem accepted (pos : 0 < n) (A : Adjacency n) (w : Weights n) (h : Fin n → ℚ≥0)
    (yes : accept A w h = true) : Family (graph A) (weights w) := by
  simp only [accept,steps,ordered,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    thresholdDemands_eq,arcSet_value] at yes
  obtain ⟨⟨legal,terminal⟩,mass⟩ := yes
  apply shift_family pos (graph A) (weights w) (realH h)
  · intro e he
    have bound := NNRat.cast_le (K:=ℝ≥0) |>.mpr (legal e he)
    simpa only [realH,NNRat.cast_add,NNRat.cast_inv,NNRat.cast_natCast,floor_cast] using bound
  · intro s t far
    exact NNRat.cast_le.mpr (terminal (s,t) ((demands_iff A w (s,t)).mpr far))
  · have check := NNRat.cast_le (K:=ℝ≥0) |>.mpr mass
    rw [originalTotal_value,originalTotal_value,matrix_eq] at check
    exact check

end DirectedFlowCutGap.RationalPotentialDiscount
