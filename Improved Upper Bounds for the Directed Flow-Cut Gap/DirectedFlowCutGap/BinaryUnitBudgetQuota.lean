import DirectedFlowCutGap.BinaryDivision
import DirectedFlowCutGap.CandidateEnumeration
import DirectedFlowCutGap.DirectNaturalView
import DirectedFlowCutGap.RationalUnitBudgetEdgeFamily

/-! Compute the integer quota with the original numerator and denominator
bits. The value computation uses binary multiplication and long division. -/
namespace DirectedFlowCutGap.BinaryUnitBudgetQuota

open BinaryArithmetic
open BinaryRational (Fraction)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open scoped NNRat

def run (vertices : Bits) (weight : Fraction) : Bits × ℕ :=
  let numerator := mulCanonical (false::vertices) weight.num
  let divided := BinaryDivision.divide numerator.1 weight.den
  (divided.quotient,numerator.2+divided.steps+8)

theorem run_value (vertices : Bits) (weight : Fraction) :
    value (run vertices weight).1 = ⌊(2*(value vertices : ℚ≥0))*(BinaryRational.decode weight).value⌋₊ := by
  let scaled := mulCanonical (false::vertices) weight.num
  change value (BinaryDivision.divide scaled.1 weight.den).quotient = _
  rw [(BinaryDivision.divide_spec scaled.1 weight.den).1]
  have numerator : value scaled.1=2*value vertices*value weight.num := by
    simp only [scaled,(canonical_values _ _).2.1,value,Bool.toNat_false,zero_add]
  rw [numerator]
  have ratio :
      (2*(value vertices : ℚ≥0))*(BinaryRational.decode weight).value =
        ((2*value vertices*value weight.num : ℕ) : ℚ≥0)/(value weight.den : ℚ≥0) := by
    simp only [BinaryRational.decode,RawNonnegativeRational.Code.value,Nat.cast_mul,
      Nat.cast_ofNat,mul_div_assoc]
  rw [ratio,Nat.floor_div_eq_div]

def budget {R : Type*} [Semiring R] (width : R) : R :=
  512*(width+2)^2+1040*(2*width+2)^2+12

def count (vertices : Bits) (weight : Fraction) : ℕ × ℕ :=
  let quota := run vertices weight
  let decoded := DirectNaturalView.decode quota.1
  (decoded.1,quota.2+decoded.2+4)

theorem count_spec (vertices : Bits) (weight : Fraction) {width : ℕ}
    (size : vertices.length ≤ width) (num : weight.num.length ≤ width) (den : weight.den.length ≤ width) :
    (count vertices weight).1=⌊(2*(value vertices : ℚ≥0))*(BinaryRational.decode weight).value⌋₊ ∧
      (count vertices weight).2 ≤ budget width := by
  let x := false::vertices
  let product := mulCanonical x weight.num
  let divided := BinaryDivision.divide product.1 weight.den
  have xWidth : x.length ≤ width+1 := by
    unfold x
    simp only [List.length_cons]
    omega
  have productWidth : product.1.length ≤ 2*width+1 := by
    change (mulCanonical x weight.num).1.length ≤ _
    rw [(canonical_values x weight.num).2.2.2]
    have left : (value x).size ≤ x.length := Nat.size_le.mpr (value_lt x)
    have right : (value weight.num).size ≤ weight.num.length := Nat.size_le.mpr (value_lt _)
    have joined := CandidateEnumeration.size_mul_le (value x) (value weight.num)
    omega
  have multiplyFee : product.2 ≤ 512*(width+2)^2 :=
    (canonical_charges xWidth (Nat.le_succ_of_le num)).2
  have dividedFee : divided.steps ≤ 1024*(2*width+2)^2 :=
    BinaryDivision.divide_charge_bound productWidth (by omega)
  have quotientWidth : divided.quotient.length ≤ 2*width+1 := by
    change (BinaryDivision.divide product.1 weight.den).quotient.length ≤ _
    rw [(BinaryDivision.divide_spec product.1 weight.den).2.2.1]
    exact ((Nat.size_le_size (Nat.div_le_self _ _)).trans (Nat.size_le.mpr (value_lt _))).trans productWidth
  have decodedFee : (DirectNaturalView.decode divided.quotient).2 ≤ 16*(2*width+2)^2 := by
    rw [DirectNaturalView.decode_eq]
    exact (BinaryNaturalView.decode_paid _).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
  refine ⟨?_,?_⟩
  · simp only [count,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,run_value]
  · change product.2+divided.steps+8+(DirectNaturalView.decode divided.quotient).2+4 ≤ _
    unfold budget
    omega

def arc {n : ℕ} (vertices : Bits) (A : Adjacency n) (w : Weights n) (e : Edge n) : ℕ × ℕ :=
  if A[e.1.val][e.2.val] then
    let q := count vertices w[e.1.val][e.2.val]
    (q.1,q.2+8)
  else (0,8)

theorem arc_spec {n width : ℕ} (vertices : Bits) (actual : value vertices = n)
    (A : Adjacency n) (w : Weights n) (e : Edge n)
    (size : vertices.length ≤ width) (word : BinaryRational.StoredBounded w[e.1.val][e.2.val] width) :
    (arc vertices A w e).1=RationalUnitBudgetEdgeFamily.quota A w e ∧
      (arc vertices A w e).2 ≤ budget width+8 := by
  cases present : A[e.1.val][e.2.val] with
  | false =>
    simp [arc,RationalUnitBudgetEdgeFamily.quota,RationalEdgeDecomposition.originalWeight,present]
  | true =>
    obtain ⟨result,paid⟩ := count_spec vertices w[e.1.val][e.2.val] size word.1 word.2
    simp only [arc,RationalUnitBudgetEdgeFamily.quota,RationalEdgeDecomposition.originalWeight,present,ite_true]
    rw [result,actual]
    refine ⟨rfl,?_⟩
    omega

end DirectedFlowCutGap.BinaryUnitBudgetQuota
