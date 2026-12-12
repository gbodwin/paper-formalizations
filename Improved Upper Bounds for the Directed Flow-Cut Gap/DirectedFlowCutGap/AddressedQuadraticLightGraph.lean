import DirectedFlowCutGap.RationalQuadraticCorridorGuard
import DirectedFlowCutGap.CandidateEnumeration
import DirectedFlowCutGap.EncodedArrayStorage

/-! Construct the light graph of the quadratic corridor using one
binary coefficient and raw fraction comparisons on actual arcs. -/
namespace DirectedFlowCutGap.AddressedQuadraticLightGraph

open scoped NNRat
open BinaryArithmetic (Bits value mulCanonical)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)

private def forty : Bits := [false,false,false,true,false,true]

private def scale (factor : Bits) : Bits × ℕ := mulCanonical forty factor

private theorem scale_value (factor : Bits) : value (scale factor).1 = 40*value factor :=
  (BinaryArithmetic.canonical_values forty factor).2.1

private def field (coefficient : Bits) (weight : Fraction) : Bool × ℕ :=
  let scaled := mulCanonical coefficient weight.num
  let compared := BinaryArithmetic.compare scaled.1 weight.den
  (compared.less,scaled.2+compared.steps+4)

private theorem field_iff (coefficient : Bits) (weight : Fraction) :
    (field coefficient weight).1 = true ↔
      (value coefficient : ℚ≥0) * (decode weight).value < 1 := by
  simp only [field,(BinaryArithmetic.compare_spec _ _).1,
    (BinaryArithmetic.canonical_values _ _).2.1]
  change value coefficient*value weight.num < value weight.den ↔
    (value coefficient : ℚ≥0)*((value weight.num : ℚ≥0)/(value weight.den : ℚ≥0)) < 1
  have positive : (0 : ℚ≥0) < (value weight.den : ℚ≥0) := by exact_mod_cast weight.den_pos
  rw [← mul_div_assoc,div_lt_iff₀ positive,one_mul]
  norm_cast

private def row {n : ℕ} (coeff : Bits) (arcs : Vector Bool n) (weights : Vector Fraction n) :
    Vector Bool n × ℕ :=
  EncodedRoundingInput.tabulate fun t =>
    let edge := EncodedArrayStorage.readCallback arcs t
    if edge.1 then
      let weight := EncodedArrayStorage.readCallback weights t
      let light := field coeff weight.1
      (light.1,edge.2+weight.2+light.2+4)
    else
      (false,edge.2+3)

def build {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : Bits) : Adjacency n × ℕ :=
  let coefficient := scale factor
  let rows := EncodedRoundingInput.tabulate fun s =>
    let edges := EncodedArrayStorage.readCallback A s
    let weights := EncodedArrayStorage.readCallback w s
    let light := row coefficient.1 edges.1 weights.1
    (light.1,edges.2+weights.2+light.2+3)
  (rows.1,coefficient.2+rows.2+3)

private theorem build_cell {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : Bits) (s t : Fin n) :
    (build A w factor).1[s.val][t.val] =
      (RationalQuadraticCorridorGuard.lightAdjacency A w (value factor))[s.val][t.val] := by
  simp only [build,EncodedRoundingInput.tabulate_get,EncodedArrayStorage.readCallback,
    row,RationalQuadraticCorridorGuard.lightAdjacency,Vector.getElem_ofFn,Fin.eta]
  let selected := field (scale factor).1 w[s.val][t.val]
  let present := A[s.val][t.val]
  change (if present = true then (selected.1,14+selected.2+4) else (false,10)).1 =
    (present && decide (40 * (value factor : ℚ≥0) * (decode w[s.val][t.val]).value < 1))
  by_cases edge : present = true
  · rw [ite_eq_left edge,edge,Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    change (field (scale factor).1 w[s.val][t.val]).1 = true ↔ _
    rw [field_iff,scale_value,decide_eq_true_eq,Nat.cast_mul]
    rfl
  · rw [ite_eq_right edge]
    have absent : present = false := Bool.eq_false_iff.mpr edge
    rw [absent]
    rfl

theorem build_refines {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : Bits) :
    (build A w factor).1 = RationalQuadraticCorridorGuard.lightAdjacency A w (value factor) := by
  apply Vector.ext
  intro s inside
  apply Vector.ext
  intro t reached
  exact build_cell A w factor ⟨s,inside⟩ ⟨t,reached⟩

private theorem product_width (left right : Bits) :
    (mulCanonical left right).1.length ≤ left.length+right.length := by
  rw [(BinaryArithmetic.canonical_values left right).2.2.2]
  exact (CandidateEnumeration.size_mul_le (value left) (value right)).trans
    (Nat.add_le_add (Nat.size_le.mpr (BinaryArithmetic.value_lt left))
      (Nat.size_le.mpr (BinaryArithmetic.value_lt right)))

def fieldBudget (width : ℕ) : ℕ :=
  512*(width+1)^2 + 16*(2*width+1) + 4

private theorem field_paid {width : ℕ} (coeff : Bits) (weight : Fraction)
    (coeffFits : coeff.length ≤ width) (weightFits : StoredBounded weight width) :
    (field coeff weight).2 ≤ fieldBudget width := by
  let scaled := mulCanonical coeff weight.num
  have numeratorFits := weightFits.1
  have productPaid := (BinaryArithmetic.canonical_charges coeffFits weightFits.1).2
  have scaledFits : scaled.1.length ≤ 2*width :=
    (product_width coeff weight.num).trans (by omega)
  have compared := (BinaryArithmetic.compare_spec scaled.1 weight.den).2.2
  have argumentFits : max scaled.1.length weight.den.length ≤ 2*width :=
    max_le scaledFits (weightFits.2.trans (by omega))
  change scaled.2 ≤ _ at productPaid
  change scaled.2 + (BinaryArithmetic.compare scaled.1 weight.den).steps + 4 ≤ _
  unfold fieldBudget
  omega

private def rowBudget (n width : ℕ) : ℕ :=
  n*(18 + fieldBudget width) + EncodedRoundingInput.arrayBound n

private theorem row_paid {n width : ℕ} (coeff : Bits) (arcs : Vector Bool n) (values : Vector Fraction n)
    (coeffFits : coeff.length ≤ width)
    (weightsFit : ∀ t : Fin n, StoredBounded values[t.val] width) :
    (row coeff arcs values).2 ≤ rowBudget n width := by
  unfold row rowBudget
  apply EncodedRoundingInput.tabulate_bound
  intro t
  dsimp only [EncodedArrayStorage.readCallback]
  split
  · have paid := field_paid coeff values[t.val] coeffFits (weightsFit t)
    omega
  · have nonnegative : 0 ≤ fieldBudget width := Nat.zero_le _
    omega

def budget (n width : ℕ) : ℕ :=
  512*(width+7)^2 + (n*(17 + rowBudget n (width+6)) + EncodedRoundingInput.arrayBound n) + 3

theorem build_paid {n width : ℕ} (A : Adjacency n) (w : Weights n) (factor : Bits)
    (factorFits : factor.length ≤ width)
    (inputFits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (build A w factor).2 ≤ budget n width := by
  let coefficient := scale factor
  have wide : width ≤ width+6 := by omega
  have fixed : forty.length ≤ width+6 := by simp [forty]
  have coeffPaid := (BinaryArithmetic.canonical_charges fixed (factorFits.trans wide)).2
  have coeffFits : coefficient.1.length ≤ width+6 := by
    have bits := product_width forty factor
    change coefficient.1.length ≤ _ at bits
    have fixedLength : forty.length = 6 := rfl
    omega
  have rowsPaid : (EncodedRoundingInput.tabulate fun s : Fin n =>
      let edges := EncodedArrayStorage.readCallback A s
      let values := EncodedArrayStorage.readCallback w s
      let light := row coefficient.1 edges.1 values.1
      (light.1,edges.2+values.2+light.2+3)).2 ≤
      n*(17+rowBudget n (width+6))+EncodedRoundingInput.arrayBound n := by
    apply EncodedRoundingInput.tabulate_bound
    intro s
    have paid := row_paid coefficient.1 A[s.val] w[s.val] coeffFits fun t =>
      BinaryFractionalWalkBounds.stored_mono (inputFits s t) wide
    change 7+7+(row coefficient.1 A[s.val] w[s.val]).2+3 ≤ _
    omega
  exact Nat.add_le_add_right (Nat.add_le_add coeffPaid rowsPaid) 3

end DirectedFlowCutGap.AddressedQuadraticLightGraph
