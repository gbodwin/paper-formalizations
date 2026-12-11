import DirectedFlowCutGap.MachineNaturalProduct
import DirectedFlowCutGap.MachineNaturalCompare

/-! Compare two raw fractions by executing two addressed products and two
addressed comparisons. The bit arithmetic accepts noncanonical padding. -/
namespace DirectedFlowCutGap.MachineRationalCrossCompare

open scoped NNReal
open BinaryArithmetic (Bits value mul)

private def productWords (left right : Bits) : Bits × ℕ :=
  let source := MachineNaturalProduct.input left right
  let seen := MachineNaturalProduct.observe (source++[]) (MachineNaturalProduct.fuel (left.length+right.length))
  (seen.1.elim [] Prod.fst,seen.2+8*(source.length+1))

private def productBudget (width : ℕ) : ℕ := MachineNaturalProduct.budget width+8*(2*width+3)

private theorem productBudget_mono {small large : ℕ} (order : small ≤ large) :
    productBudget small ≤ productBudget large := by
  unfold productBudget MachineNaturalProduct.budget MachineNaturalProduct.fuel AddressedWordOutput.budget
  gcongr

private theorem productWords_spec (left right : Bits) :
    (productWords left right).1 = (mul left right).1 ∧
    (productWords left right).2 ≤ productBudget (left.length+right.length) := by
  obtain ⟨seen,paid⟩ := MachineNaturalProduct.observe_spec left right []
  simp only [productWords,seen,Option.elim_some,true_and,productBudget]
  refine Nat.add_le_add paid (Nat.mul_le_mul_left 8 ?_)
  simp only [MachineNaturalProduct.input,List.length_append,SelfDelimitedWordProgram.encode_length]
  omega

/-- Return the two weak comparisons of the same cross products. Both are
true exactly when those products agree. -/
def runWords (leftNum leftDen rightNum rightDen : Bits) : (Bool × Bool) × ℕ :=
  let left := productWords leftNum rightDen
  let right := productWords rightNum leftDen
  let forward := MachineNaturalCompare.runWords left.1 right.1
  let backward := MachineNaturalCompare.runWords right.1 left.1
  ((forward.1,backward.1),left.2+right.2+forward.2+backward.2+8)

def budget (width : ℕ) : ℕ :=
  2*productBudget width+2*MachineNaturalCompare.wordBudget (4*width+2)+8

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem runWords_spec {width : ℕ} (leftNum leftDen rightNum rightDen : Bits)
    (fits : leftNum.length+leftDen.length+rightNum.length+rightDen.length ≤ width) :
    let reached := runWords leftNum leftDen rightNum rightDen
    (reached.1.1 = true ↔ value leftNum * value rightDen ≤ value rightNum * value leftDen) ∧
    (reached.1.2 = true ↔ value rightNum * value leftDen ≤ value leftNum * value rightDen) ∧
    reached.2 ≤ budget width := by
  let left := productWords leftNum rightDen
  let right := productWords rightNum leftDen
  obtain ⟨leftValue,leftPaid⟩ := productWords_spec leftNum rightDen
  obtain ⟨rightValue,rightPaid⟩ := productWords_spec rightNum leftDen
  have leftWidth : left.1.length ≤ 2*width+1 := by
    change (productWords leftNum rightDen).1.length ≤ _
    rw [leftValue]
    exact (MachineNaturalProduct.output_length leftNum rightDen).trans (by omega)
  have rightWidth : right.1.length ≤ 2*width+1 := by
    change (productWords rightNum leftDen).1.length ≤ _
    rw [rightValue]
    exact (MachineNaturalProduct.output_length rightNum leftDen).trans (by omega)
  have leftProduct : value left.1 = value leftNum * value rightDen := by
    dsimp only [left]
    rw [leftValue,(BinaryArithmetic.mul_spec _ _).1]
  have rightProduct : value right.1 = value rightNum * value leftDen := by
    dsimp only [right]
    rw [rightValue,(BinaryArithmetic.mul_spec _ _).1]
  obtain ⟨forward,forwardPaid⟩ := MachineNaturalCompare.runWords_spec left.1 right.1
  obtain ⟨backward,backwardPaid⟩ := MachineNaturalCompare.runWords_spec right.1 left.1
  dsimp only [runWords]
  dsimp only [left,right] at forward backward leftProduct rightProduct
  refine ⟨?_,?_,?_⟩
  · rw [forward,(BinaryArithmetic.lessEqual_spec _ _).1,leftProduct,rightProduct]
  · rw [backward,(BinaryArithmetic.lessEqual_spec _ _).1,leftProduct,rightProduct]
  · have ls := leftPaid.trans (productBudget_mono (by omega : leftNum.length+rightDen.length ≤ width))
    have rs := rightPaid.trans (productBudget_mono (by omega : rightNum.length+leftDen.length ≤ width))
    have fs := forwardPaid.trans (MachineNaturalCompare.wordBudget_mono (by omega : left.1.length+right.1.length ≤ 4*width+2))
    have bs := backwardPaid.trans (MachineNaturalCompare.wordBudget_mono (by omega : right.1.length+left.1.length ≤ 4*width+2))
    change left.2 ≤ productBudget width at ls
    change right.2 ≤ productBudget width at rs
    dsimp only [left,right] at ls rs fs bs
    dsimp only [budget]
    omega

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem runWords_rational_eq (left right : BinaryRational.Fraction) :
    let reached := runWords left.num left.den right.num right.den
    (reached.1.1 && reached.1.2) = true ↔
      (value left.num : ℝ≥0)/value left.den = (value right.num : ℝ≥0)/value right.den := by
  let width := left.num.length+left.den.length+right.num.length+right.den.length
  obtain ⟨forward,backward,_⟩ := runWords_spec left.num left.den right.num right.den (le_refl width)
  have leftPos : (0 : ℝ≥0) < value left.den := by exact_mod_cast left.den_pos
  have rightPos : (0 : ℝ≥0) < value right.den := by exact_mod_cast right.den_pos
  have fractions : value left.num * value right.den = value right.num * value left.den ↔
      (value left.num : ℝ≥0)/value left.den = (value right.num : ℝ≥0)/value right.den := by
    rw [div_eq_div_iff leftPos.ne' rightPos.ne']
    simp only [← Nat.cast_mul,Nat.cast_inj]
  have ordered : value left.num * value right.den ≤ value right.num * value left.den ∧
      value right.num * value left.den ≤ value left.num * value right.den ↔
      value left.num * value right.den = value right.num * value left.den := by
    exact ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩
  exact (Iff.of_eq (Bool.and_eq_true _ _)).trans ((and_congr forward backward).trans (ordered.trans fractions))

end DirectedFlowCutGap.MachineRationalCrossCompare
