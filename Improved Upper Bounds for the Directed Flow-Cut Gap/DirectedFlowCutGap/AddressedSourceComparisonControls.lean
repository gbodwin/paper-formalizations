import DirectedFlowCutGap.MachineNaturalSum
import DirectedFlowCutGap.MachineNaturalProduct
import DirectedFlowCutGap.DirectNaturalView
import DirectedFlowCutGap.CandidateEnumeration

/-! Count the literal source and compute the final price comparison's
row and field bounds with the fixed arithmetic programs. -/
namespace DirectedFlowCutGap.AddressedSourceComparisonControls

open BinaryArithmetic (Bits)
open Polynomial

structure Controls where
  rowCount : ℕ
  fieldWidth : ℕ
  paid : ℕ

def fromLength (line : Bool) (length : ℕ) : Controls :=
  let width := MachineNaturalSum.runNat length 1
  if line then
    let twice := MachineNaturalProduct.runNat length 2
    let square := MachineNaturalProduct.runNat length length
    let count := MachineNaturalSum.runNat twice.1 square.1
    ⟨count.1,width.1,width.2+twice.2+square.2+count.2+12⟩
  else ⟨length,width.1,width.2+12⟩

def arithmeticBudget {R : Type*} [Semiring R] (size : R) : R :=
  let cap := 4*(size+1)
  2*MachineNaturalSum.naturalBudget cap+2*MachineNaturalProduct.naturalBudget cap+12

theorem arithmeticBudget_eval (size : Polynomial ℕ) (x : ℕ) :
    (arithmeticBudget size).eval x = arithmeticBudget (size.eval x) := by
  simp only [arithmeticBudget,MachineNaturalSum.naturalBudget_eval,MachineNaturalProduct.naturalBudget_eval,
    eval_add,eval_mul,eval_ofNat,eval_one]

theorem arithmeticBudget_mono {a b : ℕ} (bound : a ≤ b) : arithmeticBudget a ≤ arithmeticBudget b := by
  have cap : 4*(a+1) ≤ 4*(b+1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right bound 1)
  have plus := Nat.mul_le_mul_left 2 (MachineNaturalSum.naturalBudget_mono cap)
  have times := Nat.mul_le_mul_left 2 (MachineNaturalProduct.naturalBudget_mono cap)
  exact Nat.add_le_add_right (Nat.add_le_add plus times) 12

attribute [local irreducible] MachineNaturalSum.runNat MachineNaturalProduct.runNat

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
theorem fromLength_spec (line : Bool) (length : ℕ) :
    let controls := fromLength line length
    controls.rowCount = (if line then length*2+length*length else length) ∧
    controls.fieldWidth = length+1 ∧ controls.paid ≤ arithmeticBudget length.size := by
  let cap := 4*(length.size+1)
  let width := MachineNaturalSum.runNat length 1
  obtain ⟨widthValue,widthPaid⟩ := MachineNaturalSum.runNat_spec length 1
  have one : (1 : ℕ).size = 1 := by decide
  have two : (2 : ℕ).size = 2 := by decide
  have widthFits : length.size+(1 : ℕ).size ≤ cap := by rw [one]; dsimp only [cap]; omega
  have widthWork : width.2 ≤ MachineNaturalSum.naturalBudget cap :=
    widthPaid.trans (MachineNaturalSum.naturalBudget_mono widthFits)
  change (fromLength line length).rowCount = _ ∧ (fromLength line length).fieldWidth = _ ∧
    (fromLength line length).paid ≤ _
  cases line
  · change length = length ∧ width.1 = length+1 ∧ width.2+12 ≤ arithmeticBudget length.size
    refine ⟨rfl,widthValue,?_⟩
    change width.2+12 ≤ 2*MachineNaturalSum.naturalBudget cap+2*MachineNaturalProduct.naturalBudget cap+12
    omega
  · let twice := MachineNaturalProduct.runNat length 2
    let square := MachineNaturalProduct.runNat length length
    let count := MachineNaturalSum.runNat twice.1 square.1
    obtain ⟨twiceValue,twicePaid⟩ := MachineNaturalProduct.runNat_spec length 2
    obtain ⟨squareValue,squarePaid⟩ := MachineNaturalProduct.runNat_spec length length
    change twice.1 = length*2 at twiceValue
    change square.1 = length*length at squareValue
    obtain ⟨countValue,countPaid⟩ := MachineNaturalSum.runNat_spec twice.1 square.1
    have twiceFits : length.size+(2 : ℕ).size ≤ cap := by rw [two]; dsimp only [cap]; omega
    have squareFits : length.size+length.size ≤ cap := by dsimp only [cap]; omega
    have countFits : twice.1.size+square.1.size ≤ cap := by
      rw [twiceValue,squareValue]
      have second := CandidateEnumeration.size_mul_le length 2
      have third := CandidateEnumeration.size_mul_le length length
      rw [two] at second
      dsimp only [cap]
      omega
    have twiceWork : twice.2 ≤ MachineNaturalProduct.naturalBudget cap :=
      twicePaid.trans (MachineNaturalProduct.naturalBudget_mono twiceFits)
    have squareWork : square.2 ≤ MachineNaturalProduct.naturalBudget cap :=
      squarePaid.trans (MachineNaturalProduct.naturalBudget_mono squareFits)
    have countWork : count.2 ≤ MachineNaturalSum.naturalBudget cap :=
      countPaid.trans (MachineNaturalSum.naturalBudget_mono countFits)
    change count.1 = length*2+length*length ∧ width.1 = length+1 ∧
      width.2+twice.2+square.2+count.2+12 ≤ arithmeticBudget length.size
    refine ⟨countValue.trans (congrArg₂ Nat.add twiceValue squareValue),widthValue,?_⟩
    change _ ≤ 2*MachineNaturalSum.naturalBudget cap+2*MachineNaturalProduct.naturalBudget cap+12
    omega

def prepare (line : Bool) (source : Bits) : Controls :=
  let bits := BinaryCounters.lengthBits source
  let length := DirectNaturalView.decode bits.1
  let computed := fromLength line length.1
  { computed with paid := bits.2+length.2+computed.paid+6 }

def budget {R : Type*} [Semiring R] (length : R) : R :=
  16*(length+1)^2+16*(length+2)^2+arithmeticBudget length+6

theorem budget_eval (length : Polynomial ℕ) (x : ℕ) : (budget length).eval x = budget (length.eval x) := by
  simp only [budget,arithmeticBudget_eval,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

theorem prepare_spec (line : Bool) (source : Bits) :
    let controls := prepare line source
    let length := source.length
    controls.rowCount = (if line then length*2+length*length else length) ∧
    controls.fieldWidth = length+1 ∧ controls.paid ≤ budget length := by
  let bits := BinaryCounters.lengthBits source
  let decoded := DirectNaturalView.decode bits.1
  obtain ⟨value,wordSize,readWork⟩ := BinaryCounters.lengthBits_spec source
  have length : decoded.1 = source.length := by
    simpa only [decoded,bits,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value] using value
  have decodedWork : decoded.2 ≤ 16*(source.length+2)^2 := by
    rw [show decoded = BinaryNaturalView.decode bits.1 from DirectNaturalView.decode_eq _]
    have amount : bits.1.length+1 ≤ source.length+2 := Nat.add_le_add_right wordSize 1
    exact (BinaryNaturalView.decode_paid bits.1).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left amount 2))
  have size : source.length.size ≤ source.length := Nat.size_le.mpr Nat.lt_two_pow_self
  obtain ⟨count,width,work⟩ := fromLength_spec line source.length
  have arithmetic := work.trans (arithmeticBudget_mono size)
  change (fromLength line decoded.1).rowCount = _ ∧ (fromLength line decoded.1).fieldWidth = _ ∧
    bits.2+decoded.2+(fromLength line decoded.1).paid+6 ≤ _
  rw [length]
  exact ⟨count,width,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add readWork decodedWork) arithmetic) 6⟩

end DirectedFlowCutGap.AddressedSourceComparisonControls
