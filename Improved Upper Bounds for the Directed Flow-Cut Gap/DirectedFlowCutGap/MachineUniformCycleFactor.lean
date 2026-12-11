import DirectedFlowCutGap.MachineNaturalDivision
import DirectedFlowCutGap.MachineNaturalSum
import DirectedFlowCutGap.MachineRationalCrossCompare
import DirectedFlowCutGap.UniformRationalCycleFactor

/-! The scalar uniform-cycle factor uses addressed word operations. The host
sequences the calls and selects the result from their returned flags. -/
namespace DirectedFlowCutGap.MachineUniformCycleFactor

open BinaryArithmetic (Bits value)
open PeriodicCycleEdgeFactor (phaseCount)
open UniformRationalCycleFactor (exactFactor threshold)

private def previous (word : Bits) : Bits × ℕ :=
  let zero := MachineNaturalCompare.runWords word []
  if zero.1 then ([],zero.2+4)
  else
    let less := MachineNaturalDifference.runWords word [true]
    (less.1,zero.2+less.2+4)

private def predecessorBudget (width : ℕ) : ℕ :=
  MachineNaturalCompare.wordBudget width+MachineNaturalDifference.wordBudget (width+1)+4

private theorem previous_spec (word : Bits) :
    value (previous word).1 = value word-1 ∧ (previous word).1.length ≤ word.length ∧
      (previous word).2 ≤ predecessorBudget word.length := by
  let zero := MachineNaturalCompare.runWords word []
  obtain ⟨returned,fee⟩ := MachineNaturalCompare.runWords_spec word []
  have flag : zero.1 = true ↔ value word ≤ 0 := by
    change (MachineNaturalCompare.runWords word []).1 = true ↔ value word ≤ 0
    rw [returned,(BinaryArithmetic.lessEqual_spec _ _).1]
    rfl
  change zero.2 ≤ MachineNaturalCompare.wordBudget word.length at fee
  let less := MachineNaturalDifference.runWords word [true]
  obtain ⟨result,paid⟩ := MachineNaturalDifference.runWords_spec word [true]
  change less.1 = MachineNaturalDifference.output word [true] at result
  change less.2 ≤ MachineNaturalDifference.wordBudget (word.length+1) at paid
  change (let seen := if zero.1 then ([],zero.2+4) else (less.1,zero.2+less.2+4)
    ; value seen.1 = value word-1 ∧ seen.1.length ≤ word.length ∧ seen.2 ≤ predecessorBudget word.length)
  by_cases isZero : zero.1 = true
  · have vanishes := flag.mp isZero
    simp only [isZero,ite_true,BinaryArithmetic.value,List.length_nil,zero_le,true_and,predecessorBudget]
    exact ⟨by omega,by omega⟩
  · have nonzero : value [true] ≤ value word := by
      have positive : ¬ value word ≤ 0 := fun claim => isZero (flag.mpr claim)
      simpa only [BinaryArithmetic.value,Bool.toNat_true,Nat.mul_zero,Nat.add_zero] using
        (Nat.one_le_iff_ne_zero.mpr (by omega) : 1 ≤ value word)
    rw [ite_eq_right isZero]
    dsimp only [predecessorBudget]
    refine ⟨?_,?_,by omega⟩
    · rw [result,MachineNaturalDifference.output_value nonzero]
      rfl
    · rw [result]
      exact (BinaryDivision.subtractCore_bounds false word [true]).1.le

private def advance (word : Bits) : Bits × ℕ :=
  let source := MachineNaturalSum.input word [true]
  let read := MachineNaturalSum.observe (source++[]) (MachineNaturalSum.fuel (word.length+1))
  (read.1.elim [] Prod.fst,read.2+8*(source.length+1))

private def advanceBudget (width : ℕ) : ℕ := MachineNaturalSum.budget (width+1)+8*(2*width+5)

private theorem advance_spec (word : Bits) :
    value (advance word).1 = value word+1 ∧ (advance word).1.length ≤ word.length+1 ∧
      (advance word).2 ≤ advanceBudget word.length := by
  obtain ⟨seen,paid⟩ := MachineNaturalSum.observe_spec word [true] []
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at seen paid
  unfold advance advanceBudget
  dsimp only
  rw [seen]
  dsimp only [Option.elim_some,Prod.fst]
  obtain ⟨number,size,_⟩ := BinaryArithmetic.add_spec false word [true]
  simp only [Bool.toNat_false,BinaryArithmetic.value,Bool.toNat_true,Nat.mul_zero,Nat.add_zero] at number
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at size
  refine ⟨number,?_,Nat.add_le_add paid (Nat.mul_le_mul_left 8 ?_)⟩
  · by_cases empty : word = []
    · subst word
      decide
    · have positive : 1 ≤ word.length := Nat.one_le_iff_ne_zero.mpr (by simpa using empty)
      simpa only [max_eq_left positive] using size
  · simp only [MachineNaturalSum.input,List.length_append,SelfDelimitedWordProgram.encode_length,
      List.length_cons,List.length_nil]
    omega

private def nextQuotient (numerator divisor : Bits) : Bits × ℕ :=
  let pred := previous numerator
  let division := MachineNaturalDivision.divide pred.1 divisor
  let next := advance division.quotient
  (next.1,pred.2+division.steps+next.2+6)

private def nextBudget (width : ℕ) : ℕ :=
  predecessorBudget width+MachineNaturalDivision.budget (2*width)+advanceBudget width+6

set_option maxHeartbeats 800000 in
private theorem next_spec {numerator divisor : Bits} {width : ℕ}
    (numFit : numerator.length ≤ width) (divFit : divisor.length ≤ width) :
    value (nextQuotient numerator divisor).1 = threshold (value divisor) (value numerator) ∧
      (nextQuotient numerator divisor).1.length ≤ numerator.length+1 ∧
      (nextQuotient numerator divisor).2 ≤ nextBudget width := by
  let pred := previous numerator
  let division := MachineNaturalDivision.divide pred.1 divisor
  obtain ⟨predVal,predLen,predFee⟩ := previous_spec numerator
  obtain ⟨divVal,_⟩ := MachineNaturalDivision.divide_value pred.1 divisor
  obtain ⟨divWord,_⟩ := MachineNaturalDivision.divide_words pred.1 divisor
  obtain ⟨nextVal,nextLen,nextFee⟩ := advance_spec division.quotient
  change value pred.1 = _ at predVal
  change pred.1.length ≤ _ at predLen
  change pred.2 ≤ _ at predFee
  have divFee : division.steps ≤ MachineNaturalDivision.budget (2*width) :=
    MachineNaturalDivision.divide_paid pred.1 divisor (by omega)
  have divLen : division.quotient.length ≤ numerator.length := by
    change (MachineNaturalDivision.divide pred.1 divisor).quotient.length ≤ _
    rw [divWord,(BinaryDivision.divide_spec _ _).2.2.1]
    apply Nat.size_le.mpr
    rw [predVal]
    exact ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans_lt (BinaryArithmetic.value_lt _)
  have predBound : pred.2 ≤ predecessorBudget width := by
    apply predFee.trans
    exact Nat.add_le_add_right (Nat.add_le_add (MachineNaturalCompare.wordBudget_mono numFit)
      (MachineNaturalDifference.wordBudget_mono (by omega))) 4
  have nextBound : (advance division.quotient).2 ≤ advanceBudget width := by
    apply nextFee.trans
    unfold advanceBudget MachineNaturalSum.budget AddressedWordOutput.budget MachineNaturalSum.fuel
    gcongr <;> exact divLen.trans numFit
  change value (advance division.quotient).1 = _ ∧ (advance division.quotient).1.length ≤ _ ∧ _
  change value division.quotient = _ at divVal
  rw [nextVal,divVal,predVal]
  refine ⟨rfl,nextLen.trans (by omega),?_⟩
  change pred.2+division.steps+(advance division.quotient).2+6 ≤ _
  unfold nextBudget
  omega

/-- Returns the exact scalar factor and the cost of the reached word calls. -/
def evaluate (vertices num den : Bits) : ℕ × ℕ :=
  let d := nextQuotient den num
  let inactive := MachineNaturalCompare.runWords vertices d.1
  if inactive.1 then (0,d.2+inactive.2+4)
  else
    let count := nextQuotient vertices d.1
    let fits := MachineRationalCrossCompare.runWords count.1 vertices num den
    (if fits.1.1 then 1 else 2,d.2+inactive.2+count.2+fits.2+8)

def budget (width : ℕ) : ℕ :=
  nextBudget (width+1)+nextBudget width+MachineNaturalCompare.wordBudget (2*width+1)+
    MachineRationalCrossCompare.budget (4*width+1)+8

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem evaluate_spec {vertices num den : Bits} {width : ℕ}
    (verticesFit : vertices.length ≤ width) (numFit : num.length ≤ width) (denFit : den.length ≤ width) :
    (evaluate vertices num den).1 = exactFactor (value vertices) (value num) (value den) ∧
    (evaluate vertices num den).2 ≤ budget width := by
  let d := nextQuotient den num
  let inactive := MachineNaturalCompare.runWords vertices d.1
  let count := nextQuotient vertices d.1
  let fits := MachineRationalCrossCompare.runWords count.1 vertices num den
  obtain ⟨dVal,dLen,dFee⟩ := next_spec denFit numFit
  change value d.1 = _ at dVal
  change d.1.length ≤ _ at dLen
  change d.2 ≤ _ at dFee
  obtain ⟨returned,fee⟩ := MachineNaturalCompare.runWords_spec vertices d.1
  have flag : inactive.1 = true ↔ value vertices ≤ value d.1 := by
    change (MachineNaturalCompare.runWords vertices d.1).1 = true ↔ _
    rw [returned,(BinaryArithmetic.lessEqual_spec _ _).1]
  have inFee : inactive.2 ≤ MachineNaturalCompare.wordBudget (2*width+1) :=
    fee.trans (MachineNaturalCompare.wordBudget_mono (by omega))
  obtain ⟨countVal,countLen,countFee⟩ := next_spec
    (numerator:=vertices) (divisor:=d.1) (by omega : vertices.length ≤ width+1) (by omega : d.1.length ≤ width+1)
  change value count.1 = _ at countVal
  change count.1.length ≤ _ at countLen
  change count.2 ≤ _ at countFee
  obtain ⟨enough,_,crossFee⟩ := MachineRationalCrossCompare.runWords_spec count.1 vertices num den
    (by omega : count.1.length+vertices.length+num.length+den.length ≤ 4*width+1)
  change (fits.1.1 = true ↔ value count.1*value den ≤ value num*value vertices) at enough
  change fits.2 ≤ _ at crossFee
  rw [countVal,dVal,Nat.mul_comm (value num) (value vertices)] at enough
  rw [dVal] at flag
  let d₀ := threshold (value num) (value den)
  change (inactive.1 = true ↔ value vertices ≤ d₀) at flag
  change (let out := if inactive.1 then (0,d.2+inactive.2+4)
    else (if fits.1.1 then 1 else 2,d.2+inactive.2+count.2+fits.2+8);
    out.1 = (if value vertices ≤ d₀ then 0 else if phaseCount (value vertices) d₀*value den ≤ value vertices*value num then 1 else 2)
    ∧ out.2 ≤ budget width)
  by_cases small : inactive.1 = true
  · simp only [small,flag.mp small,ite_true,true_and,budget]
    omega
  · have active : ¬ value vertices ≤ d₀ := fun h => small (flag.mpr h)
    rw [ite_eq_right small,ite_eq_right active]
    dsimp only [budget]
    refine ⟨?_,by omega⟩
    have sameThreshold : threshold d₀ (value vertices) = phaseCount (value vertices) d₀ := rfl
    change (fits.1.1 = true ↔ threshold d₀ (value vertices)*value den ≤ value vertices*value num) at enough
    rw [sameThreshold] at enough
    by_cases le : fits.1.1 = true
    · rw [ite_eq_left le,ite_eq_left (enough.mp le)]
    · rw [ite_eq_right le,ite_eq_right (fun h => le (enough.mpr h))]

private theorem crossBudget (w : ℕ) :
    MachineRationalCrossCompare.budget w =
      2*(MachineNaturalProduct.budget w+8*(2*w+3))+2*MachineNaturalCompare.wordBudget (4*w+2)+8 := rfl

set_option maxHeartbeats 800000 in
theorem budget_polynomial (width : ℕ) : budget width ≤ 10^14*(width+2)^6 := by
  have first := MachineNaturalDivision.budget_polynomial (2*(width+1))
  have second := MachineNaturalDivision.budget_polynomial (2*width)
  unfold budget nextBudget
  calc
    _ ≤ predecessorBudget (width+1)+10^12*(2*(width+1)+1)^4+advanceBudget (width+1)+6+
          (predecessorBudget width+10^12*(2*width+1)^4+advanceBudget width+6)+
          MachineNaturalCompare.wordBudget (2*width+1)+MachineRationalCrossCompare.budget (4*width+1)+8 := by
      omega
    _ ≤ _ := by
      rw [crossBudget]
      unfold predecessorBudget advanceBudget MachineNaturalCompare.wordBudget MachineNaturalCompare.budget
        MachineNaturalCompare.fuel MachineNaturalDifference.wordBudget MachineNaturalDifference.budget
        MachineNaturalDifference.fuel MachineNaturalSum.budget MachineNaturalSum.fuel
        MachineNaturalProduct.budget MachineNaturalProduct.fuel AddressedWordOutput.budget
      ring_nf
      omega

end DirectedFlowCutGap.MachineUniformCycleFactor
