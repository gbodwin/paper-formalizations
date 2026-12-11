import DirectedFlowCutGap.MachineNaturalCompare
import DirectedFlowCutGap.MachineNaturalDifference
import DirectedFlowCutGap.MachineNaturalTrim

/-! Execute each comparison and subtraction of binary long division with
the addressed word programs. Host recursion sequences the word calls from
the most significant bit and charges their observed execution. -/
namespace DirectedFlowCutGap.MachineNaturalDivision

open BinaryArithmetic (Bits value)
open BinaryDivision (Division)

private def reduction (trial divisor : Bits) := MachineNaturalCompare.runWords divisor trial

private theorem reduction_value (trial divisor : Bits) :
    (reduction trial divisor).1 = !(BinaryArithmetic.compare trial divisor).less := by
  have addressed := (MachineNaturalCompare.runWords_spec divisor trial).1
  have logical := (BinaryArithmetic.compare_spec trial divisor).1
  have negated : (!(BinaryArithmetic.compare trial divisor).less) = true ↔ ¬ value trial < value divisor := by
    cases flag : (BinaryArithmetic.compare trial divisor).less <;> simp_all
  apply Bool.eq_iff_iff.mpr
  rw [reduction,addressed,(BinaryArithmetic.lessEqual_spec _ _).1,negated,not_lt]

/-- The branch word agrees with the fixed-width raw subtraction convention
in the previously verified long division. -/
def divideCore : Bits → Bits → Division
  | [],_ => ⟨[],[],1⟩
  | bit::rest,divisor =>
    let prior := divideCore rest divisor
    let trial := bit::prior.remainder
    let checked := reduction trial divisor
    if checked.1 then
      let remainder := MachineNaturalDifference.runWords trial divisor
      ⟨true::prior.quotient,remainder.1,prior.steps+checked.2+remainder.2+64⟩
    else
      ⟨false::prior.quotient,trial,prior.steps+checked.2+64⟩

theorem divideCore_words (numerator divisor : Bits) :
    (divideCore numerator divisor).quotient = (BinaryDivision.divideCore numerator divisor).quotient ∧
    (divideCore numerator divisor).remainder = (BinaryDivision.divideCore numerator divisor).remainder := by
  induction numerator with
  | nil => exact ⟨rfl,rfl⟩
  | cons bit rest ih =>
    let trial := bit::(BinaryDivision.divideCore rest divisor).remainder
    have subtract := (MachineNaturalDifference.runWords_spec trial divisor).1
    change (MachineNaturalDifference.runWords trial divisor).1 = (BinaryDivision.subtractCore false trial divisor).1 at subtract
    dsimp only [trial] at subtract
    by_cases smaller : (BinaryArithmetic.compare (bit::(BinaryDivision.divideCore rest divisor).remainder) divisor).less = true
    · simp [divideCore,BinaryDivision.divideCore,ih.1,ih.2,reduction_value,smaller]
    · have reaches := Bool.eq_false_of_not_eq_true smaller
      simp [divideCore,BinaryDivision.divideCore,ih.1,ih.2,reduction_value,reaches,subtract]

def stepBudget (width : ℕ) : ℕ :=
  MachineNaturalCompare.wordBudget width + MachineNaturalDifference.wordBudget width + 64

theorem stepBudget_mono {small large : ℕ} (order : small ≤ large) : stepBudget small ≤ stepBudget large :=
  Nat.add_le_add_right (Nat.add_le_add (MachineNaturalCompare.wordBudget_mono order)
    (MachineNaturalDifference.wordBudget_mono order)) _

theorem divideCore_paid {width : ℕ} (numerator divisor : Bits) (fits : numerator.length+divisor.length ≤ width) :
    (divideCore numerator divisor).steps ≤ 1+numerator.length*stepBudget width := by
  induction numerator with
  | nil => simp [divideCore]
  | cons bit rest ih =>
    let prior := divideCore rest divisor
    let trial := bit::prior.remainder
    have previous := ih (by simp only [List.length_cons] at fits; omega)
    have rWidth : prior.remainder.length ≤ rest.length := by
      dsimp only [prior]
      rw [(divideCore_words rest divisor).2]
      exact (BinaryDivision.divideCore_bounds rest divisor).2.1
    have frameFits : trial.length+divisor.length ≤ width := by
      simp only [trial,List.length_cons] at ⊢ fits
      omega
    have compared := (MachineNaturalCompare.runWords_spec divisor trial).2.trans
      (MachineNaturalCompare.wordBudget_mono (by omega : divisor.length+trial.length ≤ width))
    have subtracted := (MachineNaturalDifference.runWords_spec trial divisor).2.trans
      (MachineNaturalDifference.wordBudget_mono frameFits)
    change (reduction trial divisor).2 ≤ _ at compared
    change prior.steps ≤ _ at previous
    change (if (reduction trial divisor).1 then
        (⟨true::prior.quotient,(MachineNaturalDifference.runWords trial divisor).1,
          prior.steps+(reduction trial divisor).2+(MachineNaturalDifference.runWords trial divisor).2+64⟩ : Division)
      else ⟨false::prior.quotient,trial,prior.steps+(reduction trial divisor).2+64⟩).steps ≤ _
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    unfold stepBudget at previous ⊢
    split <;> dsimp only <;> omega

def divide (numerator divisor : Bits) : Division :=
  let zero := MachineNaturalCompare.runWords divisor []
  if zero.1 then
    let rest := MachineNaturalTrim.runWord numerator
    ⟨[],rest.1,zero.2+rest.2+16⟩
  else
    let raw := divideCore numerator divisor
    let quotient := MachineNaturalTrim.runWord raw.quotient
    let rest := MachineNaturalTrim.runWord raw.remainder
    ⟨quotient.1,rest.1,zero.2+raw.steps+quotient.2+rest.2+32⟩

private theorem zero_value (divisor : Bits) :
    (MachineNaturalCompare.runWords divisor []).1 = (BinaryArithmetic.isZero divisor).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [(MachineNaturalCompare.runWords_spec divisor []).1,(BinaryArithmetic.lessEqual_spec divisor []).1,
    (BinaryArithmetic.isZero_spec divisor).1]
  change value divisor ≤ 0 ↔ value divisor = 0
  omega

theorem divide_words (numerator divisor : Bits) :
    (divide numerator divisor).quotient = (BinaryDivision.divide numerator divisor).quotient ∧
    (divide numerator divisor).remainder = (BinaryDivision.divide numerator divisor).remainder := by
  obtain ⟨quotient,rest⟩ := divideCore_words numerator divisor
  by_cases zero : (BinaryArithmetic.isZero divisor).1 = true
  · simp [divide,BinaryDivision.divide,zero_value,zero,(MachineNaturalTrim.runWord_spec numerator).1]
  · simp [divide,BinaryDivision.divide,zero_value,zero,quotient,rest,(MachineNaturalTrim.runWord_spec _).1]

theorem divide_value (numerator divisor : Bits) :
    value (divide numerator divisor).quotient = value numerator / value divisor ∧
    value (divide numerator divisor).remainder = value numerator % value divisor := by
  have exactWords := divide_words numerator divisor
  rw [exactWords.1,exactWords.2]
  exact ⟨(BinaryDivision.divide_spec numerator divisor).1,(BinaryDivision.divide_spec numerator divisor).2.1⟩

def budget (width : ℕ) : ℕ :=
  MachineNaturalCompare.wordBudget width + (1+width*stepBudget width) + 2*MachineNaturalTrim.budget width+32

theorem budget_mono {small large : ℕ} (fits : small ≤ large) : budget small ≤ budget large := by
  have compared := MachineNaturalCompare.wordBudget_mono fits
  have stepped := stepBudget_mono fits
  have trimmed := MachineNaturalTrim.budget_mono fits
  unfold budget
  gcongr

theorem budget_polynomial (width : ℕ) : budget width ≤ 10^12*(width+1)^4 := by
  unfold budget stepBudget MachineNaturalCompare.wordBudget MachineNaturalCompare.budget MachineNaturalCompare.fuel
    MachineNaturalDifference.wordBudget MachineNaturalDifference.budget MachineNaturalDifference.fuel
    MachineNaturalTrim.budget MachineNaturalTrim.observationBudget MachineNaturalTrim.fuel AddressedWordOutput.budget
  ring_nf
  gcongr <;> omega

theorem divide_paid {width : ℕ} (numerator divisor : Bits) (fits : numerator.length+divisor.length ≤ width) :
    (divide numerator divisor).steps ≤ budget width := by
  let compared := MachineNaturalCompare.runWords divisor []
  have zeroFee : compared.2 ≤ MachineNaturalCompare.wordBudget width :=
    (MachineNaturalCompare.runWords_spec divisor []).2.trans
      (MachineNaturalCompare.wordBudget_mono (by simp only [List.length_nil,add_zero]; omega))
  unfold divide
  dsimp only
  split
  · dsimp only [budget]
    have fee := (MachineNaturalTrim.runWord_spec numerator).2.trans (MachineNaturalTrim.budget_mono (by omega : numerator.length ≤ width))
    change compared.2+(MachineNaturalTrim.runWord numerator).2+16 ≤ _
    omega
  · dsimp only [budget]
    obtain ⟨q,r⟩ := divideCore_words numerator divisor
    obtain ⟨qWidth,rWidth,_⟩ := BinaryDivision.divideCore_bounds numerator divisor
    have qFit : (divideCore numerator divisor).quotient.length ≤ width := by rw [q,qWidth]; omega
    have rFit : (divideCore numerator divisor).remainder.length ≤ width := by rw [r]; omega
    have qFee := (MachineNaturalTrim.runWord_spec (divideCore numerator divisor).quotient).2.trans (MachineNaturalTrim.budget_mono qFit)
    have rFee := (MachineNaturalTrim.runWord_spec (divideCore numerator divisor).remainder).2.trans (MachineNaturalTrim.budget_mono rFit)
    have core := (divideCore_paid numerator divisor fits).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right (stepBudget width) (by omega : numerator.length ≤ width)) 1)
    change compared.2+(divideCore numerator divisor).steps +
      (MachineNaturalTrim.runWord (divideCore numerator divisor).quotient).2 +
      (MachineNaturalTrim.runWord (divideCore numerator divisor).remainder).2+32 ≤ _
    omega

end DirectedFlowCutGap.MachineNaturalDivision
