import DirectedFlowCutGap.MachineNaturalGcd
import DirectedFlowCutGap.BinaryRationalNormalize

/-! Reduce positive-denominator rational fields with the addressed GCD
and exact quotient programs. Host code sequences the word calls. -/
namespace DirectedFlowCutGap.MachineRationalNormalize

open BinaryArithmetic (value)
open BinaryRational (Fraction StoredBounded decode)
open MachineNaturalDivision (divide divide_value divide_words divide_paid)
open RawNonnegativeRational (Code)

def reduce (q : Fraction) : Fraction × ℕ :=
  let g := MachineNaturalGcd.gcd q.num q.den
  let a := divide q.num g.1
  let b := divide q.den g.1
  (⟨a.quotient,b.quotient,by
    rw [(divide_value q.den g.1).1,MachineNaturalGcd.gcd_value]
    exact Nat.div_gcd_pos_of_pos_right _ q.den_pos⟩,
    g.2+a.steps+b.steps+8)

theorem reduce_words (q : Fraction) : (reduce q).1 = (BinaryRationalNormalize.reduce q).1 := by
  simp only [reduce,BinaryRationalNormalize.reduce,(divide_words _ _).1,MachineNaturalGcd.gcd_words]

theorem reduce_value (q : Fraction) : decode (reduce q).1 = Code.ofNNRat (decode q).value := by
  rw [reduce_words,BinaryRationalNormalize.reduce_value]

theorem reduce_width {q : Fraction} {width : ℕ} (fits : StoredBounded q width) :
    StoredBounded (reduce q).1 width := by
  rw [reduce_words]
  exact BinaryRationalNormalize.reduce_width fits

def budget (width : ℕ) : ℕ :=
  MachineNaturalGcd.budget width+2*MachineNaturalDivision.budget (2*width)+8

theorem reduce_paid {q : Fraction} {width : ℕ} (fits : StoredBounded q width) :
    (reduce q).2 ≤ budget width := by
  let g := MachineNaturalGcd.gcd q.num q.den
  obtain ⟨gFit,gFee⟩ := MachineNaturalGcd.gcd_paid fits.1 fits.2
  change g.1.length ≤ width at gFit
  change g.2 ≤ _ at gFee
  have nFit := fits.1
  have dFit := fits.2
  have a := divide_paid q.num g.1 (by omega : q.num.length+g.1.length ≤ 2*width)
  have b := divide_paid q.den g.1 (by omega : q.den.length+g.1.length ≤ 2*width)
  change g.2+(divide q.num g.1).steps+(divide q.den g.1).steps+8 ≤ _
  unfold budget
  omega

theorem budget_polynomial (width : ℕ) : budget width ≤ 10^15*(width+1)^5 := by
  let division := MachineNaturalDivision.budget (2*width)
  let bound := 10^12*(2*width+1)^4
  have divideFee : division ≤ bound := MachineNaturalDivision.budget_polynomial (2*width)
  have gulf : (2*width+2)*division ≤ (2*width+2)*bound := Nat.mul_le_mul_left _ divideFee
  unfold budget MachineNaturalGcd.budget MachineNaturalGcd.stepBudget
  calc
    _ = width*(2*MachineNaturalCompare.wordBudget width+16)+(2*width+2)*division+9 := by
      dsimp only [division]
      ring
    _ ≤ width*(2*MachineNaturalCompare.wordBudget width+16)+(2*width+2)*bound+9 := by omega
    _ ≤ _ := by
      unfold bound MachineNaturalCompare.wordBudget MachineNaturalCompare.budget
        MachineNaturalCompare.fuel AddressedWordOutput.budget
      ring_nf
      omega

end DirectedFlowCutGap.MachineRationalNormalize
