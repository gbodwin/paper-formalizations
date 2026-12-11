import DirectedFlowCutGap.MachineNaturalDivision
import DirectedFlowCutGap.BinaryEuclidean

/-! Euclid on padded words with addressed comparison and division. Each
host iteration schedules the same two divisions as the reference loop. -/
namespace DirectedFlowCutGap.MachineNaturalGcd

open BinaryArithmetic (Bits value)
open MachineNaturalDivision (divide divide_words divide_paid)

private def zero (word : Bits) : Bool × ℕ := MachineNaturalCompare.runWords word []

private theorem zero_flag (word : Bits) : (zero word).1 = (BinaryArithmetic.isZero word).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [zero,(MachineNaturalCompare.runWords_spec _ _).1,(BinaryArithmetic.lessEqual_spec _ _).1,
    (BinaryArithmetic.isZero_spec _).1]
  change value word ≤ 0 ↔ value word = 0
  omega

def loop : ℕ → Bits → Bits → Bits × ℕ
  | 0,a,_ => (a,1)
  | fuel+1,a,b =>
    let bZero := zero b
    if bZero.1 then (a,bZero.2+4) else
      let r := divide a b
      let rZero := zero r.remainder
      if rZero.1 then (b,bZero.2+r.steps+rZero.2+8) else
        let s := divide b r.remainder
        let tail := loop fuel r.remainder s.remainder
        (tail.1,bZero.2+r.steps+rZero.2+s.steps+tail.2+16)

theorem loop_words (fuel : ℕ) (a b : Bits) : (loop fuel a b).1 = (BinaryEuclidean.loop fuel a b).1 := by
  induction fuel generalizing a b with
  | zero => rfl
  | succ fuel same =>
    simp only [loop,BinaryEuclidean.loop,zero_flag,(divide_words a b).2,(divide_words b _).2]
    split
    · rfl
    · split
      · rfl
      · exact same _ _

private theorem remainder_length (a b : Bits) : (divide a b).remainder.length ≤ a.length := by
  rw [(divide_words a b).2,(BinaryDivision.divide_spec a b).2.2.2]
  exact (Nat.size_le_size (Nat.mod_le _ _)).trans (Nat.size_le.mpr (BinaryArithmetic.value_lt a))

private theorem zero_paid {word : Bits} {width : ℕ} (fits : word.length ≤ width) :
    (zero word).2 ≤ MachineNaturalCompare.wordBudget width :=
  (MachineNaturalCompare.runWords_spec word []).2.trans
    (MachineNaturalCompare.wordBudget_mono (by simpa only [List.length_nil,add_zero] using fits))

def stepBudget (width : ℕ) : ℕ :=
  2*MachineNaturalCompare.wordBudget width+2*MachineNaturalDivision.budget (2*width)+16

theorem loop_paid {width : ℕ} (fuel : ℕ) (a b : Bits) (aFit : a.length ≤ width) (bFit : b.length ≤ width) :
    (loop fuel a b).1.length ≤ width ∧ (loop fuel a b).2 ≤ fuel*stepBudget width+1 := by
  induction fuel generalizing a b with
  | zero => exact ⟨aFit,by simp [loop]⟩
  | succ fuel prior =>
    let r := divide a b
    let s := divide b r.remainder
    have bFee := zero_paid bFit
    have rFit : r.remainder.length ≤ width := (remainder_length a b).trans aFit
    have sFit : s.remainder.length ≤ width := (remainder_length b r.remainder).trans bFit
    have rFee : r.steps ≤ MachineNaturalDivision.budget (2*width) := divide_paid a b (by omega)
    have sFee : s.steps ≤ MachineNaturalDivision.budget (2*width) := divide_paid b r.remainder (by omega)
    have remFee := zero_paid rFit
    obtain ⟨outFit,tailFee⟩ := prior r.remainder s.remainder rFit sFit
    rw [loop]
    dsimp only
    split
    · exact ⟨aFit,by rw [Nat.add_mul,Nat.one_mul]; unfold stepBudget; omega⟩
    · change (let out := if (zero r.remainder).1 then (b,(zero b).2+r.steps+(zero r.remainder).2+8)
          else ((loop fuel r.remainder s.remainder).1,
            (zero b).2+r.steps+(zero r.remainder).2+s.steps+(loop fuel r.remainder s.remainder).2+16);
        out.1.length ≤ width ∧ out.2 ≤ (fuel+1)*stepBudget width+1)
      split
      · exact ⟨bFit,by rw [Nat.add_mul,Nat.one_mul]; unfold stepBudget; omega⟩
      · exact ⟨outFit,by rw [Nat.add_mul,Nat.one_mul]; unfold stepBudget at tailFee ⊢; omega⟩

def gcd (a b : Bits) : Bits × ℕ := loop b.length a b

theorem gcd_words (a b : Bits) : (gcd a b).1 = (BinaryEuclidean.gcd a b).1 := loop_words b.length a b

theorem gcd_value (a b : Bits) : value (gcd a b).1 = (value a).gcd (value b) :=
  (congrArg value (gcd_words a b)).trans (BinaryEuclidean.gcd_value a b)

def budget (width : ℕ) : ℕ := width*stepBudget width+1

theorem gcd_paid {a b : Bits} {width : ℕ} (aFit : a.length ≤ width) (bFit : b.length ≤ width) :
    (gcd a b).1.length ≤ width ∧ (gcd a b).2 ≤ budget width := by
  obtain ⟨length,fee⟩ := loop_paid b.length a b aFit bFit
  exact ⟨length,fee.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (stepBudget width) bFit) 1)⟩

end DirectedFlowCutGap.MachineNaturalGcd
