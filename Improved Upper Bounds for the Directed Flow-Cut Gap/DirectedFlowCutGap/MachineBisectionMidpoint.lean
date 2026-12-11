import DirectedFlowCutGap.MachineBisectionStepProgram
import DirectedFlowCutGap.MachineNaturalCompare
import DirectedFlowCutGap.MachineNaturalDifference
import DirectedFlowCutGap.MachineNaturalHalf
import DirectedFlowCutGap.MachineNaturalSum
import DirectedFlowCutGap.DirectNaturalView

/-! Use addressed comparison, subtraction, shift and addition at the
reached bisection midpoint. The boundary conversions retain their
separately recorded binary implementations. -/
namespace DirectedFlowCutGap.MachineBisectionMidpoint

open BinaryArithmetic

private def sumWords (left right : Bits) : Bits × ℕ :=
  let source := MachineNaturalSum.input left right
  let observed := MachineNaturalSum.observe (source++[]) (MachineNaturalSum.fuel (left.length+right.length))
  (observed.1.elim [] Prod.fst,observed.2+8*(source.length+1))

private def sumBudget (width : ℕ) : ℕ := MachineNaturalSum.budget width+8*(2*width+3)

private theorem sumBudget_mono {small large : ℕ} (fit : small ≤ large) : sumBudget small ≤ sumBudget large := by
  unfold sumBudget MachineNaturalSum.budget MachineNaturalSum.fuel AddressedWordOutput.budget
  gcongr

private theorem sumWords_spec (left right : Bits) :
    value (sumWords left right).1 = value left+value right ∧
      (sumWords left right).1.length ≤ left.length+right.length+1 ∧
      (sumWords left right).2 ≤ sumBudget (left.length+right.length) := by
  obtain ⟨returned,paid⟩ := MachineNaturalSum.observe_spec left right []
  simp only [sumWords,returned,Option.elim_some,sumBudget]
  refine ⟨?_,MachineNaturalSum.output_length left right,Nat.add_le_add paid (Nat.mul_le_mul_left 8 ?_)⟩
  · simpa only [Bool.toNat_false,add_zero] using (add_spec false left right).1
  · simp only [MachineNaturalSum.input,List.length_append,SelfDelimitedWordProgram.encode_length]
    omega

private def halfBudget (width : ℕ) : ℕ := MachineNaturalHalf.observationBudget width+8*(2*width+2)

private theorem halfBudget_mono {small large : ℕ} (fit : small ≤ large) : halfBudget small ≤ halfBudget large := by
  unfold halfBudget MachineNaturalHalf.observationBudget MachineNaturalHalf.fuel AddressedWordOutput.budget
  gcongr

private def midpoint (lower upper : Bits) : ℕ × ℕ :=
  let difference := MachineNaturalDifference.runWords upper lower
  let half := MachineNaturalHalf.runWord difference.1
  let result := sumWords lower half.1
  let decoded := DirectNaturalView.decode result.1
  (decoded.1,difference.2+half.2+result.2+decoded.2)

private theorem midpoint_value {lower upper : Bits} (ordered : value lower ≤ value upper) :
    (midpoint lower upper).1 = value lower+(value upper-value lower)/2 := by
  let difference := (MachineNaturalDifference.runWords upper lower).1
  have subtracted : value difference = value upper-value lower := by
    rw [show difference = MachineNaturalDifference.output upper lower from (MachineNaturalDifference.runWords_spec ..).1]
    exact MachineNaturalDifference.output_value ordered
  have halved : value (MachineNaturalHalf.runWord difference).1 = (value upper-value lower)/2 := by
    rw [(MachineNaturalHalf.runWord_spec difference).1,MachineNaturalHalf.output_value,subtracted]
  change (DirectNaturalView.decode (sumWords lower (MachineNaturalHalf.runWord difference).1).1).1 = _
  rw [DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,(sumWords_spec _ _).1]
  exact congrArg (fun x => value lower+x) halved

def step (lo hi : ℕ) : Option ℕ × ℕ :=
  let lower := DirectNaturalView.encode lo
  let upper := DirectNaturalView.encode hi
  let compared := MachineNaturalCompare.runWords upper.1 lower.1
  let opening := lower.2+upper.2+compared.2+4
  if compared.1 then (none,opening)
  else
    let middle := midpoint lower.1 upper.1
    (some middle.1,opening+middle.2+4)

theorem step_value (lo hi : ℕ) : (step lo hi).1 = if lo<hi then some (lo+(hi-lo)/2) else none := by
  let lower := (DirectNaturalView.encode lo).1
  let upper := (DirectNaturalView.encode hi).1
  have low : value lower = lo := by simp only [lower,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have high : value upper = hi := by simp only [upper,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have test : (MachineNaturalCompare.runWords upper lower).1 = true ↔ hi≤lo := by
    rw [(MachineNaturalCompare.runWords_spec ..).1,(lessEqual_spec ..).1,low,high]
  by_cases interval : lo<hi
  · have compared : (MachineNaturalCompare.runWords upper lower).1 ≠ true := fun found => (Nat.not_le_of_lt interval) (test.mp found)
    have ordered : value lower ≤ value upper := by rw [low,high]; exact interval.le
    have successful : (midpoint lower upper).1 = lo+(hi-lo)/2 := by
      rw [midpoint_value ordered,low,high]
    dsimp only [lower,upper] at compared successful
    simp only [step,compared,Bool.false_eq_true,interval,ite_true,ite_false,successful]
  · have compared : (MachineNaturalCompare.runWords upper lower).1 = true := test.mpr (Nat.le_of_not_gt interval)
    dsimp only [lower,upper] at compared
    simp only [step,compared,interval,ite_true,ite_false]

private def decodeBudget (width : ℕ) : ℕ := 16*(width+1)^2

private theorem decode_paid {word : Bits} {width : ℕ} (fit : word.length ≤ width) :
    (DirectNaturalView.decode word).2 ≤ decodeBudget width := by
  rw [DirectNaturalView.decode_eq]
  exact (BinaryNaturalView.decode_paid word).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right fit 1) 2))

private def arithmeticBudget (width : ℕ) : ℕ :=
  MachineNaturalDifference.wordBudget (2*width)+halfBudget width+sumBudget (2*width)+decodeBudget (2*width+1)

private theorem midpoint_paid {lower upper : Bits} {width : ℕ} (low : lower.length ≤ width)
    (high : upper.length ≤ width) : (midpoint lower upper).2 ≤ arithmeticBudget width := by
  let difference := MachineNaturalDifference.runWords upper lower
  let half := MachineNaturalHalf.runWord difference.1
  let result := sumWords lower half.1
  have differenceFit : difference.1.length ≤ width := by
    dsimp only [difference]
    rw [(MachineNaturalDifference.runWords_spec ..).1,(BinaryDivision.subtractCore_bounds false upper lower).1]
    exact high
  have halfFit : half.1.length ≤ width := by
    dsimp only [half]
    rw [(MachineNaturalHalf.runWord_spec _).1,List.length_tail]
    exact (Nat.sub_le _ _).trans differenceFit
  have resultFit : result.1.length ≤ 2*width+1 :=
    (sumWords_spec lower half.1).2.1.trans (by omega)
  have differencePaid : difference.2 ≤ MachineNaturalDifference.wordBudget (2*width) :=
    (MachineNaturalDifference.runWords_spec upper lower).2.trans (MachineNaturalDifference.wordBudget_mono (by omega))
  have halfPaid : half.2 ≤ halfBudget width :=
    (MachineNaturalHalf.runWord_spec difference.1).2.trans (halfBudget_mono differenceFit)
  have sumPaid : result.2 ≤ sumBudget (2*width) :=
    (sumWords_spec lower half.1).2.2.trans (sumBudget_mono (by omega))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add differencePaid halfPaid) sumPaid) (decode_paid resultFit)

def budget (width : ℕ) : ℕ := 2*decodeBudget width+MachineNaturalCompare.wordBudget (2*width)+arithmeticBudget width+8

theorem step_paid {lo hi width : ℕ} (low : lo.size ≤ width) (high : hi.size ≤ width) :
    (step lo hi).2 ≤ budget width := by
  let lower := DirectNaturalView.encode lo
  let upper := DirectNaturalView.encode hi
  have lowFit : lower.1.length ≤ width := by
    simpa only [lower,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using low
  have highFit : upper.1.length ≤ width := by
    simpa only [upper,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using high
  have encode (x : ℕ) (fit : x.size ≤ width) : (DirectNaturalView.encode x).2 ≤ decodeBudget width := by
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid x).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right fit 1) 2))
  have lowerPaid : lower.2 ≤ decodeBudget width := encode lo low
  have upperPaid : upper.2 ≤ decodeBudget width := encode hi high
  have comparePaid : (MachineNaturalCompare.runWords upper.1 lower.1).2 ≤ MachineNaturalCompare.wordBudget (2*width) :=
    (MachineNaturalCompare.runWords_spec upper.1 lower.1).2.trans
      (MachineNaturalCompare.wordBudget_mono (by omega))
  have arithmetic := midpoint_paid lowFit highFit
  unfold budget
  change (if (MachineNaturalCompare.runWords upper.1 lower.1).1 then (none,lower.2+upper.2+(MachineNaturalCompare.runWords upper.1 lower.1).2+4)
    else (some (midpoint lower.1 upper.1).1,
      lower.2+upper.2+(MachineNaturalCompare.runWords upper.1 lower.1).2+4+(midpoint lower.1 upper.1).2+4)).2 ≤ _
  split <;> simp only <;> omega

theorem budget_mono {small large : ℕ} (fit : small ≤ large) : budget small ≤ budget large := by
  unfold budget arithmeticBudget decodeBudget
  have twice : 2*small ≤ 2*large := Nat.mul_le_mul_left 2 fit
  have comparison := MachineNaturalCompare.wordBudget_mono twice
  have subtraction := MachineNaturalDifference.wordBudget_mono twice
  have shift := halfBudget_mono fit
  have sum := sumBudget_mono twice
  gcongr

/-- For positive endpoint widths, one framed run has a smaller width-based
allowance than the separately framed comparison and arithmetic calls. -/
theorem fused_budget_le (width : ℕ) :
    MachineBisectionStepProgram.budget (width+1) ≤ budget (width+1) := by
  unfold MachineBisectionStepProgram.budget MachineBisectionStepProgram.observationBudget
    MachineBisectionStepProgram.fuel budget arithmeticBudget decodeBudget halfBudget sumBudget
    MachineNaturalCompare.wordBudget MachineNaturalCompare.budget MachineNaturalCompare.fuel
    MachineNaturalDifference.wordBudget MachineNaturalDifference.budget MachineNaturalDifference.fuel
    MachineNaturalHalf.observationBudget MachineNaturalHalf.fuel MachineNaturalSum.budget MachineNaturalSum.fuel
    AddressedWordOutput.budget
  ring_nf
  gcongr <;> omega

end DirectedFlowCutGap.MachineBisectionMidpoint
