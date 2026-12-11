import DirectedFlowCutGap.MeasuredFactorBisectionControl

/-! Retain the endpoint words between reached exact bisection trials.
Decode a midpoint when presenting the numeric oracle argument, and
decode the final endpoint at return. -/
namespace DirectedFlowCutGap.RetainedBisectionWords

open BinaryArithmetic
open MeasuredFactorBisectionControl (Run)
open RationalInstanceEdgeFactor (bisectCounted)

private def readStep (seen : PhysicalCoverAccess.Read (Bits × Bits)) : Option Bits × ℕ :=
  let word := match seen.1 with
    | some (false :: middle,_) => some middle
    | _ => none
  (word,seen.2+4)

def step (lower upper : Bits) : Option Bits × ℕ :=
  let source := FramedBinaryOperands.input upper lower
  let result := readStep (MachineBisectionStepProgram.observe (source++[])
    (MachineBisectionStepProgram.fuel (upper.length+lower.length)))
  (result.1,8*(source.length+1)+result.2)

def stepBudget (width : ℕ) : ℕ :=
  8*(4*width+3)+(MachineBisectionStepProgram.observationBudget (2*width)+4)

private theorem observe_mono {small large : ℕ} (fit : small ≤ large) :
    MachineBisectionStepProgram.observationBudget small ≤ MachineBisectionStepProgram.observationBudget large := by
  unfold MachineBisectionStepProgram.observationBudget MachineBisectionStepProgram.fuel AddressedWordOutput.budget
  gcongr

private theorem step_payload (lower upper : Bits) :
    (step lower upper).1 =
      if (lessEqual upper lower).1 then none else some (MachineBisectionStepProgram.payload upper lower) := by
  obtain ⟨found,_⟩ := MachineBisectionStepProgram.observe_spec upper lower []
  simp only [step,readStep,found,MachineBisectionStepProgram.output]
  cases (lessEqual upper lower).1 <;> rfl

theorem step_value (lower upper : Bits) :
    (step lower upper).1.map value =
      if value lower < value upper then some (value lower+(value upper-value lower)/2) else none := by
  have cmp := (lessEqual_spec upper lower).1
  rw [step_payload]
  by_cases openInterval : value lower < value upper
  · have flag : (lessEqual upper lower).1 ≠ true := fun h => openInterval.not_ge (cmp.mp h)
    have middle : value (MachineBisectionStepProgram.payload upper lower) = (value upper+value lower)/2 := by
      have sum := (add_spec false upper lower).1
      rw [MachineBisectionStepProgram.payload,MachineNaturalHalf.output_value,sum,Bool.toNat_false,add_zero]
    simp only [openInterval,flag,Bool.false_eq_true,ite_false,ite_true,Option.map_some,Option.some.injEq,middle]
    omega
  · have flag := cmp.mpr (Nat.le_of_not_gt openInterval)
    simp only [openInterval,flag,ite_false,ite_true,Option.map_none]

private theorem step_length {lo hi word : Bits} (found : (step lo hi).1 = some word) :
    word.length ≤ max lo.length hi.length := by
  rw [step_payload] at found
  split at found
  · contradiction
  · cases found
    have fit := (add_spec false hi lo).2.1
    unfold MachineBisectionStepProgram.payload
    rw [List.length_tail,max_comm]
    omega

private theorem step_paid {lo hi : Bits} {width : ℕ} (low : lo.length ≤ width) (high : hi.length ≤ width) :
    (step lo hi).2 ≤ stepBudget width := by
  have limit : hi.length+lo.length ≤ 2*width := by omega
  have fee := (MachineBisectionStepProgram.observe_spec hi lo []).2.trans (observe_mono limit)
  have framed : (FramedBinaryOperands.input hi lo).length+1 ≤ 4*width+3 := by
    simp only [FramedBinaryOperands.input,List.length_append,SelfDelimitedWordProgram.encode_length]
    omega
  change 8*((FramedBinaryOperands.input hi lo).length+1)+
    ((MachineBisectionStepProgram.observe (FramedBinaryOperands.input hi lo++[])
      (MachineBisectionStepProgram.fuel (hi.length+lo.length))).2+4) ≤ _
  exact Nat.add_le_add (Nat.mul_le_mul_left 8 framed) (Nat.add_le_add_right fee 4)

private def successor (word : Bits) : Bits × ℕ :=
  let source := MachineNaturalSum.input word [true]
  let read := MachineNaturalSum.observe (source++[]) (MachineNaturalSum.fuel (word.length+1))
  (read.1.elim [] Prod.fst,read.2+8*(source.length+1))

private def successorBudget (width : ℕ) : ℕ :=
  MachineNaturalSum.budget (width+1)+8*(2*(width+1)+3)

private theorem successor_spec (word : Bits) :
    value (successor word).1 = (value word).succ ∧ (successor word).1.length ≤ word.length+1 ∧
      (successor word).2 ≤ successorBudget word.length := by
  obtain ⟨found,paid⟩ := MachineNaturalSum.observe_spec word [true] []
  have first : (successor word).1 = (add false word [true]).1 := by
    simp only [successor,List.length_cons,List.length_nil,zero_add] at found ⊢
    rw [found]
    rfl
  have plus := (add_spec false word [true]).1
  simp only [value,Bool.toNat_true,Bool.toNat_false,mul_zero,add_zero] at plus
  have fit : (add false word [true]).1.length ≤ word.length+1 := by
    cases word with
    | nil => rfl
    | cons bit more =>
      have bound := (add_spec false (bit :: more) [true]).2.1
      simpa [Nat.add_comm,le_max_iff,show (1 : ℕ) ≤ more.length+1 from Nat.le_add_left ..,
        max_eq_left (show (1 : ℕ) ≤ more.length+1 from Nat.le_add_left ..)] using bound
  refine ⟨by simpa only [first,Nat.succ_eq_add_one] using plus,first ▸ fit,?_⟩
  have framed : (MachineNaturalSum.input word [true]).length+1 = 2*(word.length+1)+3 := by
    simp only [MachineNaturalSum.input,List.length_append,SelfDelimitedWordProgram.encode_length,List.length_cons,List.length_nil]
    omega
  simp only [successor,successorBudget,framed]
  exact Nat.add_le_add_right paid _

private theorem successorBudget_mono {small large : ℕ} (fit : small ≤ large) :
    successorBudget small ≤ successorBudget large := by
  unfold successorBudget MachineNaturalSum.budget MachineNaturalSum.fuel AddressedWordOutput.budget
  gcongr

private theorem add_one_raw (word : Bits) : (add false word [true]).1 = (increment true word).1 := by
  cases word with
  | nil => rfl
  | cons bit more => cases bit <;> cases more <;> rfl

private theorem increment_width {word : Bits} {width : ℕ} (fit : word.length ≤ width)
    (below : value word+1 < 2^width) : (increment true word).1.length ≤ width := by
  induction word generalizing width with
  | nil =>
    cases width with
    | zero => simp [value] at below
    | succ width => simp [increment]
  | cons bit more ih =>
    cases width with
    | zero => simp at fit
    | succ width =>
      cases bit with
      | false => simpa only [increment,List.length_cons] using fit
      | true =>
        have lower : value more+1 < 2^width := by
          simp only [value,Bool.toNat_true,pow_succ] at below
          omega
        have short : more.length ≤ width := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using fit
        simpa only [increment,List.length_cons] using Nat.succ_le_succ (ih short lower)

private theorem successor_width {word : Bits} {width : ℕ} (fit : word.length ≤ width)
    (below : value word+1 < 2^width) : (successor word).1.length ≤ width := by
  obtain ⟨found,_⟩ := MachineNaturalSum.observe_spec word [true] []
  have raw : (successor word).1 = (add false word [true]).1 := by
    simp only [successor,List.length_cons,List.length_nil,zero_add] at found ⊢
    rw [found]
    rfl
  rw [raw,add_one_raw]
  exact increment_width fit below

private def finish (lower : Bits) (fee : ℕ) : Run :=
  let decoded := BinaryNaturalView.decode lower
  ⟨decoded.1,0,0,fee+decoded.2⟩

private def runUsing (step : Bits → Bits → Option Bits × ℕ) (successor : Bits → Bits × ℕ)
    (accept : ℕ → Bool × ℕ) : ℕ → Bits → Bits → Run
  | 0,lower,_ => finish lower 0
  | fuel+1,lower,upper =>
    let tested := step lower upper
    match tested.1 with
    | none => finish lower tested.2
    | some word =>
      let middle := BinaryNaturalView.decode word
      let checked := accept middle.1
      let next := if checked.1 then (runUsing step successor accept fuel lower word,0)
        else
          let advanced := successor word
          (runUsing step successor accept fuel advanced.1 upper,advanced.2)
      ⟨next.1.factor,next.1.trials+1,checked.2+next.1.trialWork,
        tested.2+middle.2+next.1.controlWork+next.2+4⟩

private theorem runUsing_value (step : Bits → Bits → Option Bits × ℕ)
    (exactStep : ∀ lo hi, (step lo hi).1.map value =
      if value lo < value hi then some (value lo+(value hi-value lo)/2) else none)
    (successor : Bits → Bits × ℕ) (advance : ∀ word, value (successor word).1 = (value word).succ)
    (accept : ℕ → Bool × ℕ) (fuel : ℕ) (lo hi : Bits) :
    let result := runUsing step successor accept fuel lo hi
    (result.factor,result.trials,result.trialWork) = bisectCounted accept fuel (value lo) (value hi) := by
  induction fuel generalizing lo hi with
  | zero => simp only [runUsing,finish,BinaryNaturalView.decode_value,bisectCounted]
  | succ fuel ih =>
    have spec := exactStep lo hi
    cases found : (step lo hi).1 with
    | none =>
      have closed : ¬ value lo < value hi := by
        intro openInterval
        simp only [found,Option.map_none,openInterval,ite_true] at spec
        contradiction
      simp only [runUsing,found,finish,BinaryNaturalView.decode_value,bisectCounted,closed,ite_false]
    | some word =>
      have openInterval : value lo < value hi := by
        by_contra closed
        simp only [found,Option.map_some,closed,ite_false] at spec
        contradiction
      have middle : value word = value lo+(value hi-value lo)/2 := by
        simpa only [found,openInterval,ite_true,Option.map_some,Option.some.injEq] using spec
      simp only [runUsing,found,BinaryNaturalView.decode_value,bisectCounted,openInterval,ite_true,← middle]
      have accepted := ih lo word
      have rejected := ih (successor word).1 hi
      rw [advance] at rejected
      cases (accept (value word)).1 <;>
        simp only [ite_true,ite_false,Bool.false_eq_true] <;>
        first | rw [← accepted] | rw [← rejected]

def run := runUsing step successor

theorem run_value (accept : ℕ → Bool × ℕ) (fuel : ℕ) (lo hi : Bits) :
    let result := run accept fuel lo hi
    (result.factor,result.trials,result.trialWork) = bisectCounted accept fuel (value lo) (value hi) :=
  runUsing_value step step_value successor (fun word => (successor_spec word).1) accept fuel lo hi

private def decodeBudget (width : ℕ) : ℕ := 16*(width+1)^2

private theorem decode_paid {word : Bits} {width : ℕ} (fit : word.length ≤ width) :
    (BinaryNaturalView.decode word).2 ≤ decodeBudget width :=
  (BinaryNaturalView.decode_paid word).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right fit 1) 2))

def runBudget (fuel width : ℕ) : ℕ :=
  decodeBudget width+fuel*(stepBudget width+decodeBudget width+successorBudget width+4)


private theorem runUsing_paid (step : Bits → Bits → Option Bits × ℕ)
    (exactStep : ∀ lo hi, (step lo hi).1.map value =
      if value lo < value hi then some (value lo+(value hi-value lo)/2) else none)
    (stepLength : ∀ {lo hi word}, (step lo hi).1 = some word → word.length ≤ max lo.length hi.length)
    (stepFee : ∀ {lo hi width}, lo.length ≤ width → hi.length ≤ width → (step lo hi).2 ≤ stepBudget width)
    (successor : Bits → Bits × ℕ)
    (nextWidth : ∀ {word width}, word.length ≤ width → value word+1 < 2^width → (successor word).1.length ≤ width)
    (nextFee : ∀ word, (successor word).2 ≤ successorBudget word.length)
    (accept : ℕ → Bool × ℕ) {fuel width : ℕ} {lo hi : Bits}
    (low : lo.length ≤ width) (high : hi.length ≤ width) :
    (runUsing step successor accept fuel lo hi).controlWork ≤ runBudget fuel width := by
  induction fuel generalizing lo hi with
  | zero => simpa only [runUsing,finish,runBudget,Nat.zero_add,Nat.zero_mul,Nat.add_zero] using decode_paid low
  | succ fuel ih =>
    have fee := stepFee low high
    cases found : (step lo hi).1 with
    | none =>
      have endPaid := decode_paid low
      simp only [runUsing,found,finish,runBudget,Nat.succ_mul]
      omega
    | some word =>
      have midWidth := (stepLength found).trans (max_le low high)
      have exact := exactStep lo hi
      have openInterval : value lo < value hi := by
        by_contra closed
        simp only [found,Option.map_some,closed,ite_false] at exact
        contradiction
      have middle : value word = value lo+(value hi-value lo)/2 := by
        simpa only [found,openInterval,ite_true,Option.map_some,Option.some.injEq] using exact
      have beforeHigh : value word+1 ≤ value hi := by omega
      have highWord : value hi < 2^width :=
        (value_lt hi).trans_le (Nat.pow_le_pow_right (by decide) high)
      have advancedWidth := nextWidth midWidth (beforeHigh.trans_lt highWord)
      have a := ih low midWidth
      have b := ih advancedWidth high
      have advancedFee := (nextFee word).trans (successorBudget_mono midWidth)
      have decoded := decode_paid midWidth
      by_cases picked : (accept (BinaryNaturalView.decode word).1).1 = true
      · simp only [runUsing,found,picked,ite_true,runBudget,Nat.succ_mul]
        unfold runBudget at a
        omega
      · simp only [runUsing,found,picked,Bool.false_eq_true,ite_false,runBudget,Nat.succ_mul]
        unfold runBudget at b
        omega

theorem run_paid (accept : ℕ → Bool × ℕ) {fuel width : ℕ} {lo hi : Bits}
    (low : lo.length ≤ width) (high : hi.length ≤ width) :
    (run accept fuel lo hi).controlWork ≤ runBudget fuel width :=
  runUsing_paid step step_value step_length step_paid successor successor_width
    (fun word => (successor_spec word).2.2) accept low high

private def sizeWords (word : Bits) : ℕ × ℕ :=
  let source := SelfDelimitedWordProgram.encode word
  let read := MachineNaturalSize.observe (source++[]) (MachineNaturalSize.fuel word.length)
  let framed := 8*(source.length+1)
  match read.1 with
  | none => (0,framed+read.2+8)
  | some (answer,_) =>
    let decoded := BinaryNaturalView.decode answer
    (decoded.1,framed+read.2+decoded.2+8)

private def sizeWordsBudget (width : ℕ) : ℕ :=
  8*(2*width+2)+MachineNaturalSize.observationBudget width+16*(width+2)^2+8

private theorem sizeWords_spec (word : Bits) :
    (sizeWords word).1 = (value word).size ∧ (sizeWords word).2 ≤ sizeWordsBudget word.length := by
  obtain ⟨found,paid⟩ := MachineNaturalSize.observe_spec word []
  have frame : (SelfDelimitedWordProgram.encode word).length+1 = 2*word.length+2 := by
    rw [SelfDelimitedWordProgram.encode_length]
  have decode := decode_paid (word := MachineNaturalSize.output word) (MachineNaturalSize.output_length word)
  simp only [sizeWords,found,frame,BinaryNaturalView.decode_value,MachineNaturalSize.output_value,true_and]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left paid _) decode) 8

private theorem sizeWordsBudget_mono {small large : ℕ} (fit : small ≤ large) :
    sizeWordsBudget small ≤ sizeWordsBudget large := by
  unfold sizeWordsBudget MachineNaturalSize.observationBudget MachineNaturalSize.fuel
  dsimp only
  gcongr

def search (accept : ℕ → Bool × ℕ) (hi : ℕ) : Run :=
  let upper := BinaryNaturalView.encode hi
  let gas := sizeWords upper.1
  let result := run accept gas.1 [true] upper.1
  {result with controlWork := upper.2+gas.2+result.controlWork+4}

theorem search_value (accept : ℕ → Bool × ℕ) {hi : ℕ} (positive : 0 < hi) :
    let result := search accept hi
    (result.factor,result.trials,result.trialWork) = bisectCounted accept (hi.log2+1) 1 hi := by
  dsimp only [search]
  rw [run_value,(sizeWords_spec _).1,BinaryNaturalView.encode_value,BinaryBoundedSampler.size_eq_width positive]
  rfl

def searchBudget (width : ℕ) : ℕ :=
  16*(width+1)^2+sizeWordsBudget width+runBudget width width+4

theorem search_paid (accept : ℕ → Bool × ℕ) {hi width : ℕ}
    (positive : 0 < hi) (fit : hi.size ≤ width) :
    (search accept hi).controlWork ≤ searchBudget width := by
  let upper := BinaryNaturalView.encode hi
  let gas := sizeWords upper.1
  have encoded : upper.1.length = hi.size := by
    simp only [upper,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
  have positiveWidth : 1 ≤ width :=
    (by rw [BinaryBoundedSampler.size_eq_width positive]; exact Nat.succ_pos _ : 1 ≤ hi.size).trans fit
  have numeric : value upper.1 = hi := BinaryNaturalView.encode_value hi
  obtain ⟨size,paid⟩ := sizeWords_spec upper.1
  have gasFit : gas.1 ≤ width := size.trans_le (by rw [numeric]; exact fit)
  have actual := run_paid accept (fuel := gas.1) (width := width)
    (lo := [true]) (hi := upper.1) (by simpa only [List.length_cons,List.length_nil] using positiveWidth)
    (encoded.trans_le fit)
  have searched : (run accept gas.1 [true] upper.1).controlWork ≤ runBudget width width :=
    actual.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ gasFit) _)
  have preparation := (BinaryNaturalView.encode_paid hi).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right fit 1) 2))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add preparation
    (paid.trans (sizeWordsBudget_mono (encoded.trans_le fit)))) searched) 4

theorem searchBudget_mono {small large : ℕ} (fit : small ≤ large) : searchBudget small ≤ searchBudget large := by
  have size := sizeWordsBudget_mono fit
  have observed := observe_mono (Nat.mul_le_mul_left 2 fit)
  have advanced := successorBudget_mono fit
  unfold searchBudget runBudget stepBudget decodeBudget
  gcongr


/-- Keeping endpoint words makes the width allowance no larger than
the separately typed single-frame search at a positive width. -/
theorem searchBudget_le_singleFrame (width : ℕ) :
    searchBudget (width+1) ≤ MeasuredFactorBisectionControl.addressedStepBudget (width+1) := by
  let positiveWidth := width+1
  change searchBudget positiveWidth ≤ MachineNaturalSize.naturalBudget positiveWidth+
    positiveWidth*(MachineBisectionStepProgram.budget positiveWidth+MachineNaturalSum.naturalBudget (positiveWidth+1)+4)
  unfold searchBudget sizeWordsBudget MachineNaturalSize.naturalBudget runBudget stepBudget decodeBudget
    successorBudget MachineBisectionStepProgram.budget MachineNaturalSum.naturalBudget
  dsimp only [positiveWidth]
  ring_nf
  gcongr <;> omega

end DirectedFlowCutGap.RetainedBisectionWords
