import DirectedFlowCutGap.MachineBisectionMidpoint
import DirectedFlowCutGap.MachineBisectionStepProgram
import DirectedFlowCutGap.MachineNaturalHalf
import DirectedFlowCutGap.MachineNaturalSize
import DirectedFlowCutGap.RationalInstanceEdgeFactor
import DirectedFlowCutGap.DirectNaturalView
import DirectedFlowCutGap.BinaryBoundedSampler

/-! Binary comparisons and midpoint arithmetic for the exact factor
search. The control and oracle ledgers are separate. -/
namespace DirectedFlowCutGap.MeasuredFactorBisectionControl

open BinaryArithmetic (Bits value lessEqual addCanonical)
open RationalInstanceEdgeFactor (bisectCounted)

private theorem encode_length (x : Nat) : (DirectNaturalView.encode x).1.length = x.size := by
  simp only [DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]

private theorem encode_paid {x width : Nat} (fit : x.size ≤ width) :
    (DirectNaturalView.encode x).2 ≤ 16*(width+1)^2 := by
  rw [DirectNaturalView.encode_eq]
  exact (BinaryNaturalView.encode_paid x).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right fit 1) 2))

private theorem decode_paid {word : Bits} {width : Nat} (fit : word.length ≤ width) :
    (DirectNaturalView.decode word).2 ≤ 16*(width+1)^2 := by
  rw [DirectNaturalView.decode_eq]
  exact (BinaryNaturalView.decode_paid word).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right fit 1) 2))

private theorem half_value (bits : Bits) : value bits.tail = value bits/2 := by
  cases bits with
  | nil => rfl
  | cons bit rest =>
    simp only [List.tail_cons,value]
    have h : bit.toNat ≤ 1 := by cases bit <;> decide
    omega

private def stepUsing (halve : Bits → Bits × ℕ) (lo hi : Nat) : Option Nat × Nat :=
  let lower := DirectNaturalView.encode lo
  let upper := DirectNaturalView.encode hi
  let compared := lessEqual upper.1 lower.1
  let initial := lower.2+upper.2+compared.2+4
  if compared.1 then (none,initial)
  else
    let diff := BinaryDivision.sub upper.1 lower.1
    let quotient := halve diff.1
    let combined := addCanonical lower.1 quotient.1
    let mid := DirectNaturalView.decode combined.1
    (some mid.1,initial+diff.2+quotient.2+combined.2+mid.2+4)

private def step (lo hi : Nat) : Option Nat × Nat := stepUsing (fun word => (word.tail,0)) lo hi

private theorem stepUsing_value (halve : Bits → Bits × ℕ)
    (valueCorrect : ∀ word, (halve word).1 = word.tail) (lo hi : Nat) :
    (stepUsing halve lo hi).1 = if lo < hi then some (lo+(hi-lo)/2) else none := by
  let lower := (DirectNaturalView.encode lo).1
  let upper := (DirectNaturalView.encode hi).1
  have low : value lower = lo := by simp only [lower,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have high : value upper = hi := by simp only [upper,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have test : (lessEqual upper lower).1=true ↔ hi≤lo := by
    rw [(BinaryArithmetic.lessEqual_spec ..).1,low,high]
  have diff : value (BinaryDivision.sub upper lower).1 = hi-lo := by
    rw [(BinaryDivision.sub_spec ..).1,low,high]
  have mid : (DirectNaturalView.decode (addCanonical lower (BinaryDivision.sub upper lower).1.tail).1).1 =
      lo+(hi-lo)/2 := by
    rw [DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,(BinaryArithmetic.canonical_values ..).1,
      low,half_value,diff]
  simp only [stepUsing,valueCorrect,test,mid,lower,upper]
  split <;> simp_all

private theorem step_value (lo hi : Nat) :
    (step lo hi).1 = if lo < hi then some (lo+(hi-lo)/2) else none :=
  stepUsing_value _ (fun _ => rfl) lo hi

def stepBudget (width : Nat) : Nat :=
  2*(16*(width+1)^2)+17*(width+1)+64*(2*width+1)+32*(width+2)+16*(width+1)^2+8

private theorem step_paid {lo hi width : Nat} (loWidth : lo.size ≤ width) (hiWidth : hi.size ≤ width) :
    (step lo hi).2 ≤ stepBudget width := by
  let lower := DirectNaturalView.encode lo
  let upper := DirectNaturalView.encode hi
  have lw : lower.1.length ≤ width := (encode_length lo).trans_le loWidth
  have uw : upper.1.length ≤ width := (encode_length hi).trans_le hiWidth
  have low : value lower.1 = lo := by simp only [lower,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have high : value upper.1 = hi := by simp only [upper,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have cmp := (BinaryArithmetic.lessEqual_spec upper.1 lower.1).2.trans
    (Nat.mul_le_mul_left 17 (Nat.add_le_add_right (max_le uw lw) 1))
  have lowFee : lower.2 ≤ 16*(width+1)^2 := encode_paid loWidth
  have highFee : upper.2 ≤ 16*(width+1)^2 := encode_paid hiWidth
  let diff := BinaryDivision.sub upper.1 lower.1
  let combined := addCanonical lower.1 diff.1.tail
  obtain ⟨subtract,initialWidth,subFee⟩ := BinaryDivision.sub_spec upper.1 lower.1
  have tailWidth : diff.1.tail.length ≤ width := by
    have base : diff.1.length ≤ width := by
      rw [show diff.1.length = Nat.size (hi-lo) by simpa only [diff,high,low] using initialWidth]
      exact (Nat.size_le_size (Nat.sub_le hi lo)).trans hiWidth
    rw [List.length_tail]
    omega
  have more : diff.2 ≤ 64*(2*width+1) := subFee.trans
    (Nat.mul_le_mul_left 64 (by omega))
  have summed := (BinaryArithmetic.canonical_charges lw tailWidth).1
  have midWidth : combined.1.length ≤ width := by
    have length := (BinaryArithmetic.canonical_values lower.1 diff.1.tail).2.2.1
    have splitValue : value diff.1 = hi-lo := by simpa only [diff,high,low] using subtract
    have bound : lo+(hi-lo)/2 ≤ max lo hi := by omega
    rw [show combined.1.length=Nat.size (lo+(hi-lo)/2) by
      simpa only [combined,low,half_value,splitValue] using length]
    refine (Nat.size_le_size bound).trans ?_
    rcases le_total lo hi with order | order
    · simpa only [max_eq_right order] using hiWidth
    · simpa only [max_eq_left order] using loWidth
  have decoded : (DirectNaturalView.decode combined.1).2 ≤ 16*(width+1)^2 := decode_paid midWidth
  change (if (lessEqual upper.1 lower.1).1 then (none,lower.2+upper.2+(lessEqual upper.1 lower.1).2+4)
    else (some (DirectNaturalView.decode combined.1).1,lower.2+upper.2+(lessEqual upper.1 lower.1).2+4+
      diff.2+combined.2+(DirectNaturalView.decode combined.1).2+4)).2 ≤ _
  unfold stepBudget
  split
  · simp only
    omega
  · simp only
    have sumFee : combined.2 ≤ 32*(width+2) := summed
    omega

private def successor (x : Nat) : Nat × Nat :=
  let word := DirectNaturalView.encode x
  let advanced := BinaryArithmetic.increment true word.1
  let decoded := DirectNaturalView.decode advanced.1
  (decoded.1,word.2+advanced.2+decoded.2+4)

private theorem successor_value (x : Nat) : (successor x).1 = x.succ := by
  simp only [successor,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,
    (BinaryArithmetic.increment_spec ..).1,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  rfl

private def successorBudget (width : Nat) : Nat :=
  16*(width+1)^2+8*(width+1)+16*(width+2)^2+4

private theorem successor_paid {x width : Nat} (fit : x.size ≤ width) :
    (successor x).2 ≤ successorBudget width := by
  let word := DirectNaturalView.encode x
  let advanced := BinaryArithmetic.increment true word.1
  have length : word.1.length ≤ width := (encode_length x).trans_le fit
  have increase := BinaryArithmetic.increment_spec true word.1
  have added := increase.2.2.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right length 1))
  have decoded := decode_paid (increase.2.1.trans (Nat.add_le_add_right length 1))
  have encoded := encode_paid fit
  change word.2+advanced.2+(DirectNaturalView.decode advanced.1).2+4 ≤ successorBudget width
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add encoded added) decoded) _

private def halfBudget (width : Nat) : Nat := MachineNaturalHalf.observationBudget width+8*(2*width+2)

private theorem halfBudget_mono {small large : Nat} (fit : small ≤ large) :
    halfBudget small ≤ halfBudget large := by
  simp only [halfBudget,MachineNaturalHalf.observationBudget,MachineNaturalHalf.fuel,
    AddressedWordOutput.budget]
  gcongr

private def addressedStep (lo hi : Nat) : Option Nat × Nat := stepUsing MachineNaturalHalf.runWord lo hi

private theorem addressedStep_value (lo hi : Nat) :
    (addressedStep lo hi).1 = if lo < hi then some (lo+(hi-lo)/2) else none :=
  stepUsing_value _ (fun word => (MachineNaturalHalf.runWord_spec word).1) lo hi

private theorem addressedStep_paid {lo hi width : Nat} (lowWidth : lo.size ≤ width) (highWidth : hi.size ≤ width) :
    (addressedStep lo hi).2 ≤ stepBudget width+halfBudget width := by
  let lower := (DirectNaturalView.encode lo).1
  let upper := (DirectNaturalView.encode hi).1
  let difference := (BinaryDivision.sub upper lower).1
  have differenceLength : difference.length ≤ width := by
    have low : value lower = lo := by simp only [lower,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
    have high : value upper = hi := by simp only [upper,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
    have size : difference.length = (hi-lo).size := by
      simpa only [difference,low,high] using (BinaryDivision.sub_spec upper lower).2.1
    rw [size]
    exact (Nat.size_le_size (Nat.sub_le hi lo)).trans highWidth
  have fee := (MachineNaturalHalf.runWord_spec difference).2.trans (halfBudget_mono differenceLength)
  have increase : (addressedStep lo hi).2 ≤ (step lo hi).2+halfBudget width := by
    simp only [addressedStep,step,stepUsing,show ∀ bits, (MachineNaturalHalf.runWord bits).1 = bits.tail from
      fun bits => (MachineNaturalHalf.runWord_spec bits).1]
    split
    · simp
    · dsimp only [difference,lower,upper] at fee
      omega
  exact increase.trans (Nat.add_le_add_right (step_paid lowWidth highWidth) _)

structure Run where
  factor : Nat
  trials : Nat
  trialWork : Nat
  controlWork : Nat

private def runUsing (step : Nat → Nat → Option Nat × Nat)
    (nextLower : Nat → Nat × Nat) (accept : Nat → Bool × Nat) : Nat → Nat → Nat → Run
  | 0,lo,_ => ⟨lo,0,0,0⟩
  | fuel+1,lo,hi =>
    let tested := step lo hi
    match tested.1 with
    | none => ⟨lo,0,0,tested.2⟩
    | some mid =>
      let checked := accept mid
      let next := if checked.1 then (runUsing step nextLower accept fuel lo mid,0)
        else
          let advanced := nextLower mid
          (runUsing step nextLower accept fuel advanced.1 hi,advanced.2)
      ⟨next.1.factor,next.1.trials+1,checked.2+next.1.trialWork,tested.2+next.1.controlWork+next.2+4⟩

private theorem runUsing_value (step : Nat → Nat → Option Nat × Nat)
    (same : ∀ lo hi, (step lo hi).1 = if lo < hi then some (lo+(hi-lo)/2) else none)
    (nextLower : Nat → Nat × Nat) (advance : ∀ x, (nextLower x).1 = x.succ)
    (accept : Nat → Bool × Nat) (fuel lo hi : Nat) :
    let output := runUsing step nextLower accept fuel lo hi
    (output.factor,output.trials,output.trialWork) = bisectCounted accept fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
    by_cases span : lo<hi
    · simp only [runUsing,bisectCounted,same,span,ite_true,advance,Nat.succ_eq_add_one]
      split
      · rw [← ih]
      · rw [← ih]
    · simp only [runUsing,bisectCounted,same,span,ite_false]

def run (accept : Nat → Bool × Nat) (fuel lo hi : Nat) : Run := runUsing step successor accept fuel lo hi

theorem run_value (accept : Nat → Bool × Nat) (fuel lo hi : Nat) :
    let output := run accept fuel lo hi
    (output.factor,output.trials,output.trialWork) = bisectCounted accept fuel lo hi :=
  runUsing_value step step_value successor successor_value accept fuel lo hi

def budget (fuel width : Nat) : Nat := fuel*(stepBudget width+successorBudget width+4)

private theorem runUsing_paid (step : Nat → Nat → Option Nat × Nat)
    (same : ∀ lo hi, (step lo hi).1 = if lo < hi then some (lo+(hi-lo)/2) else none)
    (allowance : Nat → Nat)
    (fees : ∀ {lo hi width}, lo.size ≤ width → hi.size ≤ width → (step lo hi).2 ≤ allowance width)
    (nextLower : Nat → Nat × Nat) (advance : ∀ x, (nextLower x).1 = x.succ)
    (nextBudget : Nat → Nat)
    (nextPaid : ∀ {x width : Nat}, x.size ≤ width → (nextLower x).2 ≤ nextBudget width)
    (accept : Nat → Bool × Nat) {width limit fuel lo hi : Nat}
    (word : limit.size ≤ width) (lower : lo ≤ limit) (upper : hi ≤ limit) :
    (runUsing step nextLower accept fuel lo hi).controlWork ≤ fuel*(allowance width+nextBudget width+4) := by
  induction fuel generalizing lo hi with
  | zero => simp [runUsing]
  | succ fuel ih =>
    have paid := fees ((Nat.size_le_size lower).trans word) ((Nat.size_le_size upper).trans word)
    by_cases span : lo<hi
    · let mid := lo+(hi-lo)/2
      have middle : mid < hi := by dsimp [mid]; omega
      have acceptNext := ih lower (middle.le.trans upper)
      have rejectNext := ih (Nat.succ_le_of_lt middle |>.trans upper) upper
      have advanced := nextPaid ((Nat.size_le_size (middle.le.trans upper)).trans word)
      simp only [runUsing,same,span,ite_true,advance]
      change (step lo hi).2+
          (if (accept mid).1 then (runUsing step nextLower accept fuel lo mid,0)
           else (runUsing step nextLower accept fuel mid.succ hi,(nextLower mid).2)).1.controlWork+
          (if (accept mid).1 then (runUsing step nextLower accept fuel lo mid,0)
           else (runUsing step nextLower accept fuel mid.succ hi,(nextLower mid).2)).2+4 ≤ _
      by_cases take : (accept mid).1 = true
      · simp only [take,ite_true,Nat.succ_mul] at *
        omega
      · simp only [take,Bool.false_eq_true,ite_false,Nat.succ_mul] at *
        omega
    · simp only [runUsing,same,span,ite_false,Nat.succ_mul]
      have remain : allowance width ≤ fuel*(allowance width+nextBudget width+4)+
          (allowance width+nextBudget width+4) := by omega
      exact paid.trans remain


theorem run_paid (accept : Nat → Bool × Nat) {width limit fuel lo hi : Nat}
    (word : limit.size ≤ width) (lower : lo ≤ limit) (upper : hi ≤ limit) :
    (run accept fuel lo hi).controlWork ≤ budget fuel width :=
  runUsing_paid step step_value stepBudget step_paid successor successor_value successorBudget successor_paid accept word lower upper

private def initialFuel (hi : Nat) : Nat × Nat :=
  let word := DirectNaturalView.encode hi
  let counted := BinaryCounters.lengthBits word.1
  let decoded := DirectNaturalView.decode counted.1
  (decoded.1,word.2+counted.2+decoded.2+4)

private theorem initialFuel_value {hi : Nat} (positive : 0 < hi) :
    (initialFuel hi).1 = hi.log2+1 := by
  simp only [initialFuel,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,
    (BinaryCounters.lengthBits_spec ..).1,encode_length,BinaryBoundedSampler.size_eq_width positive]
  rfl

private def fuelBudget (width : Nat) : Nat := 2*(16*(width+1)^2)+16*(width+2)^2+4

private theorem initialFuel_paid {hi width : Nat} (fit : hi.size ≤ width) :
    (initialFuel hi).2 ≤ fuelBudget width := by
  let word := DirectNaturalView.encode hi
  let counted := BinaryCounters.lengthBits word.1
  have length : word.1.length ≤ width := (encode_length hi).trans_le fit
  have count := BinaryCounters.lengthBits_spec word.1
  have checked : counted.2 ≤ 16*(width+1)^2 := count.2.2.trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right length 1) 2))
  have decoded : (DirectNaturalView.decode counted.1).2 ≤ 16*(width+2)^2 :=
    decode_paid (count.2.1.trans (Nat.add_le_add_right length 1))
  have encoded : word.2 ≤ 16*(width+1)^2 := encode_paid fit
  change word.2+counted.2+(DirectNaturalView.decode counted.1).2+4 ≤ fuelBudget width
  unfold fuelBudget
  omega

def search (accept : Nat → Bool × Nat) (hi : Nat) : Run :=
  let fuel := initialFuel hi
  let result := run accept fuel.1 1 hi
  { result with controlWork := fuel.2+result.controlWork }

theorem search_value (accept : Nat → Bool × Nat) {hi : Nat} (positive : 0 < hi) :
    let result := search accept hi
    (result.factor,result.trials,result.trialWork) = bisectCounted accept (hi.log2+1) 1 hi := by
  dsimp only [search]
  rw [initialFuel_value positive,run_value]

def searchBudget (width : Nat) : Nat := fuelBudget width+budget width width

theorem search_paid (accept : Nat → Bool × Nat) {hi width : Nat}
    (positive : 0 < hi) (fit : hi.size ≤ width) :
    (search accept hi).controlWork ≤ searchBudget width := by
  have fuel : (initialFuel hi).1 ≤ width := by
    rw [initialFuel_value positive]
    simpa only [BinaryBoundedSampler.size_eq_width positive,FairBitWords.width] using fit
  exact Nat.add_le_add (initialFuel_paid fit)
    ((run_paid accept fit positive (Nat.le_refl hi)).trans (Nat.mul_le_mul_right _ fuel))

theorem searchBudget_mono {small large : Nat} (order : small ≤ large) :
    searchBudget small ≤ searchBudget large := by
  unfold searchBudget fuelBudget budget stepBudget successorBudget
  gcongr

/-- Replace the reached midpoint's word shift with the addressed interpreter.
The oracle and the other binary control operations retain their charges. -/
def searchAddressedHalf (accept : Nat → Bool × Nat) (hi : Nat) : Run :=
  let fuel := initialFuel hi
  let result := runUsing addressedStep successor accept fuel.1 1 hi
  { result with controlWork := fuel.2+result.controlWork }

theorem searchAddressedHalf_value (accept : Nat → Bool × Nat) {hi : Nat} (positive : 0 < hi) :
    let result := searchAddressedHalf accept hi
    (result.factor,result.trials,result.trialWork) = bisectCounted accept (hi.log2+1) 1 hi := by
  dsimp only [searchAddressedHalf]
  rw [initialFuel_value positive,runUsing_value addressedStep addressedStep_value successor successor_value]

def addressedSearchBudget (width : Nat) : Nat :=
  fuelBudget width+width*(stepBudget width+halfBudget width+successorBudget width+4)

theorem searchAddressedHalf_paid (accept : Nat → Bool × Nat) {hi width : Nat}
    (positive : 0 < hi) (fit : hi.size ≤ width) :
    (searchAddressedHalf accept hi).controlWork ≤ addressedSearchBudget width := by
  have fuel : (initialFuel hi).1 ≤ width := by
    rw [initialFuel_value positive]
    simpa only [BinaryBoundedSampler.size_eq_width positive,FairBitWords.width] using fit
  have work := runUsing_paid addressedStep addressedStep_value (fun w => stepBudget w+halfBudget w)
    addressedStep_paid successor successor_value successorBudget successor_paid accept fit positive (Nat.le_refl hi) (fuel := (initialFuel hi).1)
  exact Nat.add_le_add (initialFuel_paid fit) (work.trans (Nat.mul_le_mul_right _ fuel))

theorem addressedSearchBudget_mono {small large : Nat} (order : small ≤ large) :
    addressedSearchBudget small ≤ addressedSearchBudget large := by
  have half := halfBudget_mono order
  unfold addressedSearchBudget fuelBudget stepBudget successorBudget
  gcongr


private def addressedSuccessor (x : Nat) : Nat × Nat := MachineNaturalSum.runNat x 1

private theorem addressedSuccessor_value (x : Nat) : (addressedSuccessor x).1 = x.succ :=
  (MachineNaturalSum.runNat_spec x 1).1

private def addressedSuccessorBudget (width : Nat) : Nat := MachineNaturalSum.naturalBudget (width+1)

private theorem addressedSuccessor_paid {x width : Nat} (fit : x.size ≤ width) :
    (addressedSuccessor x).2 ≤ addressedSuccessorBudget width :=
  (MachineNaturalSum.runNat_spec x 1).2.trans
    (MachineNaturalSum.naturalBudget_mono (Nat.add_le_add_right fit 1))


private def searchWithAddressedEndpoints (step : Nat → Nat → Option Nat × Nat)
    (accept : Nat → Bool × Nat) (hi : Nat) : Run :=
  let fuel := MachineNaturalSize.runNat hi
  let result := runUsing step addressedSuccessor accept fuel.1 1 hi
  { result with controlWork := fuel.2+result.controlWork }

private theorem searchWithAddressedEndpoints_value (step : Nat → Nat → Option Nat × Nat)
    (same : ∀ lo hi, (step lo hi).1 = if lo<hi then some (lo+(hi-lo)/2) else none)
    (accept : Nat → Bool × Nat) {hi : Nat} (positive : 0 < hi) :
    let result := searchWithAddressedEndpoints step accept hi
    (result.factor,result.trials,result.trialWork) = bisectCounted accept (hi.log2+1) 1 hi := by
  dsimp only [searchWithAddressedEndpoints]
  rw [(MachineNaturalSize.runNat_spec hi).1,runUsing_value step same addressedSuccessor addressedSuccessor_value]
  exact congrArg (fun fuel => bisectCounted accept fuel 1 hi) (BinaryBoundedSampler.size_eq_width positive)

private def addressedEndpointsBudget (allowance : Nat → Nat) (width : Nat) : Nat :=
  MachineNaturalSize.naturalBudget width+width*(allowance width+addressedSuccessorBudget width+4)

private theorem searchWithAddressedEndpoints_paid (step : Nat → Nat → Option Nat × Nat)
    (same : ∀ lo hi, (step lo hi).1 = if lo<hi then some (lo+(hi-lo)/2) else none)
    (allowance : Nat → Nat)
    (fees : ∀ {lo hi width}, lo.size ≤ width → hi.size ≤ width → (step lo hi).2 ≤ allowance width)
    (accept : Nat → Bool × Nat) {hi width : Nat} (positive : 0 < hi) (fit : hi.size ≤ width) :
    (searchWithAddressedEndpoints step accept hi).controlWork ≤ addressedEndpointsBudget allowance width := by
  obtain ⟨size,paid⟩ := MachineNaturalSize.runNat_spec hi
  have fuel : (MachineNaturalSize.runNat hi).1 ≤ width := size.trans_le fit
  have work := runUsing_paid step same allowance fees addressedSuccessor
    addressedSuccessor_value addressedSuccessorBudget addressedSuccessor_paid accept fit positive (Nat.le_refl hi)
    (fuel := (MachineNaturalSize.runNat hi).1)
  exact Nat.add_le_add (paid.trans (MachineNaturalSize.naturalBudget_mono fit)) (work.trans (Nat.mul_le_mul_right _ fuel))

private theorem addressedEndpointsBudget_mono (allowance : Nat → Nat) (fees : Monotone allowance)
    {small large : Nat} (order : small ≤ large) :
    addressedEndpointsBudget allowance small ≤ addressedEndpointsBudget allowance large := by
  have size := MachineNaturalSize.naturalBudget_mono order
  have step := fees order
  have successor := MachineNaturalSum.naturalBudget_mono (Nat.add_le_add_right order 1)
  unfold addressedEndpointsBudget addressedSuccessorBudget
  gcongr

/-- Use addressed size, comparison, midpoint arithmetic, and successor
routines in the same exact bisection. The recursion and the oracle
remain separate from those addressed routines. -/
def searchAddressedArithmetic := searchWithAddressedEndpoints MachineBisectionMidpoint.step

theorem searchAddressedArithmetic_value (accept : Nat → Bool × Nat) {hi : Nat} (positive : 0 < hi) :
    let result := searchAddressedArithmetic accept hi
    (result.factor,result.trials,result.trialWork) = bisectCounted accept (hi.log2+1) 1 hi :=
  searchWithAddressedEndpoints_value _ MachineBisectionMidpoint.step_value accept positive

def addressedArithmeticBudget := addressedEndpointsBudget MachineBisectionMidpoint.budget

theorem searchAddressedArithmetic_paid (accept : Nat → Bool × Nat) {hi width : Nat}
    (positive : 0 < hi) (fit : hi.size ≤ width) :
    (searchAddressedArithmetic accept hi).controlWork ≤ addressedArithmeticBudget width :=
  searchWithAddressedEndpoints_paid _ MachineBisectionMidpoint.step_value _ MachineBisectionMidpoint.step_paid
    accept positive fit

theorem addressedArithmeticBudget_mono {small large : Nat} (order : small ≤ large) :
    addressedArithmeticBudget small ≤ addressedArithmeticBudget large :=
  addressedEndpointsBudget_mono _ (by intro _ _ h; exact MachineBisectionMidpoint.budget_mono h) order

/-- Use one framed addressed run for the interval decision and any
reached midpoint. The initial size and reached successor are shared. -/
def searchAddressedStep := searchWithAddressedEndpoints MachineBisectionStepProgram.run

theorem searchAddressedStep_value (accept : Nat → Bool × Nat) {hi : Nat} (positive : 0 < hi) :
    let result := searchAddressedStep accept hi
    (result.factor,result.trials,result.trialWork) = bisectCounted accept (hi.log2+1) 1 hi :=
  searchWithAddressedEndpoints_value _ MachineBisectionStepProgram.run_value accept positive

def addressedStepBudget := addressedEndpointsBudget MachineBisectionStepProgram.budget

theorem searchAddressedStep_paid (accept : Nat → Bool × Nat) {hi width : Nat}
    (positive : 0 < hi) (fit : hi.size ≤ width) :
    (searchAddressedStep accept hi).controlWork ≤ addressedStepBudget width :=
  searchWithAddressedEndpoints_paid _ MachineBisectionStepProgram.run_value _ MachineBisectionStepProgram.run_paid
    accept positive fit

theorem addressedStepBudget_mono {small large : Nat} (order : small ≤ large) :
    addressedStepBudget small ≤ addressedStepBudget large :=
  addressedEndpointsBudget_mono _ (by intro _ _ h; exact MachineBisectionStepProgram.budget_mono h) order

end DirectedFlowCutGap.MeasuredFactorBisectionControl
