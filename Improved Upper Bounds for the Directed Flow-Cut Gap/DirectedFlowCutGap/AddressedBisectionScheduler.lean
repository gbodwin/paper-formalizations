import DirectedFlowCutGap.AddressedBisectionPhaseBudget
import DirectedFlowCutGap.RetainedBisectionWords

/-! Schedule the verified addressed bisection phases across oracle
replies. Retain the physical state between phases. The driver decodes
the emitted oracle arguments and the final lower endpoint. -/
namespace DirectedFlowCutGap.AddressedBisectionScheduler

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open AddressedBisectionService (Endpoints prepare prepareFuel query queryFuel resume resumeFuel)
open MeasuredFactorBisectionControl (Run)
open RationalInstanceEdgeFactor (bisectCounted)
open ReusableAddressedHeap (Fits)

def emitted : List Event → Bits
  | [] => []
  | .emit bit :: more => bit :: emitted more
  | .request _ :: more => emitted more

theorem emitted_word (word : Bits) : emitted (word.map Event.emit) = word := by
  induction word with
  | nil => rfl
  | cons bit more ih => simp only [List.map_cons,emitted,ih]

private def finish (width : ℕ) (prior : BitState 187) (fee : ℕ) : Option Run :=
  (AddressedBisectionLowerReadout.read prior (AddressedBisectionLowerReadout.fuel width)).map fun read =>
    let decoded := BinaryNaturalView.decode (emitted read.events)
    ⟨decoded.1,0,0,fee+read.operations+4*read.events.length+decoded.2+8⟩

def run (width : ℕ) (accept : ℕ → Bool × ℕ) : ℕ → BitState 187 → Option Run
  | 0,prior => finish width prior 0
  | fuel+1,prior =>
    (query prior (queryFuel width)).bind fun reached =>
      let queryFee := reached.operations+4*reached.events.length+8
      match emitted reached.events with
      | [] => none
      | true :: _ => finish width reached.state queryFee
      | false :: word =>
        let middle := BinaryNaturalView.decode word
        let checked := accept middle.1
        (resume reached.state checked.1 (resumeFuel width)).bind fun next =>
          (run width accept fuel next.state).map fun tail =>
            ⟨tail.factor,tail.trials+1,checked.2+tail.trialWork,
              queryFee+middle.2+next.operations+tail.controlWork+12⟩

private theorem finish_value {width : ℕ} {prior : BitState 187} {upper lower : Bits} (fee : ℕ)
    (fit : Fits prior) (represented : Endpoints (eraseState prior) upper lower) (low : lower.length ≤ width) :
    ∃ result, finish width prior fee = some result ∧ (result.factor,result.trials,result.trialWork) = (value lower,0,0) := by
  obtain ⟨read,found,events,_,_⟩ := AddressedBisectionLowerReadout.read_spec fit represented low
  rw [finish,found]
  refine ⟨_,rfl,?_⟩
  simp only [events,emitted_word,BinaryNaturalView.decode_value]

private theorem midpoint_value (upper lower : Bits) (openInterval : value lower < value upper) :
    value (MachineBisectionStepProgram.payload upper lower) = value lower+(value upper-value lower)/2 := by
  have sum := (add_spec false upper lower).1
  rw [MachineBisectionStepProgram.payload,MachineNaturalHalf.output_value,sum,Bool.toNat_false,add_zero]
  omega

private theorem midpoint_width {upper lower : Bits} {width : ℕ}
    (high : upper.length ≤ width) (low : lower.length ≤ width) :
    (MachineBisectionStepProgram.payload upper lower).length ≤ width := by
  have length := (add_spec false upper lower).2.1.trans (Nat.add_le_add_right (max_le high low) 1)
  unfold MachineBisectionStepProgram.payload
  rw [List.length_tail]
  omega

private theorem response_width {upper lower : Bits} {width : ℕ}
    (high : upper.length ≤ width) (low : lower.length ≤ width)
    (openInterval : value lower < value upper) (accepted : Bool) :
    let word := MachineBisectionStepProgram.payload upper lower
    (if accepted then word else upper).length ≤ width ∧
    (if accepted then lower else (increment true word).1).length ≤ width := by
  have mid := midpoint_width high low
  have corner := midpoint_value upper lower openInterval
  have highEnough : value upper < 2^width :=
    (value_lt upper).trans_le (Nat.pow_le_pow_right (by decide) high)
  have nextWithin : (increment true (MachineBisectionStepProgram.payload upper lower)).1.length ≤ width :=
    RetainedBisectionWords.increment_width mid (by omega)
  cases accepted
  · exact ⟨high,nextWithin⟩
  · exact ⟨mid,low⟩


attribute [local irreducible] query resume

set_option maxRecDepth 4096 in
theorem run_value (width : ℕ) (accept : ℕ → Bool × ℕ) (fuel : ℕ)
    {prior : BitState 187} {upper lower : Bits} (fit : Fits prior)
    (represented : Endpoints (eraseState prior) upper lower) (ready : prior.pc = 140)
    (high : upper.length ≤ width) (low : lower.length ≤ width) :
    ∃ result, run width accept fuel prior = some result ∧
      (result.factor,result.trials,result.trialWork) = bisectCounted accept fuel (value lower) (value upper) := by
  induction fuel generalizing prior upper lower with
  | zero =>
    simpa only [run,bisectCounted] using finish_value 0 fit represented low
  | succ fuel ih =>
    obtain ⟨reached,asked,events,words,_,stillFits,_,place⟩ :=
      AddressedBisectionService.query_spec fit represented ready high low
    have test := (lessEqual_spec upper lower).1
    cases closed : (lessEqual upper lower).1 with
    | true =>
      have short : ¬ value lower < value upper := Nat.not_lt_of_ge (test.mp closed)
      let fee := reached.operations+4*reached.events.length+8
      obtain ⟨result,finished,ledger⟩ := finish_value fee stillFits words low
      refine ⟨result,?_,?_⟩
      · simpa only [run,asked,Option.bind,events,emitted_word,MachineBisectionStepProgram.output,closed,ite_true,fee] using finished
      · simpa only [bisectCounted,short,ite_false] using ledger
    | false =>
      have openInterval : value lower < value upper := by
        by_contra short
        have confused := test.mpr (Nat.le_of_not_gt short)
        rw [closed] at confused
        contradiction
      let word := MachineBisectionStepProgram.payload upper lower
      have wordValue := midpoint_value upper lower openInterval
      have wordFits := midpoint_width high low
      simp only [closed,Bool.false_eq_true,ite_false] at place
      let checked := accept (value word)
      obtain ⟨next,answered,_,updated,again,_,nextFits,_⟩ :=
        AddressedBisectionService.resume_spec stillFits words place.1 place.2 wordFits checked.1
      obtain ⟨upperFits,lowerFits⟩ := response_width high low openInterval checked.1
      obtain ⟨tail,continued,ledger⟩ := ih nextFits updated again upperFits lowerFits
      let middle := BinaryNaturalView.decode word
      let output : Run := ⟨tail.factor,tail.trials+1,checked.2+tail.trialWork,
        reached.operations+4*reached.events.length+8+middle.2+next.operations+tail.controlWork+12⟩
      refine ⟨output,?_,?_⟩
      · simp only [run,asked,Option.bind,events,emitted_word,MachineBisectionStepProgram.output,closed,
          Bool.false_eq_true,ite_false,BinaryNaturalView.decode_value,answered,continued,Option.map,checked,word,output,middle]
      · have plus : value (increment true (MachineBisectionStepProgram.payload upper lower)).1 =
            value (MachineBisectionStepProgram.payload upper lower)+1 := by
          simpa only [Bool.toNat_true] using (increment_spec true word).1
        simp only [output,bisectCounted,openInterval,ite_true,← wordValue]
        cases picked : checked.1 with
        | false =>
          simp only [picked,Bool.false_eq_true,ite_false] at ledger ⊢
          rw [plus] at ledger
          rw [← ledger]
        | true =>
          simp only [picked,ite_true] at ledger ⊢
          rw [← ledger]

def search (accept : ℕ → Bool × ℕ) (hi : ℕ) : Option Run :=
  let upper := BinaryNaturalView.encode hi
  let size := RetainedBisectionWords.sizeWords upper.1
  let source := FramedBinaryOperands.input upper.1 [true]
  (prepare source (prepareFuel size.1)).bind fun prepared =>
    (run size.1 accept size.1 prepared.state).map fun reached =>
      {reached with controlWork := upper.2+size.2+8*(source.length+1)+prepared.operations+reached.controlWork+12}

set_option maxRecDepth 4096 in
theorem search_value (accept : ℕ → Bool × ℕ) {hi : ℕ} (positive : 0 < hi) :
    ∃ result, search accept hi = some result ∧
      (result.factor,result.trials,result.trialWork) = bisectCounted accept (hi.log2+1) 1 hi := by
  let upper := BinaryNaturalView.encode hi
  let size := RetainedBisectionWords.sizeWords upper.1
  have gas : size.1 = hi.size :=
    (RetainedBisectionWords.sizeWords_spec upper.1).1.trans (congrArg Nat.size (BinaryNaturalView.encode_value hi))
  have high : upper.1.length ≤ size.1 := by
    rw [gas]
    simp only [upper,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len,le_refl]
  have widthPositive : 1 ≤ hi.size := by
    rw [BinaryBoundedSampler.size_eq_width positive]
    exact Nat.succ_pos _
  have low : ([true] : Bits).length ≤ size.1 := by
    rw [gas]
    exact widthPositive
  obtain ⟨ready,prepared,represented,atEntry,_,fits⟩ :=
    AddressedBisectionService.prepare_spec upper.1 [true] [] high low
  rw [List.append_nil] at prepared
  obtain ⟨result,reached,ledger⟩ := run_value size.1 accept size.1 fits represented atEntry high low
  have upperValue : value upper.1 = hi := BinaryNaturalView.encode_value hi
  have used : size.1 = hi.log2+1 := gas.trans (BinaryBoundedSampler.size_eq_width positive)
  let source := FramedBinaryOperands.input upper.1 [true]
  let output : Run := {result with controlWork :=
    upper.2+size.2+8*(source.length+1)+ready.operations+result.controlWork+12}
  refine ⟨output,?_,?_⟩
  · dsimp only [upper,size] at prepared reached
    unfold search
    simp only [prepared,Option.bind,reached,Option.map,output,source,upper,size]
  · simpa only [output,used,upperValue,BinaryArithmetic.value,Bool.toNat_true,mul_zero,add_zero] using ledger


private def decodeBudget (width : ℕ) : ℕ := 16*(width+1)^2

private theorem decode_paid {width : ℕ} {word : Bits} (fits : word.length ≤ width) :
    (BinaryNaturalView.decode word).2 ≤ decodeBudget width :=
  (BinaryNaturalView.decode_paid word).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right fits 1) 2))

private def finalBudget (width heap : ℕ) : ℕ :=
  AddressedBisectionPhaseBudget.allowance heap (AddressedBisectionLowerReadout.fuel width) width+
    4*width+decodeBudget width+8

private def roundGrowth (width : ℕ) : ℕ := 8*width+10

private def roundBudget (width heap : ℕ) : ℕ :=
  AddressedBisectionPhaseBudget.allowance heap (queryFuel width) (2*width+2)+4*(2*width+2)+8+
    decodeBudget width+AddressedBisectionPhaseBudget.allowance heap (resumeFuel width) 1+12

def runBudget (width heap fuel : ℕ) : ℕ := finalBudget width heap+fuel*roundBudget width heap

private theorem finish_paid {width heap : ℕ} {prior : BitState 187} {upper lower : Bits} {result : Run}
    (fee : ℕ) (fit : Fits prior) (represented : Endpoints (eraseState prior) upper lower)
    (low : lower.length ≤ width) (memory : prior.heap.length ≤ heap)
    (found : finish width prior fee = some result) : result.controlWork ≤ fee+finalBudget width heap := by
  obtain ⟨read,seen,events,_,_⟩ := AddressedBisectionLowerReadout.read_spec fit represented low
  have paid := AddressedBisectionPhaseBudget.final_paid fit represented low memory seen
  have parsed := decode_paid low
  rw [finish,seen,Option.map,Option.some.injEq] at found
  subst result
  simp only [finalBudget,events,List.length_map,emitted_word]
  omega

set_option maxRecDepth 4096 in
theorem run_paid (width heap : ℕ) (accept : ℕ → Bool × ℕ) (fuel : ℕ)
    {prior : BitState 187} {upper lower : Bits} {result : Run} (fit : Fits prior)
    (represented : Endpoints (eraseState prior) upper lower) (ready : prior.pc = 140)
    (high : upper.length ≤ width) (low : lower.length ≤ width)
    (memory : prior.heap.length+fuel*roundGrowth width ≤ heap) (found : run width accept fuel prior = some result) :
    result.controlWork ≤ runBudget width heap fuel := by
  induction fuel generalizing prior upper lower result with
  | zero =>
    have paid := finish_paid (heap := heap) 0 fit represented low (by omega) found
    simpa only [runBudget,Nat.zero_mul,Nat.add_zero,Nat.zero_add] using paid
  | succ fuel ih =>
    obtain ⟨reached,asked,events,words,_,stillFits,_,place⟩ :=
      AddressedBisectionService.query_spec fit represented ready high low
    have initialHeap : prior.heap.length ≤ heap := by omega
    obtain ⟨queryFee,queryHeap⟩ :=
      AddressedBisectionPhaseBudget.query_paid fit represented ready high low initialHeap asked
    have queryWithin : reached.state.heap.length ≤ heap := by
      unfold roundGrowth at memory
      rw [Nat.succ_mul] at memory
      omega
    have eventCount : reached.events.length ≤ 2*width+2 := by
      rw [events,List.length_map]
      have count := MachineBisectionStepProgram.output_length upper lower
      omega
    cases closed : (lessEqual upper lower).1 with
    | true =>
      simp only [run,asked,Option.bind,events,emitted_word,MachineBisectionStepProgram.output,closed,ite_true] at found
      have final := finish_paid _ stillFits words low queryWithin found
      have count : ([true].map Event.emit).length ≤ 2*width+2 := by simp
      unfold runBudget
      rw [Nat.add_mul,Nat.one_mul]
      unfold roundBudget
      omega
    | false =>
      have openInterval : value lower < value upper := by
        by_contra short
        have confused := (lessEqual_spec upper lower).1.mpr (Nat.le_of_not_gt short)
        rw [closed] at confused
        contradiction
      let word := MachineBisectionStepProgram.payload upper lower
      let checked := accept (value word)
      have wordFits := midpoint_width high low
      simp only [closed,Bool.false_eq_true,ite_false] at place
      obtain ⟨next,answered,_,updated,again,_,nextFits,_⟩ :=
        AddressedBisectionService.resume_spec stillFits words place.1 place.2 wordFits checked.1
      obtain ⟨replyFee,replyHeap⟩ :=
        AddressedBisectionPhaseBudget.resume_paid stillFits words place.1 place.2 wordFits queryWithin checked.1 answered
      have nextHeap : next.state.heap.length+fuel*roundGrowth width ≤ heap := by
        unfold roundGrowth at memory ⊢
        rw [Nat.succ_mul] at memory
        omega
      obtain ⟨hFit,lFit⟩ := response_width high low openInterval checked.1
      obtain ⟨tail,continued,_⟩ := run_value width accept fuel nextFits updated again hFit lFit
      have remaining := ih nextFits updated again hFit lFit nextHeap continued
      have decodeFee : (BinaryNaturalView.decode word).2 ≤ decodeBudget width := decode_paid wordFits
      simp only [run,asked,Option.bind,events,emitted_word,MachineBisectionStepProgram.output,closed,
        Bool.false_eq_true,ite_false,BinaryNaturalView.decode_value,answered,continued,Option.map,Option.some.injEq,
        checked,word] at found
      subst result
      have traceWidth : ((false::word).map Event.emit).length ≤ 2*width+2 := by
        simpa only [events,MachineBisectionStepProgram.output,closed,Bool.false_eq_true,ite_false,word] using eventCount
      change reached.operations+4*((false::word).map Event.emit).length+8+
        (BinaryNaturalView.decode word).2+next.operations+tail.controlWork+12 ≤ runBudget width heap (fuel+1)
      unfold runBudget at remaining ⊢
      rw [Nat.add_mul,Nat.one_mul]
      unfold roundBudget at remaining ⊢
      omega


private def heapBudget (width : ℕ) : ℕ := prepareFuel width+width*roundGrowth width

def searchBudget (width : ℕ) : ℕ :=
  decodeBudget width+RetainedBisectionWords.sizeWordsBudget width+8*(2*width+5)+
    AddressedBisectionPhaseBudget.allowance 0 (prepareFuel width) (4*width+2)+
    runBudget width (heapBudget width) width+12

set_option maxRecDepth 4096 in
theorem search_paid (accept : ℕ → Bool × ℕ) {hi width : ℕ} {result : Run}
    (positive : 0 < hi) (fit : hi.size ≤ width) (found : search accept hi = some result) :
    result.controlWork ≤ searchBudget width := by
  let upper := BinaryNaturalView.encode hi
  let size := RetainedBisectionWords.sizeWords upper.1
  let source := FramedBinaryOperands.input upper.1 [true]
  have upperSize : upper.1.length = hi.size := by
    simp only [upper,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
  have gas : size.1 = hi.size :=
    (RetainedBisectionWords.sizeWords_spec upper.1).1.trans (congrArg Nat.size (BinaryNaturalView.encode_value hi))
  have high : upper.1.length ≤ size.1 := upperSize.trans_le gas.symm.le
  have widthPositive : 1 ≤ hi.size := by
    rw [BinaryBoundedSampler.size_eq_width positive]
    exact Nat.succ_pos _
  have low : ([true] : Bits).length ≤ size.1 := by rw [gas]; exact widthPositive
  obtain ⟨ready,prepared,represented,atEntry,_,fits⟩ :=
    AddressedBisectionService.prepare_spec upper.1 [true] [] high low
  obtain ⟨firstFee,firstHeap⟩ := AddressedBisectionPhaseBudget.prepare_paid high low prepared
  rw [List.append_nil] at prepared
  obtain ⟨body,reached,_⟩ := run_value size.1 accept size.1 fits represented atEntry high low
  have formatted : prepare source (prepareFuel size.1) = some ready := prepared
  have heapRoom : ready.state.heap.length+size.1*roundGrowth size.1 ≤ heapBudget size.1 := by
    exact Nat.add_le_add_right firstHeap _
  have restFee := run_paid size.1 (heapBudget size.1) accept size.1 fits represented atEntry high low heapRoom reached
  have frames : source.length+1 ≤ 2*width+5 := by
    dsimp only [source]
    simp only [FramedBinaryOperands.input,List.length_append,SelfDelimitedWordProgram.encode_length,
      List.length_cons,List.length_nil,upperSize]
    omega
  have sized : size.2 ≤ RetainedBisectionWords.sizeWordsBudget width :=
    (RetainedBisectionWords.sizeWords_spec upper.1).2.trans
    (RetainedBisectionWords.sizeWordsBudget_mono (upperSize.trans_le fit))
  have encoded : upper.2 ≤ decodeBudget width :=
    (BinaryNaturalView.encode_paid hi).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right fit 1) 2))
  have gasFit : size.1 ≤ width := gas.trans_le fit
  have compare :
      AddressedBisectionPhaseBudget.allowance 0 (prepareFuel size.1) (4*size.1+2)+
        runBudget size.1 (heapBudget size.1) size.1 ≤
      AddressedBisectionPhaseBudget.allowance 0 (prepareFuel width) (4*width+2)+
        runBudget width (heapBudget width) width := by
    unfold runBudget heapBudget finalBudget roundBudget decodeBudget roundGrowth
      AddressedBisectionPhaseBudget.allowance prepareFuel queryFuel resumeFuel
      AddressedBisectionLowerReadout.fuel completeBound runBound stepBound
    gcongr
  have work : ready.operations+body.controlWork ≤ _ :=
    (Nat.add_le_add firstFee restFee).trans compare
  dsimp only [upper,size] at formatted reached
  simp only [search,Option.bind,Option.map] at found
  -- The endpoint preparation and loop receipts determine the same executable record.
  rw [formatted] at found
  simp only [reached,Option.some.injEq] at found
  subst result
  change upper.2+size.2+8*(source.length+1)+ready.operations+body.controlWork+12 ≤ _
  unfold searchBudget
  omega

theorem searchBudget_mono {small large : ℕ} (order : small ≤ large) :
    searchBudget small ≤ searchBudget large := by
  have size := RetainedBisectionWords.sizeWordsBudget_mono order
  unfold searchBudget runBudget heapBudget finalBudget roundBudget decodeBudget roundGrowth
    AddressedBisectionPhaseBudget.allowance prepareFuel queryFuel resumeFuel
    AddressedBisectionLowerReadout.fuel completeBound runBound stepBound
  gcongr

/-- A single explicit polynomial bounds the scalar addressed search
ledger, including the heap retained across the query and reply phases. -/
theorem searchBudget_polynomial (width : ℕ) : searchBudget width ≤ 10^12*(width+1)^6 := by
  unfold searchBudget runBudget heapBudget finalBudget roundBudget decodeBudget roundGrowth
    AddressedBisectionPhaseBudget.allowance prepareFuel queryFuel resumeFuel
    AddressedBisectionLowerReadout.fuel completeBound runBound stepBound controlCost
    RetainedBisectionWords.sizeWordsBudget MachineNaturalSize.observationBudget MachineNaturalSize.fuel
  dsimp only
  ring_nf
  gcongr <;> omega

def searchTotal (accept : ℕ → Bool × ℕ) (hi : ℕ) : Run :=
  (search accept hi).getD (RetainedBisectionWords.search accept hi)

theorem searchTotal_value (accept : ℕ → Bool × ℕ) {hi : ℕ} (positive : 0 < hi) :
    let result := searchTotal accept hi
    (result.factor,result.trials,result.trialWork) = bisectCounted accept (hi.log2+1) 1 hi := by
  obtain ⟨_,found,same⟩ := search_value accept positive
  simpa only [searchTotal,found,Option.getD_some] using same

theorem searchTotal_paid (accept : ℕ → Bool × ℕ) {hi width : ℕ} (positive : 0 < hi) (fit : hi.size ≤ width) :
    (searchTotal accept hi).controlWork ≤ searchBudget width := by
  obtain ⟨_,found,_⟩ := search_value accept positive
  simpa only [searchTotal,found,Option.getD_some] using search_paid accept positive fit found

end DirectedFlowCutGap.AddressedBisectionScheduler
