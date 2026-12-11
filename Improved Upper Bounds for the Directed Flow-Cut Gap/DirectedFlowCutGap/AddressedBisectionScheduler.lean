import DirectedFlowCutGap.AddressedBisectionPhaseBudget
import DirectedFlowCutGap.RetainedBisectionWords
import DirectedFlowCutGap.MachineNaturalTrim

/-! Schedule the verified addressed bisection phases across oracle
replies. Retain the physical state between phases and pass the emitted
word to the oracle adapter. The readout decodes the final lower endpoint. -/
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

structure Reply where
  accepted : Bool
  trialWork : ℕ
  controlWork : ℕ

private def numericReply (accept : ℕ → Bool × ℕ) (word : Bits) : Reply :=
  let decoded := BinaryNaturalView.decode word
  let answer := accept decoded.1
  ⟨answer.1, answer.2, decoded.2⟩

def runResponding (width : ℕ) (reply : Bits → Reply) : ℕ → BitState 187 → Option Run
  | 0,prior => finish width prior 0
  | fuel+1,prior =>
    (query prior (queryFuel width)).bind fun reached =>
      let queryFee := reached.operations+4*reached.events.length+8
      match emitted reached.events with
      | [] => none
      | true :: _ => finish width reached.state queryFee
      | false :: word =>
        let answer := reply word
        (resume reached.state answer.accepted (resumeFuel width)).bind fun next =>
          (runResponding width reply fuel next.state).map fun tail =>
            ⟨tail.factor,tail.trials+1,answer.trialWork+tail.trialWork,
              queryFee+answer.controlWork+next.operations+tail.controlWork+12⟩

def run (width : ℕ) (accept : ℕ → Bool × ℕ) : ℕ → BitState 187 → Option Run :=
  runResponding width (numericReply accept)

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
/-- Compare the decisions and the trial ledger independently. This lets an
oracle adapter preserve decisions while using a different representation fee. -/
theorem runResponding_value (width : ℕ) (reply : Bits → Reply) (accept : ℕ → Bool × ℕ)
    (fees : ℕ → ℕ → Prop) (zero : fees 0 0)
    (add : ∀ {a b x y}, fees a b → fees x y → fees (a+x) (b+y))
    (agrees : ∀ word, word.length ≤ width →
      (reply word).accepted = (accept (value word)).1 ∧ fees (reply word).trialWork (accept (value word)).2)
    (fuel : ℕ) {prior : BitState 187} {upper lower : Bits} (fit : Fits prior)
    (represented : Endpoints (eraseState prior) upper lower) (ready : prior.pc = 140)
    (high : upper.length ≤ width) (low : lower.length ≤ width) :
    let reference := bisectCounted accept fuel (value lower) (value upper)
    ∃ result, runResponding width reply fuel prior = some result ∧
      (result.factor,result.trials) = (reference.1, reference.2.1) ∧ fees result.trialWork reference.2.2 := by
  induction fuel generalizing prior upper lower with
  | zero =>
    obtain ⟨result,found,ledger⟩ := finish_value 0 fit represented low
    simp only [Prod.mk.injEq] at ledger
    refine ⟨result,found,?_,?_⟩
    · simp only [bisectCounted,ledger.1,ledger.2.1]
    · simpa only [bisectCounted,ledger.2.2] using zero
  | succ fuel ih =>
    obtain ⟨reached,asked,events,words,_,stillFits,_,place⟩ :=
      AddressedBisectionService.query_spec fit represented ready high low
    have test := (lessEqual_spec upper lower).1
    cases closed : (lessEqual upper lower).1 with
    | true =>
      have short : ¬ value lower < value upper := Nat.not_lt_of_ge (test.mp closed)
      let fee := reached.operations+4*reached.events.length+8
      obtain ⟨result,finished,ledger⟩ := finish_value fee stillFits words low
      simp only [Prod.mk.injEq] at ledger
      refine ⟨result,?_,?_,?_⟩
      · simpa only [runResponding,asked,Option.bind,events,emitted_word,
          MachineBisectionStepProgram.output,closed,ite_true,fee] using finished
      · simp only [bisectCounted,short,ite_false,ledger.1,ledger.2.1]
      · simpa only [bisectCounted,short,ite_false,ledger.2.2] using zero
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
      let answer := reply word
      obtain ⟨decides,charges⟩ := agrees word wordFits
      change answer.accepted = (accept (value word)).1 at decides
      change fees answer.trialWork (accept (value word)).2 at charges
      obtain ⟨next,answered,_,updated,again,_,nextFits,_⟩ :=
        AddressedBisectionService.resume_spec stillFits words place.1 place.2 wordFits answer.accepted
      obtain ⟨upperFits,lowerFits⟩ := response_width high low openInterval answer.accepted
      obtain ⟨tail,continued,decision,ledger⟩ := ih nextFits updated again upperFits lowerFits
      let output : Run := ⟨tail.factor,tail.trials+1,answer.trialWork+tail.trialWork,
        reached.operations+4*reached.events.length+8+answer.controlWork+next.operations+tail.controlWork+12⟩
      refine ⟨output,?_,?_⟩
      · simp only [runResponding,asked,Option.bind,events,emitted_word,MachineBisectionStepProgram.output,
          closed,Bool.false_eq_true,ite_false,answered,continued,Option.map,answer,word,output]
      · have plus : value (increment true (MachineBisectionStepProgram.payload upper lower)).1 =
            value (MachineBisectionStepProgram.payload upper lower)+1 := by
          simpa only [Bool.toNat_true] using (increment_spec true word).1
        simp only [output,bisectCounted,openInterval,ite_true,← wordValue,Prod.mk.injEq]
        cases picked : answer.accepted with
        | false =>
          have agreesOnBranch : (accept (value (MachineBisectionStepProgram.payload upper lower))).1 = false :=
            decides.symm.trans picked
          simp only [picked,Bool.false_eq_true,ite_false,plus] at decision ledger
          simp only [agreesOnBranch,Bool.false_eq_true,ite_false]
          exact ⟨⟨congrArg Prod.fst decision,congrArg (fun counts => counts.2+1) decision⟩,add charges ledger⟩
        | true =>
          have agreesOnBranch : (accept (value (MachineBisectionStepProgram.payload upper lower))).1 = true :=
            decides.symm.trans picked
          simp only [picked,ite_true] at decision ledger
          simp only [agreesOnBranch,ite_true]
          exact ⟨⟨congrArg Prod.fst decision,congrArg (fun counts => counts.2+1) decision⟩,add charges ledger⟩

theorem run_value (width : ℕ) (accept : ℕ → Bool × ℕ) (fuel : ℕ)
    {prior : BitState 187} {upper lower : Bits} (fit : Fits prior)
    (represented : Endpoints (eraseState prior) upper lower) (ready : prior.pc = 140)
    (high : upper.length ≤ width) (low : lower.length ≤ width) :
    ∃ result, run width accept fuel prior = some result ∧
      (result.factor,result.trials,result.trialWork) = bisectCounted accept fuel (value lower) (value upper) := by
  obtain ⟨result,found,decision,ledger⟩ :=
    runResponding_value width (numericReply accept) accept Eq rfl
      (fun first rest => congrArg₂ (·+·) first rest)
      (by intro word _; simp only [numericReply,BinaryNaturalView.decode_value,and_self])
      fuel fit represented ready high low
  have factor := congrArg (fun counts : ℕ × ℕ => counts.1) decision
  have trials := congrArg (fun counts : ℕ × ℕ => counts.2) decision
  exact ⟨result,found,Prod.ext factor (Prod.ext trials ledger)⟩

private def searchUpper (reply : Bits → Reply) (upper : Bits) (fee : ℕ) : Option Run :=
  let size := RetainedBisectionWords.sizeWords upper
  let source := FramedBinaryOperands.input upper [true]
  (prepare source (prepareFuel size.1)).bind fun prepared =>
    (runResponding size.1 reply size.1 prepared.state).map fun reached =>
      {reached with controlWork := fee+size.2+8*(source.length+1)+prepared.operations+reached.controlWork+12}

def searchResponding (reply : Bits → Reply) (hi : ℕ) : Option Run :=
  let upper := BinaryNaturalView.encode hi
  searchUpper reply upper.1 upper.2

/-- Read an existing binary upper endpoint. Accept padded words and
charge the normalization once before framing the interval. -/
def searchWords (reply : Bits → Reply) (upper : Bits) : Option Run :=
  let canonical := MachineNaturalTrim.runWord upper
  searchUpper reply canonical.1 canonical.2

def searchCanonicalWords (reply : Bits → Reply) (upper : Bits) : Option Run :=
  searchUpper reply upper 0

private def addStartFee (fee : ℕ) (result : Run) : Run :=
  {result with controlWork := fee+result.controlWork}

private theorem searchUpper_adds (reply : Bits → Reply) (upper : Bits) (fee : ℕ) :
    searchUpper reply upper fee = (searchUpper reply upper 0).map (addStartFee fee) := by
  unfold searchUpper
  dsimp only
  cases start : prepare (FramedBinaryOperands.input upper [true])
      (prepareFuel (RetainedBisectionWords.sizeWords upper).1) with
  | none => rfl
  | some ready =>
    simp only [Option.bind]
    cases runResponding (RetainedBisectionWords.sizeWords upper).1 reply
      (RetainedBisectionWords.sizeWords upper).1 ready.state with
    | none => rfl
    | some result => simp only [Option.map_some,addStartFee,Nat.zero_add,Nat.add_assoc]

attribute [local irreducible] searchUpper

set_option maxRecDepth 4096 in
theorem searchWords_refines (reply : Bits → Reply) (upper : Bits) :
    Option.Rel (fun raw numeric : Run =>
      (raw.factor,raw.trials,raw.trialWork) = (numeric.factor,numeric.trials,numeric.trialWork) ∧
        raw.controlWork ≤ numeric.controlWork+(MachineNaturalTrim.runWord upper).2)
      (searchWords reply upper) (searchResponding reply (value upper)) := by
  have same : (MachineNaturalTrim.runWord upper).1 = (BinaryNaturalView.encode (value upper)).1 := by
    rw [(MachineNaturalTrim.runWord_spec upper).1,BinaryNaturalView.encode_bits,
      ← (trim_spec upper).2.1,normal_bits (trim_spec upper).1]
  rw [searchWords,searchResponding,same,
    searchUpper_adds reply _ (MachineNaturalTrim.runWord upper).2,
    searchUpper_adds reply _ (BinaryNaturalView.encode (value upper)).2]
  cases searchUpper reply (BinaryNaturalView.encode (value upper)).1 0 with
  | none => exact .none
  | some body =>
    apply Option.Rel.some
    refine ⟨rfl,?_⟩
    simp only [addStartFee]
    omega

set_option maxRecDepth 4096 in
theorem searchCanonicalWords_refines (reply : Bits → Reply) {upper : Bits} (normalized : Normal upper) :
    Option.Rel (fun raw numeric : Run =>
      (raw.factor,raw.trials,raw.trialWork) = (numeric.factor,numeric.trials,numeric.trialWork) ∧
        raw.controlWork ≤ numeric.controlWork)
      (searchCanonicalWords reply upper) (searchResponding reply (value upper)) := by
  have same : (BinaryNaturalView.encode (value upper)).1 = upper := by
    rw [BinaryNaturalView.encode_bits,normal_bits normalized]
  rw [searchCanonicalWords,searchResponding,same,
    searchUpper_adds reply upper (BinaryNaturalView.encode (value upper)).2]
  cases searchUpper reply upper 0 with
  | none => exact .none
  | some body =>
    apply Option.Rel.some
    exact ⟨rfl,Nat.le_add_left ..⟩

def search (accept : ℕ → Bool × ℕ) (hi : ℕ) : Option Run :=
  searchResponding (numericReply accept) hi

set_option maxRecDepth 4096 in
theorem searchResponding_value (reply : Bits → Reply) (accept : ℕ → Bool × ℕ)
    (fees : ℕ → ℕ → Prop) (zero : fees 0 0)
    (add : ∀ {a b x y}, fees a b → fees x y → fees (a+x) (b+y))
    {hi : ℕ} (positive : 0 < hi)
    (agrees : ∀ word, word.length ≤ hi.size →
      (reply word).accepted = (accept (value word)).1 ∧ fees (reply word).trialWork (accept (value word)).2) :
    let reference := bisectCounted accept (hi.log2+1) 1 hi
    ∃ result, searchResponding reply hi = some result ∧
      (result.factor,result.trials) = (reference.1, reference.2.1) ∧ fees result.trialWork reference.2.2 := by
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
  obtain ⟨result,reached,decision,ledger⟩ := runResponding_value size.1 reply accept fees zero add
    (fun word within => agrees word (within.trans gas.le)) size.1 fits represented atEntry high low
  have upperValue : value upper.1 = hi := BinaryNaturalView.encode_value hi
  have used : size.1 = hi.log2+1 := gas.trans (BinaryBoundedSampler.size_eq_width positive)
  let source := FramedBinaryOperands.input upper.1 [true]
  let output : Run := {result with controlWork :=
    upper.2+size.2+8*(source.length+1)+ready.operations+result.controlWork+12}
  refine ⟨output,?_,?_,?_⟩
  · dsimp only [upper,size] at prepared reached
    unfold searchResponding searchUpper
    simp only [prepared,Option.bind,reached,Option.map,output,source,upper,size]
  · simpa only [output,used,upperValue,BinaryArithmetic.value,Bool.toNat_true,mul_zero,add_zero] using decision
  · simpa only [output,used,upperValue,BinaryArithmetic.value,Bool.toNat_true,mul_zero,add_zero] using ledger


theorem search_value (accept : ℕ → Bool × ℕ) {hi : ℕ} (positive : 0 < hi) :
    ∃ result, search accept hi = some result ∧
      (result.factor,result.trials,result.trialWork) = bisectCounted accept (hi.log2+1) 1 hi := by
  obtain ⟨result,found,decision,ledger⟩ :=
    searchResponding_value (numericReply accept) accept Eq rfl
      (fun first rest => congrArg₂ (·+·) first rest) positive
      (by intro word _; simp only [numericReply,BinaryNaturalView.decode_value,and_self])
  have factor := congrArg (fun counts : ℕ × ℕ => counts.1) decision
  have trials := congrArg (fun counts : ℕ × ℕ => counts.2) decision
  exact ⟨result,found,Prod.ext factor (Prod.ext trials ledger)⟩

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
theorem runResponding_paid (width heap : ℕ) (reply : Bits → Reply)
    (metered : ∀ word, word.length ≤ width → (reply word).controlWork ≤ decodeBudget width) (fuel : ℕ)
    {prior : BitState 187} {upper lower : Bits} {result : Run} (fit : Fits prior)
    (represented : Endpoints (eraseState prior) upper lower) (ready : prior.pc = 140)
    (high : upper.length ≤ width) (low : lower.length ≤ width)
    (memory : prior.heap.length+fuel*roundGrowth width ≤ heap) (found : runResponding width reply fuel prior = some result) :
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
      simp only [runResponding,asked,Option.bind,events,emitted_word,MachineBisectionStepProgram.output,closed,ite_true] at found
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
      let answer := reply word
      have wordFits := midpoint_width high low
      simp only [closed,Bool.false_eq_true,ite_false] at place
      obtain ⟨next,answered,_,updated,again,_,nextFits,_⟩ :=
        AddressedBisectionService.resume_spec stillFits words place.1 place.2 wordFits answer.accepted
      obtain ⟨replyFee,replyHeap⟩ :=
        AddressedBisectionPhaseBudget.resume_paid stillFits words place.1 place.2 wordFits queryWithin answer.accepted answered
      have nextHeap : next.state.heap.length+fuel*roundGrowth width ≤ heap := by
        unfold roundGrowth at memory ⊢
        rw [Nat.succ_mul] at memory
        omega
      obtain ⟨hFit,lFit⟩ := response_width high low openInterval answer.accepted
      have reduced : (runResponding width reply fuel next.state).map
          (fun tail => ⟨tail.factor,tail.trials+1,answer.trialWork+tail.trialWork,
            reached.operations+4*reached.events.length+8+answer.controlWork+next.operations+tail.controlWork+12⟩)
            = some result := by
        simpa only [runResponding,asked,Option.bind,events,emitted_word,MachineBisectionStepProgram.output,closed,
          Bool.false_eq_true,ite_false,answered,answer,word] using found
      cases continued : runResponding width reply fuel next.state with
      | none => simp only [continued,Option.map_none,reduceCtorEq] at reduced
      | some tail =>
        have remaining := ih nextFits updated again hFit lFit nextHeap continued
        have decodeFee : answer.controlWork ≤ decodeBudget width := metered word wordFits
        simp only [continued,Option.map_some,Option.some.injEq] at reduced
        subst result
        change reached.operations+4*reached.events.length+8+
          answer.controlWork+next.operations+tail.controlWork+12 ≤ runBudget width heap (fuel+1)
        unfold runBudget at remaining ⊢
        rw [Nat.add_mul,Nat.one_mul]
        unfold roundBudget at remaining ⊢
        omega


theorem run_paid (width heap : ℕ) (accept : ℕ → Bool × ℕ) (fuel : ℕ)
    {prior : BitState 187} {upper lower : Bits} {result : Run} (fit : Fits prior)
    (represented : Endpoints (eraseState prior) upper lower) (ready : prior.pc = 140)
    (high : upper.length ≤ width) (low : lower.length ≤ width)
    (memory : prior.heap.length+fuel*roundGrowth width ≤ heap) (found : run width accept fuel prior = some result) :
    result.controlWork ≤ runBudget width heap fuel :=
  runResponding_paid width heap (numericReply accept) (fun _ within => decode_paid within)
    fuel fit represented ready high low memory found

private def heapBudget (width : ℕ) : ℕ := prepareFuel width+width*roundGrowth width

def searchBudget (width : ℕ) : ℕ :=
  decodeBudget width+RetainedBisectionWords.sizeWordsBudget width+8*(2*width+5)+
    AddressedBisectionPhaseBudget.allowance 0 (prepareFuel width) (4*width+2)+
    runBudget width (heapBudget width) width+12

set_option maxRecDepth 4096 in
theorem searchResponding_paid (reply : Bits → Reply) {hi width : ℕ} {result : Run}
    (positive : 0 < hi) (fit : hi.size ≤ width)
    (metered : ∀ word, word.length ≤ hi.size → (reply word).controlWork ≤ decodeBudget hi.size)
    (found : searchResponding reply hi = some result) :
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
  have formatted : prepare source (prepareFuel size.1) = some ready := prepared
  have heapRoom : ready.state.heap.length+size.1*roundGrowth size.1 ≤ heapBudget size.1 := by
    exact Nat.add_le_add_right firstHeap _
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
  have reduced : (runResponding size.1 reply size.1 ready.state).map
      (fun body => {body with controlWork :=
        upper.2+size.2+8*(source.length+1)+ready.operations+body.controlWork+12}) = some result := by
    change searchUpper reply upper.1 upper.2 = some result at found
    unfold searchUpper at found
    change (prepare source (prepareFuel size.1)).bind _ = some result at found
    rw [formatted,Option.bind] at found
    exact found
  cases reached : runResponding size.1 reply size.1 ready.state with
  | none => simp only [reached,Option.map_none,reduceCtorEq] at reduced
  | some body =>
    have replyFee (word : Bits) (within : word.length ≤ size.1) : (reply word).controlWork ≤ decodeBudget size.1 := by
      rw [gas]
      exact metered word (within.trans gas.le)
    have restFee := runResponding_paid size.1 (heapBudget size.1) reply replyFee
      size.1 fits represented atEntry high low heapRoom reached
    have work := (Nat.add_le_add firstFee restFee).trans compare
    simp only [reached,Option.map_some,Option.some.injEq] at reduced
    subst result
    change upper.2+size.2+8*(source.length+1)+ready.operations+body.controlWork+12 ≤ _
    unfold searchBudget
    omega

theorem search_paid (accept : ℕ → Bool × ℕ) {hi width : ℕ} {result : Run}
    (positive : 0 < hi) (fit : hi.size ≤ width) (found : search accept hi = some result) :
    result.controlWork ≤ searchBudget width :=
  searchResponding_paid (numericReply accept) positive fit (fun _ within => decode_paid within) found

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

set_option maxRecDepth 4096 in
theorem searchWords_value (reply : Bits → Reply) (accept : ℕ → Bool × ℕ)
    (fees : ℕ → ℕ → Prop) (zero : fees 0 0)
    (add : ∀ {a b x y}, fees a b → fees x y → fees (a+x) (b+y))
    {upper : Bits} (positive : 0 < value upper)
    (agrees : ∀ word, word.length ≤ (value upper).size →
      (reply word).accepted = (accept (value word)).1 ∧ fees (reply word).trialWork (accept (value word)).2) :
    let reference := bisectCounted accept ((value upper).log2+1) 1 (value upper)
    ∃ result, searchWords reply upper = some result ∧
      (result.factor,result.trials) = (reference.1,reference.2.1) ∧ fees result.trialWork reference.2.2 := by
  obtain ⟨prior,found,decision,ledger⟩ :=
    searchResponding_value reply accept fees zero add positive agrees
  have compared := searchWords_refines reply upper
  rw [found] at compared
  generalize observed : searchWords reply upper = out at compared
  cases compared with
  | some same =>
    refine ⟨_,rfl,?_,?_⟩
    · exact (congrArg (fun counts : ℕ × ℕ × ℕ => (counts.1,counts.2.1)) same.1).trans decision
    · have work := congrArg (fun counts : ℕ × ℕ × ℕ => counts.2.2) same.1
      dsimp only at work
      rw [work]
      exact ledger

def searchWordsBudget (width : ℕ) : ℕ := searchBudget width+MachineNaturalTrim.budget width

set_option maxRecDepth 4096 in
theorem searchWords_paid (reply : Bits → Reply) {upper : Bits} {width : ℕ} {result : Run}
    (positive : 0 < value upper) (fit : upper.length ≤ width)
    (metered : ∀ word, word.length ≤ (value upper).size → (reply word).controlWork ≤ decodeBudget (value upper).size)
    (found : searchWords reply upper = some result) :
    result.controlWork ≤ searchWordsBudget width := by
  have comparison := searchWords_refines reply upper
  rw [found] at comparison
  generalize checked : searchResponding reply (value upper) = prior at comparison
  cases comparison with
  | some same =>
    have capacity : (value upper).size ≤ width := (Nat.size_le.mpr (value_lt upper)).trans fit
    have paid := searchResponding_paid reply positive capacity metered checked
    have normalized := (MachineNaturalTrim.runWord_spec upper).2.trans (MachineNaturalTrim.budget_mono fit)
    exact same.2.trans (Nat.add_le_add paid normalized)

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
