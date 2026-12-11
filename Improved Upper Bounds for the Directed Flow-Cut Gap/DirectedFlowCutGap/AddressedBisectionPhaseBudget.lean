import DirectedFlowCutGap.AddressedBisectionLowerReadout

/-! Bound each actual interpreter phase by the current retained heap
extent and an explicit width budget. -/
namespace DirectedFlowCutGap.AddressedBisectionPhaseBudget

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open AddressedBisectionService (Endpoints prepare prepareFuel query queryFuel resume resumeFuel)
open ReusableAddressedHeap (Fits)
open AddressedExecutionReadback (Execution execute execute_exact)

def allowance (heap gas events : ℕ) : ℕ :=
  completeBound 187 (heap+1) heap gas+4*events+8*(gas+1)

private theorem observed_paid {p : Program 187} {before out : BitState 187} {t q gas heap eventsCap : ℕ}
    {events : List Event} {seen : Execution 187}
    (run : Run p t q before events out) (stop : (attempt p out).result = none)
    (paid : q+(attempt p out).operations ≤ completeBound 187 before.records before.heap.length t)
    (enough : t ≤ gas) (capacity : events.length ≤ eventsCap)
    (records : before.records ≤ heap+1) (memory : before.heap.length ≤ heap)
    (actual : execute p gas before = some seen) : seen.operations ≤ allowance heap gas eventsCap := by
  rw [execute_exact run stop gas enough,Option.some.injEq] at actual
  subst seen
  have machine : completeBound 187 before.records before.heap.length t ≤ completeBound 187 (heap+1) heap gas := by
    unfold completeBound runBound stepBound
    gcongr
  unfold allowance
  exact Nat.add_le_add
    (Nat.add_le_add (paid.trans machine) (Nat.mul_le_mul_left 4 capacity))
    (Nat.mul_le_mul_left 8 (Nat.add_le_add_right enough 1))

private theorem records_le {state : BitState 187} {upper lower : Bits} {heap : ℕ}
    (represented : Endpoints (eraseState state) upper lower) (memory : state.heap.length ≤ heap) :
    state.records ≤ heap+1 := by
  have noFrames := represented.stack
  simp only [eraseState,State.map,List.map_eq_nil_iff] at noFrames
  simp only [State.records,noFrames,List.length_nil,add_zero]
  exact Nat.add_le_add_right memory 1

theorem prepare_paid {upper lower suffix : Bits} {width : ℕ} {seen : Execution 187}
    (high : upper.length ≤ width) (low : lower.length ≤ width)
    (actual : prepare (FramedBinaryOperands.input upper lower++suffix) (prepareFuel width) = some seen) :
    seen.operations ≤ allowance 0 (prepareFuel width) (4*width+2) ∧ seen.state.heap.length ≤ prepareFuel width := by
  obtain ⟨_,out,run,_,_,_,_,terminal,paid⟩ := AddressedBisectionService.prepare_bit upper lower suffix
  have time := AddressedBisectionService.prepare_steps_le high low
  have framed : ((FramedBinaryOperands.input upper lower).map Event.request).length ≤ 4*width+2 := by
    simp only [FramedBinaryOperands.input,List.length_map,List.length_append,SelfDelimitedWordProgram.encode_length]
    omega
  have fee := observed_paid run terminal paid time framed (Nat.le_refl 1) (Nat.le_refl 0) actual
  change execute AddressedBisectionService.resumeProgram _ _ = some seen at actual
  rw [execute_exact run terminal _ time,Option.some.injEq] at actual
  subst seen
  have initial : (AddressedBisectionService.initial (FramedBinaryOperands.input upper lower++suffix)).Bounded 1 0 := by
    simp [AddressedBisectionService.initial,FramedBinaryOperands.initial,State.Bounded,State.records,Registers.All,Heap.Bounded]
  have allocation := (run.controlled initial).1.1
  unfold State.records at allocation
  have grew : out.heap.length ≤ prepareFuel width := by omega
  exact ⟨fee,grew⟩

theorem query_paid {prior : BitState 187} {upper lower : Bits} {width heap : ℕ} {seen : Execution 187}
    (fit : Fits prior) (represented : Endpoints (eraseState prior) upper lower) (atEntry : prior.pc = 140)
    (high : upper.length ≤ width) (low : lower.length ≤ width) (memory : prior.heap.length ≤ heap)
    (actual : query prior (queryFuel width) = some seen) :
    seen.operations ≤ allowance heap (queryFuel width) (2*width+2) ∧
      seen.state.heap.length ≤ prior.heap.length+(6*width+6) := by
  obtain ⟨_,out,run,_,_,_,terminal,paid,⟨extra,extended,count⟩,_⟩ :=
    AddressedBisectionService.query_bit fit represented atEntry
  have time := AddressedBisectionService.query_steps_le high low
  have events : ((MachineBisectionStepProgram.output upper lower).map Event.emit).length ≤ 2*width+2 := by
    rw [List.length_map]
    have output := MachineBisectionStepProgram.output_length upper lower
    omega
  have fee := observed_paid run terminal paid time events (records_le represented memory) memory actual
  change execute AddressedBisectionService.queryProgram _ prior = some seen at actual
  rw [execute_exact run terminal _ time,Option.some.injEq] at actual
  subst seen
  have extent := congrArg List.length extended
  simp only [eraseState,State.map,List.length_map,List.length_append] at extent
  have comparison := BinaryComparisonProgram.cells_bound upper lower
  have addition := BinaryAdditionProgram.cells_bound false upper lower
  have grew : out.heap.length ≤ prior.heap.length+(6*width+6) := by omega
  exact ⟨fee,grew⟩

theorem resume_paid {prior : BitState 187} {upper lower word : Bits} {width heap : ℕ} {seen : Execution 187}
    (fit : Fits prior) (represented : Endpoints (eraseState prior) upper lower) (waiting : prior.pc = 144)
    (middle : BoolList (eraseState prior).heap (eraseState prior).registers.c word)
    (wordFits : word.length ≤ width) (memory : prior.heap.length ≤ heap) (accept : Bool)
    (actual : resume prior accept (resumeFuel width) = some seen) :
    seen.operations ≤ allowance heap (resumeFuel width) 1 ∧
      seen.state.heap.length ≤ prior.heap.length+(2*width+4) := by
  obtain ⟨_,out,run,_,_,_,_,terminal,paid,⟨extra,extended,count⟩⟩ :=
    AddressedBisectionService.resume_bit fit represented waiting middle accept
  have time := AddressedBisectionService.resume_steps_le wordFits accept
  have records : (AddressedBisectionService.supply prior accept).records ≤ heap+1 := records_le (state := prior) represented memory
  have fee := observed_paid run terminal paid time (Nat.le_refl 1) records memory actual
  change execute AddressedBisectionService.resumeProgram _ _ = some seen at actual
  rw [execute_exact run terminal _ time,Option.some.injEq] at actual
  subst seen
  have extent := congrArg List.length extended
  simp only [eraseState,State.map,List.length_map,List.length_append] at extent
  have increment := BinaryIncrementProgram.cells_bound word
  have grew : out.heap.length ≤ prior.heap.length+(2*width+4) := by
    cases accept <;> simp only [Bool.false_eq_true,ite_false,ite_true] at count <;> omega
  exact ⟨fee,grew⟩

theorem final_paid {prior : BitState 187} {upper lower : Bits} {width heap : ℕ} {seen : Execution 187}
    (fit : Fits prior) (represented : Endpoints (eraseState prior) upper lower)
    (fits : lower.length ≤ width) (memory : prior.heap.length ≤ heap)
    (actual : AddressedBisectionLowerReadout.read prior (AddressedBisectionLowerReadout.fuel width) = some seen) :
    seen.operations ≤ allowance heap (AddressedBisectionLowerReadout.fuel width) width := by
  obtain ⟨_,_,run,_,_,_,terminal,paid⟩ := AddressedBisectionLowerReadout.read_bit fit represented
  have time : 1+(4*lower.length+1) ≤ AddressedBisectionLowerReadout.fuel width := by
    unfold AddressedBisectionLowerReadout.fuel
    omega
  have events : (lower.map Event.emit).length ≤ width := by simpa only [List.length_map] using fits
  have records : (AddressedBisectionLowerReadout.enter prior).records ≤ heap+1 := records_le (state := prior) represented memory
  exact observed_paid run terminal paid time events records memory actual

end DirectedFlowCutGap.AddressedBisectionPhaseBudget
