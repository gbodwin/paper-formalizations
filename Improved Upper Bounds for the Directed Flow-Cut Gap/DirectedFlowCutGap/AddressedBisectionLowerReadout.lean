import DirectedFlowCutGap.AddressedBisectionService

/-! Read the retained lower endpoint through real emitted instructions
at a closed interval or a separately exhausted query budget. -/
namespace DirectedFlowCutGap.AddressedBisectionLowerReadout

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open AddressedBisectionService (Endpoints)
open ReusableAddressedHeap (Fits)

def label (pc : Fin 5) : Fin 187 := ⟨132+pc.val,by omega⟩

def program : Program 187 := fun pc =>
  if pc.val = 146 then .move .r0 .r1 (label 0)
  else if inside : 132 ≤ pc.val ∧ pc.val < 137 then
    ReferenceProgramLabels.instruction label (HeapWordEmit.program ⟨pc.val-132,by omega⟩)
  else .halt

private theorem slots (pc : Fin 5) :
    program (label pc) = ReferenceProgramLabels.instruction label (HeapWordEmit.program pc) := by
  fin_cases pc <;> rfl

private abbrev control := @FramedBinaryOperands.control 187

private theorem read_high {heap : NaturalHeap} {next a b c d : ℕ} {word suffix : Bits}
    (lower : BoolList heap b word) :
    ∃ final, NaturalRun program (1+(4*word.length+1))
      (control heap next a b c d suffix 146) (word.map Event.emit) final ∧
      final.source = suffix ∧ final.pc = label 4 ∧ final.heap = heap := by
  obtain ⟨last,flag,emitted,_⟩ := HeapWordEmit.emit lower next b c d [] suffix
  let finished := ReferenceProgramLabels.state label (HeapWordEmit.state heap next last b flag d [] suffix 4)
  have begin : tickNatural program (control heap next a b c d suffix 146) =
      some ⟨control heap next b b c d suffix (label 0),[],0⟩ := rfl
  have output : NaturalRun program (4*word.length+1) (control heap next b b c d suffix (label 0))
      (word.map Event.emit) finished := by
    simpa [finished,FramedBinaryOperands.control,ReferenceProgramLabels.state,HeapWordEmit.state] using
      ReferenceProgramLabels.run label HeapWordEmit.program program (fun pc _ => slots pc) emitted
  refine ⟨finished,?_,rfl,rfl,rfl⟩
  simpa [Nat.add_comm] using NaturalRun.step begin output

def enter (prior : BitState 187) : BitState 187 := {prior with pc := 146}

private theorem enter_state (s : BitState 187) (stack : (eraseState s).stack = []) :
    eraseState (enter s) = control (eraseState s).heap (eraseState s).next
      (eraseState s).registers.a (eraseState s).registers.b (eraseState s).registers.c
      (eraseState s).registers.d s.source 146 := by
  change {eraseState s with pc := 146} = _
  cases original : eraseState s with
  | mk heap next registers frames pc source =>
    cases registers
    have tape : (eraseState s).source = s.source := rfl
    simp_all [FramedBinaryOperands.control]

set_option maxRecDepth 4096 in
theorem read_bit {prior : BitState 187} {upper lower : Bits}
    (fit : Fits prior) (represented : Endpoints (eraseState prior) upper lower) :
    ∃ pay out, Run program (1+(4*lower.length+1)) pay (enter prior) (lower.map Event.emit) out ∧
      out.source = prior.source ∧ out.pc = label 4 ∧ (eraseState out).heap = (eraseState prior).heap ∧
      (attempt program out).result = none ∧ pay+(attempt program out).operations ≤
        completeBound 187 prior.records prior.heap.length (1+(4*lower.length+1)) := by
  let s := eraseState prior
  obtain ⟨final,read,tape,atEnd,heap⟩ := read_high represented.low (a := s.registers.a) (d := s.registers.d)
    (c := s.registers.c) (next := s.next) (suffix := prior.source)
  rw [← enter_state prior represented.stack] at read
  have stopped : tickNatural program final = none := by
    unfold tickNatural
    rw [atEnd,show program (label 4) = .halt from rfl]
  have start : Fits (enter prior) := fit
  obtain ⟨pay,out,run,erased,terminal,fee,remaining⟩ := terminating_simulation start.2 read stopped
  exact ⟨pay,out,run,remaining.trans tape,(congrArg State.pc erased).trans atEnd,
    (congrArg State.heap erased).trans heap,terminal,fee⟩

def fuel (width : ℕ) : ℕ := 4*width+2

def read (prior : BitState 187) (gas : ℕ) : Option (AddressedExecutionReadback.Execution 187) :=
  AddressedExecutionReadback.execute program gas (enter prior)

theorem read_spec {prior : BitState 187} {upper lower : Bits} {width : ℕ}
    (fit : Fits prior) (represented : Endpoints (eraseState prior) upper lower) (length : lower.length ≤ width) :
    ∃ result, read prior (fuel width) = some result ∧ result.events = lower.map Event.emit ∧
      result.state.source = prior.source ∧ (eraseState result.state).heap = (eraseState prior).heap := by
  obtain ⟨_,_,run,tape,_,heap,terminal,_⟩ := read_bit fit represented
  have steps : 1+(4*lower.length+1) ≤ fuel width := by unfold fuel; omega
  exact ⟨_,AddressedExecutionReadback.execute_exact run terminal _ steps,rfl,tape,heap⟩

end DirectedFlowCutGap.AddressedBisectionLowerReadout
