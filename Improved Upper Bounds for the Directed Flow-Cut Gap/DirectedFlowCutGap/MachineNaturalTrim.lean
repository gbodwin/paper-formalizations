import DirectedFlowCutGap.BinaryTrimProgram
import DirectedFlowCutGap.InputAdditionProgram
import DirectedFlowCutGap.HeapWordEmit
import DirectedFlowCutGap.ConcreteExpressionProgram
import DirectedFlowCutGap.AddressedWordOutput

/-! Read one self-delimited word, remove its most-significant padding in
the addressed heap, and emit the canonical word and preserve the suffix. -/
namespace DirectedFlowCutGap.MachineNaturalTrim

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead

def readLabel (pc : Fin 10) : Fin 28 := ⟨pc.val,by omega⟩
def trimLabel (pc : Fin 13) : Fin 28 := ⟨10+pc.val,by omega⟩
def emitLabel (pc : Fin 5) : Fin 28 := ⟨23+pc.val,by omega⟩

def program : Program 28 := fun pc =>
  if pc.val = 8 then .move .r0 .r3 (trimLabel 11)
  else if pc.val = 22 then .move .r0 .r3 (emitLabel 0)
  else if fits : pc.val < 10 then
    ReferenceProgramLabels.instruction readLabel (SelfDelimitedWordProgram.program ⟨pc.val,fits⟩)
  else if fits : pc.val < 23 then
    ReferenceProgramLabels.instruction trimLabel (BinaryTrimProgram.program ⟨pc.val-10,by omega⟩)
  else
    ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program ⟨pc.val-23,by omega⟩)

private theorem read_slots (pc : Fin 10) (running : SelfDelimitedWordProgram.program pc ≠ .halt) :
    program (readLabel pc) = ReferenceProgramLabels.instruction readLabel (SelfDelimitedWordProgram.program pc) := by
  fin_cases pc <;> simp_all [program,readLabel,SelfDelimitedWordProgram.program]

private theorem trim_slots (pc : Fin 13) (running : BinaryTrimProgram.program pc ≠ .halt) :
    program (trimLabel pc) = ReferenceProgramLabels.instruction trimLabel (BinaryTrimProgram.program pc) := by
  fin_cases pc <;> simp_all [program,trimLabel,BinaryTrimProgram.program]

private theorem emit_slots (pc : Fin 5) :
    program (emitLabel pc) = ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program pc) := by
  simp [program,emitLabel,show 23+pc.val≠8 by omega,show 23+pc.val≠22 by omega,
    show ¬23+pc.val<10 by omega,show ¬23+pc.val<23 by omega]

def initial (source : Bits) : BitState 28 := ⟨[],[],⟨[],[],[],[]⟩,[],readLabel 9,source⟩

def steps (word : Bits) : ℕ :=
  (6*word.length+5)+1+(1+BinaryTrimProgram.steps word)+1+(4*(trim word).1.length+1)

private def control (heap : NaturalHeap) (next a b c d : ℕ) (source : Bits) (pc : Fin 28) : NaturalState 28 :=
  ⟨heap,next,⟨a,b,c,d⟩,[],pc,source⟩

theorem compute_bit (word suffix : Bits) :
    ∃ charge out, Run program (steps word) charge (initial (SelfDelimitedWordProgram.encode word++suffix))
      ((SelfDelimitedWordProgram.encode word).map Event.request++(trim word).1.map Event.emit) out ∧
    out.source = suffix ∧ out.stack = [] ∧ out.pc = emitLabel 4 ∧
    (attempt program out).result = none ∧
    charge+(attempt program out).operations ≤ completeBound 28 1 0 (steps word) := by
  obtain ⟨readCells,ptr,extent,read,represented⟩ := InputAdditionProgram.reader_high word suffix [] 0 0 0 0 0 rfl
  let bytes := 3*word.length+2
  have first : NaturalRun program (6*word.length+5)
      (eraseState (initial (SelfDelimitedWordProgram.encode word++suffix)))
      ((SelfDelimitedWordProgram.encode word).map Event.request)
      (control readCells bytes 0 0 0 ptr suffix (readLabel 8)) := by
    simpa [control,initial,ReferenceProgramLabels.state,SelfDelimitedWordProgram.state,bytes,eraseState,State.map,
      Registers.map,value] using ReferenceProgramLabels.run readLabel SelfDelimitedWordProgram.program program read_slots read
  let begin := BinaryTrimProgram.state readCells bytes ptr 0 0 ptr [] suffix 11
  have allocated : begin.next = begin.heap.length := by
    simpa only [begin,bytes,BinaryTrimProgram.state,List.nil_append] using extent.symm
  have input : BoolList begin.heap begin.registers.a word := represented
  obtain ⟨added,root,_,trimmed,current⟩ := BinaryTrimProgram.trim_high begin rfl allocated input rfl
  have moveIntoTrim : tickNatural program (control readCells bytes 0 0 0 ptr suffix (readLabel 8)) =
      some ⟨control readCells bytes ptr 0 0 ptr suffix (trimLabel 11),[],0⟩ := rfl
  have middle : NaturalRun program (1+BinaryTrimProgram.steps word)
      (control readCells bytes ptr 0 0 ptr suffix (trimLabel 11)) []
      (control (readCells++added) (bytes+added.length) ptr 0 0 root suffix (trimLabel 12)) := by
    simpa only [control,begin,BinaryTrimProgram.state,ReferenceProgramLabels.state,List.map_nil] using
      ReferenceProgramLabels.run trimLabel BinaryTrimProgram.program program trim_slots trimmed
  have moveIntoEmit : tickNatural program (control (readCells++added) (bytes+added.length) ptr 0 0 root suffix (trimLabel 12)) =
      some ⟨control (readCells++added) (bytes+added.length) root 0 0 root suffix (emitLabel 0),[],0⟩ := rfl
  have output : BoolList (readCells++added) root (trim word).1 := current
  obtain ⟨tail,last,emitted,_⟩ := HeapWordEmit.emit output (bytes+added.length) 0 0 root [] suffix
  let final := control (readCells++added) (bytes+added.length) tail 0 last root suffix (emitLabel 4)
  have lastPhase : NaturalRun program (4*(trim word).1.length+1)
      (control (readCells++added) (bytes+added.length) root 0 0 root suffix (emitLabel 0))
      ((trim word).1.map Event.emit) final := by
    simpa only [control,final,HeapWordEmit.state,ReferenceProgramLabels.state,List.map_nil] using
      ReferenceProgramLabels.run emitLabel HeapWordEmit.program program (fun pc _ => emit_slots pc) emitted
  have joined := ConcreteExpressionProgram.append_run first
    (ConcreteExpressionProgram.append_run (NaturalRun.step moveIntoTrim middle) (NaturalRun.step moveIntoEmit lastPhase))
  have ran : NaturalRun program (steps word) (eraseState (initial (SelfDelimitedWordProgram.encode word++suffix)))
      ((SelfDelimitedWordProgram.encode word).map Event.request++(trim word).1.map Event.emit) final := by
    convert joined using 1 <;> simp only [steps,List.nil_append]
    omega
  have stop : tickNatural program final = none := rfl
  have bounded : (initial (SelfDelimitedWordProgram.encode word++suffix)).Bounded 1 0 := by
    simp [initial,State.Bounded,State.records,Registers.All,Heap.Bounded]
  obtain ⟨charge,out,run,erased,halt,paid,source⟩ := terminating_simulation bounded ran stop
  have frames : out.stack = [] := by
    have mapped : (eraseState out).stack = [] := (congrArg State.stack erased).trans rfl
    simpa [eraseState,State.map] using mapped
  exact ⟨charge,out,run,source,frames,congrArg State.pc erased,halt,paid⟩

def fuel (width : ℕ) : ℕ := 18*width+12

theorem steps_le (word : Bits) : steps word ≤ fuel word.length := by
  have retained := (trim_spec word).2.2.1
  have trimming := BinaryTrimProgram.steps_bound word
  unfold steps fuel
  omega

def observe (source : Bits) (gas : ℕ) : PhysicalCoverAccess.Read (Bits × Bits) :=
  AddressedWordOutput.observe program (initial source) (emitLabel 4) gas

def observationBudget (width : ℕ) : ℕ :=
  AddressedWordOutput.budget 28 (fuel width) (2*width+1) width

theorem observe_spec (word suffix : Bits) :
    let result := observe (SelfDelimitedWordProgram.encode word++suffix) (fuel word.length)
    result.1 = some ((trim word).1,suffix) ∧ result.2 ≤ observationBudget word.length := by
  obtain ⟨_,_,run,source,_,atEnd,terminal,paid⟩ := compute_bit word suffix
  exact AddressedWordOutput.observe_spec run terminal atEnd source paid (steps_le word)
    (SelfDelimitedWordProgram.encode_length word).le (trim_spec word).2.2.1

def runWord (word : Bits) : Bits × ℕ :=
  let source := SelfDelimitedWordProgram.encode word
  let result := observe (source++[]) (fuel word.length)
  (result.1.elim [] Prod.fst,result.2+8*(source.length+1))

def budget (width : ℕ) : ℕ := observationBudget width+8*(2*width+2)

theorem budget_mono {small large : ℕ} (fits : small ≤ large) : budget small ≤ budget large := by
  unfold budget observationBudget AddressedWordOutput.budget fuel
  gcongr

theorem budget_polynomial (width : ℕ) : budget width ≤ 10^8*(width+1)^3 := by
  unfold budget observationBudget AddressedWordOutput.budget fuel
  ring_nf
  gcongr <;> omega

theorem runWord_spec (word : Bits) :
    (runWord word).1 = (trim word).1 ∧ (runWord word).2 ≤ budget word.length := by
  obtain ⟨ok,paid⟩ := observe_spec word []
  simp only [runWord,ok,Option.elim_some,SelfDelimitedWordProgram.encode_length,budget,true_and]
  exact Nat.add_le_add paid (Nat.mul_le_mul_left 8 (by omega))

end DirectedFlowCutGap.MachineNaturalTrim
