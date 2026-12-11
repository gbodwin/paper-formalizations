import DirectedFlowCutGap.InputAdditionProgram
import DirectedFlowCutGap.HeapWordEmit
import DirectedFlowCutGap.ConcreteExpressionProgram
import DirectedFlowCutGap.AddressedWordOutput

/-! Read one literal word and emit its natural quotient by two. The
computation reuses the stored little-endian tail without copying it. -/
namespace DirectedFlowCutGap.MachineNaturalHalf

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead

def readLabel (pc : Fin 10) : Fin 17 := ⟨pc.val,by omega⟩
def emitLabel (pc : Fin 5) : Fin 17 := ⟨12+pc.val,by omega⟩

def program : Program 17 := fun pc =>
  if pc.val = 8 then .branch .r3 10 16 16 11
  else if pc.val = 10 then .move .r0 .r3 (emitLabel 0)
  else if pc.val = 11 then .field .r0 .r3 true (emitLabel 0)
  else if fits : pc.val < 10 then
    ReferenceProgramLabels.instruction readLabel (SelfDelimitedWordProgram.program ⟨pc.val,fits⟩)
  else if fits : 12 ≤ pc.val then
    ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program ⟨pc.val-12,by omega⟩)
  else .halt

private theorem read_slots (pc : Fin 10) (running : SelfDelimitedWordProgram.program pc ≠ .halt) :
    program (readLabel pc) = ReferenceProgramLabels.instruction readLabel (SelfDelimitedWordProgram.program pc) := by
  fin_cases pc <;> simp_all [program,readLabel,SelfDelimitedWordProgram.program]

private theorem emit_slots (pc : Fin 5) :
    program (emitLabel pc) = ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program pc) := by
  simp [program,emitLabel,show 12+pc.val≠8 by omega,show 12+pc.val≠10 by omega,
    show 12+pc.val≠11 by omega,show ¬12+pc.val<10 by omega]

def initial (source : Bits) : BitState 17 := ⟨[],[],⟨[],[],[],[]⟩,[],readLabel 9,source⟩

def steps (word : Bits) : ℕ := (6*word.length+5)+2+(4*word.tail.length+1)

private def control (heap : NaturalHeap) (next a b c d : ℕ) (source : Bits) (pc : Fin 17) : NaturalState 17 :=
  ⟨heap,next,⟨a,b,c,d⟩,[],pc,source⟩

private theorem selectTail {heap : NaturalHeap} {ptr : ℕ} {word : Bits}
    (represented : BoolList heap ptr word) (next : ℕ) (suffix : Bits) :
    ∃ answer, NaturalRun program 2 (control heap next 0 0 0 ptr suffix (readLabel 8)) []
        (control heap next answer 0 0 ptr suffix (emitLabel 0)) ∧ BoolList heap answer word.tail := by
  cases represented with
  | nil root =>
    have branch : tickNatural program (control heap next 0 0 0 ptr suffix (readLabel 8)) =
        some ⟨control heap next 0 0 0 ptr suffix 10,[],0⟩ := by
      simp [control,tickNatural,program,readLabel,Registers.get,tagBranch,root]
    have transfer : tickNatural program (control heap next 0 0 0 ptr suffix 10) =
        some ⟨control heap next ptr 0 0 ptr suffix (emitLabel 0),[],0⟩ := rfl
    exact ⟨ptr,NaturalRun.step branch (NaturalRun.step transfer (NaturalRun.done _)),.nil root⟩
  | @cons _ _ tail _ _ pair _ remains =>
    have branch : tickNatural program (control heap next 0 0 0 ptr suffix (readLabel 8)) =
        some ⟨control heap next 0 0 0 ptr suffix 11,[],0⟩ := by
      simp [control,tickNatural,program,readLabel,Registers.get,tagBranch,pair]
    have transfer : tickNatural program (control heap next 0 0 0 ptr suffix 11) =
        some ⟨control heap next tail 0 0 ptr suffix (emitLabel 0),[],0⟩ := by
      simp [control,tickNatural,program,Registers.get,Registers.set,pair]
    exact ⟨tail,NaturalRun.step branch (NaturalRun.step transfer (NaturalRun.done _)),remains⟩

theorem output_value (word : Bits) : value word.tail = value word/2 := by
  cases word with
  | nil => rfl
  | cons bit rest =>
    simp only [List.tail_cons,value]
    have h : bit.toNat ≤ 1 := by cases bit <;> decide
    omega

theorem steps_le (word : Bits) : steps word ≤ 10*word.length+8 := by
  have tail : word.tail.length ≤ word.length := by rw [List.length_tail]; omega
  unfold steps
  omega

theorem compute_bit (word suffix : Bits) :
    ∃ charge out, Run program (steps word) charge (initial (SelfDelimitedWordProgram.encode word++suffix))
      ((SelfDelimitedWordProgram.encode word).map Event.request++word.tail.map Event.emit) out ∧
    out.source = suffix ∧ out.stack = [] ∧ out.pc = emitLabel 4 ∧
    (attempt program out).result = none ∧
    charge+(attempt program out).operations ≤ completeBound 17 1 0 (steps word) := by
  obtain ⟨heap,ptr,_,read,represented⟩ := InputAdditionProgram.reader_high word suffix [] 0 0 0 0 0 rfl
  let bytes := 3*word.length+2
  have opened : NaturalRun program (6*word.length+5)
      (eraseState (initial (SelfDelimitedWordProgram.encode word++suffix)))
      ((SelfDelimitedWordProgram.encode word).map Event.request)
      (control heap bytes 0 0 0 ptr suffix (readLabel 8)) := by
    simpa [control,initial,ReferenceProgramLabels.state,SelfDelimitedWordProgram.state,bytes,eraseState,State.map,
      Registers.map,value] using ReferenceProgramLabels.run readLabel SelfDelimitedWordProgram.program program read_slots read
  obtain ⟨selected,middle,representation⟩ := selectTail represented bytes suffix
  obtain ⟨tail,last,wordOut,_⟩ := HeapWordEmit.emit representation bytes 0 0 ptr [] suffix
  let final := control heap bytes tail 0 last ptr suffix (emitLabel 4)
  have emitted : NaturalRun program (4*word.tail.length+1)
      (control heap bytes selected 0 0 ptr suffix (emitLabel 0)) (word.tail.map Event.emit) final := by
    simpa [control,final,HeapWordEmit.state,ReferenceProgramLabels.state] using
      ReferenceProgramLabels.run emitLabel HeapWordEmit.program program (fun pc _ => emit_slots pc) wordOut
  have ran : NaturalRun program (steps word) (eraseState (initial (SelfDelimitedWordProgram.encode word++suffix)))
      ((SelfDelimitedWordProgram.encode word).map Event.request++word.tail.map Event.emit) final := by
    simpa only [steps,Nat.add_assoc,List.nil_append] using
      ConcreteExpressionProgram.append_run opened (ConcreteExpressionProgram.append_run middle emitted)
  have stop : tickNatural program final = none := rfl
  have bounded : (initial (SelfDelimitedWordProgram.encode word++suffix)).Bounded 1 0 := by
    simp [initial,State.Bounded,State.records,Registers.All,Heap.Bounded]
  obtain ⟨charge,out,run,erased,halt,paid,source⟩ := terminating_simulation bounded ran stop
  have frames : out.stack = [] := by
    have mapped : (eraseState out).stack = [] := (congrArg State.stack erased).trans rfl
    simpa [eraseState,State.map] using mapped
  exact ⟨charge,out,run,source,frames,congrArg State.pc erased,halt,paid⟩

def fuel (width : ℕ) : ℕ := 10*width+8

def observe (source : Bits) (gas : ℕ) : PhysicalCoverAccess.Read (Bits × Bits) :=
  AddressedWordOutput.observe program (initial source) (emitLabel 4) gas

def observationBudget (width : ℕ) : ℕ :=
  AddressedWordOutput.budget 17 (fuel width) (2*width+1) width

theorem observe_spec (word suffix : Bits) :
    let result := observe (SelfDelimitedWordProgram.encode word++suffix) (fuel word.length)
    result.1 = some (word.tail,suffix) ∧ result.2 ≤ observationBudget word.length := by
  obtain ⟨_,_,run,source,_,atEnd,terminal,paid⟩ := compute_bit word suffix
  have encoded := (SelfDelimitedWordProgram.encode_length word).le
  have output : word.tail.length ≤ word.length := by rw [List.length_tail]; omega
  exact AddressedWordOutput.observe_spec run terminal atEnd source paid (steps_le word) encoded output

def runWord (word : Bits) : Bits × ℕ :=
  let source := SelfDelimitedWordProgram.encode word
  let seen := observe (source++[]) (fuel word.length)
  (seen.1.elim [] Prod.fst,seen.2+8*(source.length+1))

theorem runWord_spec (word : Bits) :
    (runWord word).1 = word.tail ∧ (runWord word).2 ≤ observationBudget word.length+8*(2*word.length+2) := by
  obtain ⟨ok,fee⟩ := observe_spec word []
  simp only [runWord,ok,Option.elim_some,SelfDelimitedWordProgram.encode_length,true_and]
  exact Nat.add_le_add fee (Nat.mul_le_mul_left 8 (by omega))

end DirectedFlowCutGap.MachineNaturalHalf
