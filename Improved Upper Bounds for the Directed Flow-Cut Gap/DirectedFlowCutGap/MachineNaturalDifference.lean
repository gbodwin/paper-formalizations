import DirectedFlowCutGap.BinarySubtractionProgram
import DirectedFlowCutGap.FramedBinaryOperands
import DirectedFlowCutGap.AddressedWordOutput
import DirectedFlowCutGap.HeapWordEmit

/-! A complete addressed run for two literal words and their raw
difference. Under the nonnegative-difference condition the output
denotes ordinary natural subtraction. The earlier interval guard in
bisection supplies this condition. -/
namespace DirectedFlowCutGap.MachineNaturalDifference

open ImmutableReferenceSimulation ImmutableReferenceTerminal
open BinaryArithmetic BinaryDivision
open FramedBinaryOperands (readerSteps)

def coreLabel (pc : Fin 40) : Fin 65 := ⟨pc.val,by omega⟩
def firstLabel (pc : Fin 10) : Fin 65 := ⟨40+pc.val,by omega⟩
def secondLabel (pc : Fin 10) : Fin 65 := ⟨50+pc.val,by omega⟩
def emitLabel (pc : Fin 5) : Fin 65 := ⟨60+pc.val,by omega⟩

def program : Program 65 := fun pc =>
  if pc.val = 39 then .move .r0 .r3 (emitLabel 0)
  else if pc.val = 48 then .move .r0 .r3 (secondLabel 9)
  else if pc.val = 58 then .move .r1 .r3 (coreLabel (BinarySubtractionProgram.topEntry false))
  else if bound : pc.val < 40 then
    ReferenceProgramLabels.instruction coreLabel (BinarySubtractionProgram.program ⟨pc.val,bound⟩)
  else if bound : pc.val < 50 then
    ReferenceProgramLabels.instruction firstLabel (SelfDelimitedWordProgram.program ⟨pc.val-40,by omega⟩)
  else if bound : pc.val < 60 then
    ReferenceProgramLabels.instruction secondLabel (SelfDelimitedWordProgram.program ⟨pc.val-50,by omega⟩)
  else ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program ⟨pc.val-60,by omega⟩)

private theorem core_slots (pc : Fin 40) (running : BinarySubtractionProgram.program pc ≠ .halt) :
    program (coreLabel pc) = ReferenceProgramLabels.instruction coreLabel (BinarySubtractionProgram.program pc) := by
  by_cases stopped : pc.val = 39
  · have equal : pc = 39 := Fin.ext stopped
    subst pc
    exact (running rfl).elim
  · simp [program,coreLabel,stopped,pc.isLt,show pc.val ≠ 48 by omega,show pc.val ≠ 58 by omega]

private theorem first_slots (pc : Fin 10) (running : SelfDelimitedWordProgram.program pc ≠ .halt) :
    program (firstLabel pc) = ReferenceProgramLabels.instruction firstLabel (SelfDelimitedWordProgram.program pc) := by
  fin_cases pc <;> simp_all [program,firstLabel,SelfDelimitedWordProgram.program]

private theorem second_slots (pc : Fin 10) (running : SelfDelimitedWordProgram.program pc ≠ .halt) :
    program (secondLabel pc) = ReferenceProgramLabels.instruction secondLabel (SelfDelimitedWordProgram.program pc) := by
  fin_cases pc <;> simp_all [program,secondLabel,SelfDelimitedWordProgram.program]

private theorem emit_slots (pc : Fin 5) :
    program (emitLabel pc) = ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program pc) := by
  simp [program,emitLabel,show 60+pc.val ≠ 39 by omega,show 60+pc.val ≠ 48 by omega,
    show 60+pc.val ≠ 58 by omega, show ¬60+pc.val<40 by omega,show ¬60+pc.val<50 by omega,
    show ¬60+pc.val<60 by omega]

def input (left right : Bits) : Bits := FramedBinaryOperands.input left right

def initial (source : Bits) : BitState 65 := FramedBinaryOperands.initial firstLabel source

abbrev output (left right : Bits) : Bits := (subtractCore false left right).1

def steps (left right : Bits) : ℕ :=
  readerSteps left right+((BinarySubtractionProgram.steps left right+1)+(4*(output left right).length+1+1))

theorem output_value {left right : Bits} (enough : value right ≤ value left) :
    value (output left right) = value left-value right := by
  have sum := subtractCore_value false left right (by simpa using enough)
  change value (subtractCore false left right).1 = value left-value right
  simp only [Bool.toNat_false,add_zero] at sum
  omega

theorem compute_bit (left right suffix : Bits) :
    ∃ charge out, Run program (steps left right) charge (initial (input left right++suffix))
      ((input left right).map Event.request++(output left right).map Event.emit) out ∧
    out.source = suffix ∧ out.stack = [] ∧ out.pc = emitLabel 4 ∧ (attempt program out).result = none ∧
    charge+(attempt program out).operations ≤ completeBound 65 1 0 (steps left right) := by
  obtain ⟨heap,lhs,rhs,read,leftWord,rightWord,dense⟩ :=
    FramedBinaryOperands.read program firstLabel secondLabel (coreLabel (BinarySubtractionProgram.topEntry false))
      first_slots second_slots rfl rfl left right suffix
  let size := (3*left.length+2)+3*right.length+2
  let before := BinarySubtractionProgram.state heap size lhs rhs 0 rhs [] suffix (BinarySubtractionProgram.topEntry false)
  obtain ⟨done,core,result,tape,atEnd,frames,_,_⟩ :=
    BinarySubtractionProgram.subtract_high false before rfl dense leftWord rightWord rfl
  let prior := ReferenceProgramLabels.state coreLabel done
  have subtracted : NaturalRun program (BinarySubtractionProgram.steps left right+1)
      (FramedBinaryOperands.control heap size lhs rhs 0 rhs suffix (coreLabel (BinarySubtractionProgram.topEntry false))) [] prior := by
    simpa [prior,before,FramedBinaryOperands.control,BinarySubtractionProgram.state,ReferenceProgramLabels.state] using
      ReferenceProgramLabels.run coreLabel BinarySubtractionProgram.program program core_slots core
  obtain ⟨tail,last,printed,_⟩ := HeapWordEmit.emit result done.next done.registers.b done.registers.c
    done.registers.d [] done.source
  let middle := ReferenceProgramLabels.state emitLabel
    (HeapWordEmit.state done.heap done.next done.registers.d done.registers.b done.registers.c done.registers.d [] done.source 0)
  let final := ReferenceProgramLabels.state emitLabel
    (HeapWordEmit.state done.heap done.next tail done.registers.b last done.registers.d [] done.source 4)
  have emitRun : NaturalRun program (4*(output left right).length+1) middle
      ((output left right).map Event.emit) final :=
    ReferenceProgramLabels.run emitLabel HeapWordEmit.program program (fun pc _ => emit_slots pc) printed
  have there : prior.pc = coreLabel 39 := congrArg coreLabel atEnd
  have move : tickNatural program prior = some ⟨middle,[],0⟩ := by
    unfold tickNatural
    rw [there,show program (coreLabel 39) = .move .r0 .r3 (emitLabel 0) from rfl]
    cases fields : done.registers
    simp [prior,middle,ReferenceProgramLabels.state,HeapWordEmit.state,frames,fields,Registers.get,Registers.set]
  have whole : NaturalRun program (steps left right) (eraseState (initial (input left right++suffix)))
      ((input left right).map Event.request++(output left right).map Event.emit) final := by
    simpa only [steps,initial,input,List.nil_append] using
      ConcreteExpressionProgram.append_run read
        (ConcreteExpressionProgram.append_run subtracted (NaturalRun.step move emitRun))
  have stop : tickNatural program final = none := rfl
  have bounded : (initial (input left right++suffix)).Bounded 1 0 := by
    simp [initial,FramedBinaryOperands.initial,State.Bounded,State.records,Registers.All,Heap.Bounded]
  obtain ⟨charge,out,run,erased,halt,paid,source⟩ := terminating_simulation bounded whole stop
  have stack : out.stack = [] := by
    have mapped : (eraseState out).stack = [] := (congrArg State.stack erased).trans rfl
    simpa [eraseState,State.map] using mapped
  exact ⟨charge,out,run,source.trans tape,stack,congrArg State.pc erased,halt,paid⟩

def fuel (width : ℕ) : ℕ := 32*(width+1)

theorem steps_le (left right : Bits) : steps left right ≤ fuel (left.length+right.length) := by
  have subtraction := BinarySubtractionProgram.steps_bound left right
  have word := (subtractCore_bounds false left right).1
  unfold steps readerSteps fuel
  change (output left right).length = left.length at word
  omega

def observe (source : Bits) (gas : ℕ) : PhysicalCoverAccess.Read (Bits × Bits) :=
  AddressedWordOutput.observe program (initial source) (emitLabel 4) gas

def budget (width : ℕ) : ℕ := AddressedWordOutput.budget 65 (fuel width) (2*width+2) width

theorem observe_spec (left right suffix : Bits) :
    let result := observe (input left right++suffix) (fuel (left.length+right.length))
    result.1 = some (output left right,suffix) ∧ result.2 ≤ budget (left.length+right.length) := by
  obtain ⟨_,_,run,source,_,atEnd,terminal,paid⟩ := compute_bit left right suffix
  have encoded : (input left right).length ≤ 2*(left.length+right.length)+2 := by
    simp only [input,FramedBinaryOperands.input,List.length_append,SelfDelimitedWordProgram.encode_length]
    omega
  have outputFit : (output left right).length ≤ left.length+right.length :=
    ((subtractCore_bounds false left right).1).le.trans (Nat.le_add_right _ _)
  exact AddressedWordOutput.observe_spec run terminal atEnd source paid (steps_le left right) encoded outputFit

def runWords (left right : Bits) : Bits × ℕ :=
  let source := input left right
  let observed := observe (source++[]) (fuel (left.length+right.length))
  (observed.1.elim [] Prod.fst,observed.2+8*(source.length+1))

def wordBudget (width : ℕ) : ℕ := budget width+8*(2*width+3)

theorem wordBudget_mono {small large : ℕ} (order : small ≤ large) : wordBudget small ≤ wordBudget large := by
  unfold wordBudget budget fuel AddressedWordOutput.budget
  gcongr

theorem runWords_spec (left right : Bits) :
    (runWords left right).1 = output left right ∧
      (runWords left right).2 ≤ wordBudget (left.length+right.length) := by
  obtain ⟨seen,paid⟩ := observe_spec left right []
  simp only [runWords,seen,Option.elim_some,true_and,wordBudget]
  refine Nat.add_le_add paid (Nat.mul_le_mul_left 8 ?_)
  simp only [input,FramedBinaryOperands.input,List.length_append,SelfDelimitedWordProgram.encode_length]
  omega

end DirectedFlowCutGap.MachineNaturalDifference
