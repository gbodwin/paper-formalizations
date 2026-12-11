import DirectedFlowCutGap.FramedBinaryOperands
import DirectedFlowCutGap.BinaryComparisonProgram
import DirectedFlowCutGap.AddressedWordOutput

/-! Compare two self-delimited words and emit the addressed program's
less-or-equal flag. High zero padding remains valid on either operand. -/
namespace DirectedFlowCutGap.MachineNaturalCompare

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open FramedBinaryOperands (input readerSteps)

def coreLabel (pc : Fin 48) : Fin 69 := ⟨pc.val,by omega⟩
def firstLabel (pc : Fin 10) : Fin 69 := ⟨48+pc.val,by omega⟩
def secondLabel (pc : Fin 10) : Fin 69 := ⟨58+pc.val,by omega⟩

def program : Program 69 := fun pc =>
  if pc.val = 46 then .emit .r3 68
  else if pc.val = 56 then .move .r0 .r3 (secondLabel 9)
  else if pc.val = 66 then .move .r1 .r3 (coreLabel 30)
  else if bound : pc.val < 48 then
    ReferenceProgramLabels.instruction coreLabel (BinaryComparisonProgram.program ⟨pc.val,bound⟩)
  else if bound : pc.val < 58 then
    ReferenceProgramLabels.instruction firstLabel (SelfDelimitedWordProgram.program ⟨pc.val-48,by omega⟩)
  else if bound : pc.val < 68 then
    ReferenceProgramLabels.instruction secondLabel (SelfDelimitedWordProgram.program ⟨pc.val-58,by omega⟩)
  else .halt

private theorem core_slots (pc : Fin 48) (running : BinaryComparisonProgram.program pc ≠ .halt) :
    program (coreLabel pc) = ReferenceProgramLabels.instruction coreLabel (BinaryComparisonProgram.program pc) := by
  by_cases finished : pc.val = 46
  · have equal : pc = 46 := Fin.ext finished
    subst pc
    exact (running rfl).elim
  · simp [program,coreLabel,finished,pc.isLt,show pc.val ≠ 56 by omega,show pc.val ≠ 66 by omega]

private theorem first_slots (pc : Fin 10) (running : SelfDelimitedWordProgram.program pc ≠ .halt) :
    program (firstLabel pc) = ReferenceProgramLabels.instruction firstLabel (SelfDelimitedWordProgram.program pc) := by
  fin_cases pc <;> simp_all [program,firstLabel,SelfDelimitedWordProgram.program]

private theorem second_slots (pc : Fin 10) (running : SelfDelimitedWordProgram.program pc ≠ .halt) :
    program (secondLabel pc) = ReferenceProgramLabels.instruction secondLabel (SelfDelimitedWordProgram.program pc) := by
  fin_cases pc <;> simp_all [program,secondLabel,SelfDelimitedWordProgram.program]

def initial (source : Bits) : BitState 69 := FramedBinaryOperands.initial firstLabel source

def steps (left right : Bits) : ℕ := readerSteps left right+((BinaryComparisonProgram.steps left right+3)+1)

theorem compute_bit (left right suffix : Bits) :
    ∃ charge out, Run program (steps left right) charge (initial (input left right++suffix))
      ((input left right).map Event.request++[.emit (lessEqual left right).1]) out ∧
    out.source = suffix ∧ out.stack = [] ∧ out.pc = 68 ∧ (attempt program out).result = none ∧
    charge+(attempt program out).operations ≤ completeBound 69 1 0 (steps left right) := by
  obtain ⟨heap,lhs,rhs,read,leftWord,rightWord,dense⟩ :=
    FramedBinaryOperands.read program firstLabel secondLabel (coreLabel 30) first_slots second_slots
      rfl rfl left right suffix
  let size := (3*left.length+2)+3*right.length+2
  let before := BinaryComparisonProgram.state heap size lhs rhs 0 rhs [] suffix 30
  obtain ⟨done,comparison,flag,_,_,_,_,_,stack,tape,atEnd,_,_,_⟩ :=
    BinaryComparisonProgram.compare_high before rfl dense leftWord rightWord rfl
  let prior := ReferenceProgramLabels.state coreLabel done
  have compared : NaturalRun program (BinaryComparisonProgram.steps left right+3)
      (FramedBinaryOperands.control heap size lhs rhs 0 rhs suffix (coreLabel 30)) [] prior := by
    simpa [prior,before,FramedBinaryOperands.control,BinaryComparisonProgram.state,ReferenceProgramLabels.state] using
      ReferenceProgramLabels.run coreLabel BinaryComparisonProgram.program program core_slots comparison
  let final := FramedBinaryOperands.control done.heap done.next done.registers.a done.registers.b
    done.registers.c done.registers.d done.source (68 : Fin 69)
  have there : prior.pc = coreLabel 46 := congrArg coreLabel atEnd
  have emit : tickNatural program prior = some ⟨final,[.emit (lessEqual left right).1],0⟩ := by
    unfold tickNatural
    rw [there,show program (coreLabel 46) = .emit .r3 68 from rfl]
    simp [final,prior,FramedBinaryOperands.control,ReferenceProgramLabels.state,stack,Registers.get,flag]
  have printed : NaturalRun program 1 prior [.emit (lessEqual left right).1] final :=
    NaturalRun.step emit (NaturalRun.done _)
  have whole : NaturalRun program (steps left right) (eraseState (initial (input left right++suffix)))
      ((input left right).map Event.request++[.emit (lessEqual left right).1]) final := by
    simpa only [steps,initial,List.nil_append] using
      ConcreteExpressionProgram.append_run read (ConcreteExpressionProgram.append_run compared printed)
  have stop : tickNatural program final = none := rfl
  have bounded : (initial (input left right++suffix)).Bounded 1 0 := by
    simp [initial,FramedBinaryOperands.initial,State.Bounded,State.records,Registers.All,Heap.Bounded]
  obtain ⟨charge,out,run,erased,halt,paid,source⟩ := terminating_simulation bounded whole stop
  have frames : out.stack = [] := by
    have mapped : (eraseState out).stack = [] := (congrArg State.stack erased).trans rfl
    simpa [eraseState,State.map] using mapped
  exact ⟨charge,out,run,source.trans tape,frames,congrArg State.pc erased,halt,paid⟩

def fuel (width : ℕ) : ℕ := 32*(width+1)

theorem steps_le (left right : Bits) : steps left right ≤ fuel (left.length+right.length) := by
  have core := BinaryComparisonProgram.steps_bound left right
  unfold steps readerSteps fuel
  omega

def observe (source : Bits) (gas : ℕ) : PhysicalCoverAccess.Read (Bits × Bits) :=
  AddressedWordOutput.observe program (initial source) 68 gas

def budget (width : ℕ) : ℕ := AddressedWordOutput.budget 69 (fuel width) (2*width+2) 1

theorem observe_spec (left right suffix : Bits) :
    let result := observe (input left right++suffix) (fuel (left.length+right.length))
    result.1 = some ([(lessEqual left right).1],suffix) ∧ result.2 ≤ budget (left.length+right.length) := by
  obtain ⟨_,_,run,source,_,atEnd,terminal,paid⟩ := compute_bit left right suffix
  have encoded : (input left right).length ≤ 2*(left.length+right.length)+2 := by
    simp only [input,List.length_append,SelfDelimitedWordProgram.encode_length]
    omega
  exact AddressedWordOutput.observe_spec (output := [(lessEqual left right).1])
    run terminal atEnd source paid (steps_le left right) encoded (by simp)

def runWords (left right : Bits) : Bool × ℕ :=
  let source := input left right
  let observed := observe (source++[]) (fuel (left.length+right.length))
  (observed.1.elim false (fun out => out.1.headD false),observed.2+8*(source.length+1))

def wordBudget (width : ℕ) : ℕ := budget width+8*(2*width+3)

theorem wordBudget_mono {small large : ℕ} (order : small ≤ large) : wordBudget small ≤ wordBudget large := by
  unfold wordBudget budget fuel AddressedWordOutput.budget
  gcongr

theorem runWords_spec (left right : Bits) :
    (runWords left right).1 = (lessEqual left right).1 ∧
      (runWords left right).2 ≤ wordBudget (left.length+right.length) := by
  obtain ⟨seen,paid⟩ := observe_spec left right []
  simp only [runWords,seen,Option.elim_some,List.headD_cons,true_and,wordBudget]
  refine Nat.add_le_add paid (Nat.mul_le_mul_left 8 ?_)
  simp only [input,List.length_append,SelfDelimitedWordProgram.encode_length]
  omega

end DirectedFlowCutGap.MachineNaturalCompare
