import DirectedFlowCutGap.InputAdditionProgram
import DirectedFlowCutGap.ConcreteExpressionProgram

/-! Read two literal words in an addressed program and enter its next
phase with both represented operands in the original order. -/
namespace DirectedFlowCutGap.FramedBinaryOperands

open ImmutableReferenceSimulation BooleanTableRead BinaryArithmetic PackedBooleanConstructor

def input (left right : Bits) : Bits :=
  SelfDelimitedWordProgram.encode left++SelfDelimitedWordProgram.encode right

def initial {slots : ℕ} (firstLabel : Fin 10 → Fin slots) (source : Bits) : BitState slots :=
  ⟨[],[],⟨[],[],[],[]⟩,[],firstLabel 9,source⟩

def control {slots : ℕ} (heap : NaturalHeap) (next a b c d : ℕ) (source : Bits) (pc : Fin slots) : NaturalState slots :=
  ⟨heap,next,⟨a,b,c,d⟩,[],pc,source⟩

def readerSteps (left right : Bits) : ℕ := (6*left.length+5)+1+(6*right.length+5)+1

theorem read {slots : ℕ} (program : Program slots) (firstLabel secondLabel : Fin 10 → Fin slots)
    (nextPhase : Fin slots)
    (first_slots : ∀ pc, SelfDelimitedWordProgram.program pc ≠ .halt →
      program (firstLabel pc) = ReferenceProgramLabels.instruction firstLabel (SelfDelimitedWordProgram.program pc))
    (second_slots : ∀ pc, SelfDelimitedWordProgram.program pc ≠ .halt →
      program (secondLabel pc) = ReferenceProgramLabels.instruction secondLabel (SelfDelimitedWordProgram.program pc))
    (openRight : program (firstLabel 8) = .move .r0 .r3 (secondLabel 9))
    (enterCore : program (secondLabel 8) = .move .r1 .r3 nextPhase)
    (left right suffix : Bits) :
    let size := (3*left.length+2)+3*right.length+2
    ∃ heap lhs rhs,
      NaturalRun program (readerSteps left right) (eraseState (initial firstLabel (input left right++suffix)))
        ((input left right).map Event.request) (control heap size lhs rhs 0 rhs suffix nextPhase) ∧
      BoolList heap lhs left ∧ BoolList heap rhs right ∧ size = heap.length := by
  dsimp only
  obtain ⟨lowerHeap,lhs,lowerSize,lower,lowerWord⟩ := InputAdditionProgram.reader_high
    left (SelfDelimitedWordProgram.encode right++suffix) [] 0 0 0 0 0 rfl
  let firstSize := 3*left.length+2
  obtain ⟨upperHeap,rhs,upperSize,upper,upperWord⟩ := InputAdditionProgram.reader_high
    right suffix lowerHeap firstSize lhs 0 0 lhs lowerSize.symm
  let totalSize := firstSize+3*right.length+2
  have lowerRead : NaturalRun program (6*left.length+5) (eraseState (initial firstLabel (input left right++suffix)))
      ((SelfDelimitedWordProgram.encode left).map Event.request)
      (control lowerHeap firstSize 0 0 0 lhs (SelfDelimitedWordProgram.encode right++suffix) (firstLabel 8)) := by
    simpa [control,initial,input,ReferenceProgramLabels.state,SelfDelimitedWordProgram.state,firstSize,
      eraseState,State.map,Registers.map,value,List.append_assoc] using
      ReferenceProgramLabels.run firstLabel SelfDelimitedWordProgram.program program first_slots lower
  have moveLeft : tickNatural program
      (control lowerHeap firstSize 0 0 0 lhs (SelfDelimitedWordProgram.encode right++suffix) (firstLabel 8)) =
      some ⟨control lowerHeap firstSize lhs 0 0 lhs (SelfDelimitedWordProgram.encode right++suffix) (secondLabel 9),[],0⟩ := by
    simp [tickNatural,control,openRight,Registers.get,Registers.set]
  have upperRead : NaturalRun program (6*right.length+5)
      (control lowerHeap firstSize lhs 0 0 lhs (SelfDelimitedWordProgram.encode right++suffix) (secondLabel 9))
      ((SelfDelimitedWordProgram.encode right).map Event.request)
      (control (lowerHeap++upperHeap) totalSize lhs 0 0 rhs suffix (secondLabel 8)) := by
    simpa [control,ReferenceProgramLabels.state,SelfDelimitedWordProgram.state,totalSize] using
      ReferenceProgramLabels.run secondLabel SelfDelimitedWordProgram.program program second_slots upper
  have moveRight : tickNatural program
      (control (lowerHeap++upperHeap) totalSize lhs 0 0 rhs suffix (secondLabel 8)) =
      some ⟨control (lowerHeap++upperHeap) totalSize lhs rhs 0 rhs suffix nextPhase,[],0⟩ := by
    simp [tickNatural,control,enterCore,Registers.get,Registers.set]
  have realLeft : BoolList (lowerHeap++upperHeap) lhs left := boolList_extend (by simpa using lowerWord) _
  refine ⟨lowerHeap++upperHeap,lhs,rhs,?_,realLeft,upperWord,?_⟩
  · have result := ConcreteExpressionProgram.append_run lowerRead (NaturalRun.step moveLeft
      (ConcreteExpressionProgram.append_run upperRead (NaturalRun.step moveRight (NaturalRun.done _))))
    simpa [readerSteps,input,totalSize,firstSize,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using result
  · simp [List.length_append,lowerSize,upperSize]; omega

end DirectedFlowCutGap.FramedBinaryOperands
