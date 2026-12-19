import DirectedFlowCutGap.HeapPairEmit
import DirectedFlowCutGap.ReferenceProgramStack
import DirectedFlowCutGap.InputAdditionProgram

/-! The front end reads one self-delimited word per marked row. The
recursive call returns the list tail in register 3. -/
namespace DirectedFlowCutGap.FamilyInputProgram
open ImmutableReferenceSimulation BooleanTableRead BinaryArithmetic

def encode : List Bits → Bits
  | [] => [false]
  | a::rows => true::(SelfDelimitedWordProgram.encode a++encode rows)
def bits : List Bits → ℕ
  | [] => 0
  | a::rows => a.length+bits rows
def steps (rows : List Bits) : ℕ := 6*bits rows+13*rows.length+4
def cells (rows : List Bits) : ℕ := 3*bits rows+4*rows.length+2

def wordLabel (pc : Fin 10) : Fin 32 := ⟨pc.val+16,by omega⟩
def program : Program 32 := fun pc =>
  if pc.val=24 then .ret .r3
  else if h : 16 ≤ pc.val ∧ pc.val < 26 then
    ReferenceProgramLabels.instruction wordLabel
      (SelfDelimitedWordProgram.program ⟨pc.val-16,by omega⟩)
  else match pc.val with
  | 0 => .request .r2 1
  | 1 => .branch .r2 31 2 4 31
  | 2 => .make .r3 .nil 3
  | 3 => .ret .r3
  | 4 => .call 25 5 .r3
  | 5 => .move .r0 .r3 6
  | 6 => .call 0 9 .r3
  | 9 => .make .r3 (.pair .r0 .r3) 11
  | 11 => .ret .r3
  | 30 => .call 0 31 .r3
  | _ => .halt

def state (heap : NaturalHeap) (next a b c d : ℕ)
    (stack : List (Frame ℕ 32)) (source : Bits) (pc : Fin 32) : NaturalState 32 :=
  ⟨heap,next,⟨a,b,c,d⟩,stack,pc,source⟩

def initial (source : Bits) : BitState 32 := ⟨[],[],⟨[],[],[],[]⟩,[],30,source⟩

theorem word_slots (pc : Fin 10) (h : SelfDelimitedWordProgram.program pc ≠ .halt) :
    program (wordLabel pc)=ReferenceProgramLabels.instruction wordLabel
      (SelfDelimitedWordProgram.program pc) := by
  fin_cases pc <;> simp_all [program,wordLabel,SelfDelimitedWordProgram.program]

/-- The actual word reader is called with the table caller below its own
saved frames; the former word halt executes a real return. -/
theorem word_return (word suffix : Bits) (heap : NaturalHeap) (next a b c d : ℕ)
    (hn : next=heap.length) (saved : Registers ℕ) (pc : Fin 32)
    (stack : List (Frame ℕ 32)) :
    ∃ ext root, ext.length=3*word.length+2 ∧
      NaturalRun program (6*word.length+6)
        (state heap next a b c d (⟨pc,.r3,saved⟩::stack)
          (SelfDelimitedWordProgram.encode word++suffix) 25)
        ((SelfDelimitedWordProgram.encode word).map Event.request)
        (state (heap++ext) (next+3*word.length+2)
          saved.a saved.b saved.c root stack suffix pc) ∧ BoolList (heap++ext) root word := by
  obtain ⟨ext,root,len,run,rep⟩ := InputAdditionProgram.reader_high word suffix heap next a b c d hn
  have rel := ReferenceProgramLabels.run wordLabel SelfDelimitedWordProgram.program program word_slots run
  have extra := ReferenceProgramStack.run program (⟨pc,.r3,saved⟩::stack) rel
  have body : NaturalRun program (6*word.length+5)
      (state heap next a b c d (⟨pc,.r3,saved⟩::stack)
        (SelfDelimitedWordProgram.encode word++suffix) 25)
      ((SelfDelimitedWordProgram.encode word).map Event.request)
      (state (heap++ext) (next+3*word.length+2) a b c root
        (⟨pc,.r3,saved⟩::stack) suffix 24) := by
    simpa [ReferenceProgramLabels.state,ReferenceProgramLabels.frame,ReferenceProgramStack.state,
      wordLabel,SelfDelimitedWordProgram.state,state] using extra
  have ret : tickNatural program
      (state (heap++ext) (next+3*word.length+2) a b c root
        (⟨pc,.r3,saved⟩::stack) suffix 24)=
      some ⟨state (heap++ext) (next+3*word.length+2)
        saved.a saved.b saved.c root stack suffix pc,[],0⟩ := by
    simp [tickNatural,program,state,Registers.get,Registers.set]
  refine ⟨ext,root,len,?_,rep⟩
  simpa [Nat.add_assoc] using HeapPairEmit.run_append body (NaturalRun.step ret (.done _))


end DirectedFlowCutGap.FamilyInputProgram
