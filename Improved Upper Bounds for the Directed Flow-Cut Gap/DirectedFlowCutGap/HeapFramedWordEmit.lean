import DirectedFlowCutGap.HeapWordEmit
import DirectedFlowCutGap.SelfDelimitedWordProgram

/-! Emit a stored word with the same framing accepted by the literal input
decoder. Two flag cells and their pair are allocated once for the whole word. -/
namespace DirectedFlowCutGap.HeapFramedWordEmit

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PackedBooleanConstructor

def program : Program 12 := fun pc => match pc.val with
  | 0 => .make .r2 (.flag true) 1
  | 1 => .make .r3 (.flag false) 2
  | 2 => .make .r3 (.pair .r2 .r3) 3
  | 3 => .branch .r0 9 11 11 4
  | 4 => .field .r2 .r3 false 5
  | 5 => .emit .r2 6
  | 6 => .field .r2 .r0 false 7
  | 7 => .emit .r2 8
  | 8 => .field .r0 .r0 true 3
  | 9 => .field .r2 .r3 true 10
  | 10 => .emit .r2 11
  | _ => .halt

def state (heap : NaturalHeap) (next a b c d : ℕ) (stack : List (Frame ℕ 12))
    (source : Bits) (pc : Fin 12) : NaturalState 12 :=
  ⟨heap,next,⟨a,b,c,d⟩,stack,pc,source⟩

def markers (next : ℕ) : NaturalHeap := [.flag true,.flag false,.pair next (next+1)]

private theorem emitLoop {heap : NaturalHeap} {a : ℕ} {word : Bits}
    (stored : BoolList heap a word) (next b c marker yes no : ℕ)
    (marks : heap[marker]? = some (.pair yes no))
    (isTrue : heap[yes]? = some (.flag true)) (isFalse : heap[no]? = some (.flag false))
    (stack : List (Frame ℕ 12)) (source : Bits) :
    ∃ tail, NaturalRun program (6*word.length+3) (state heap next a b c marker stack source 3)
      ((SelfDelimitedWordProgram.encode word).map Event.emit)
      (state heap next tail b no marker stack source 11) := by
  induction stored generalizing c with
  | @nil root link =>
    have branch : tickNatural program (state heap next root b c marker stack source 3) =
        some ⟨state heap next root b c marker stack source 9,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,tagBranch,link]
    have find : tickNatural program (state heap next root b c marker stack source 9) =
        some ⟨state heap next root b no marker stack source 10,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,Registers.set,marks]
    have finish : tickNatural program (state heap next root b no marker stack source 10) =
        some ⟨state heap next root b no marker stack source 11,[.emit false],0⟩ := by
      simp [tickNatural,program,state,Registers.get,isFalse]
    exact ⟨root,NaturalRun.step branch (.step find (.step finish (.done _)))⟩
  | @cons root flag tail bit bits link value tailStored ih =>
    obtain ⟨last,run⟩ := ih flag
    have branch : tickNatural program (state heap next root b c marker stack source 3) =
        some ⟨state heap next root b c marker stack source 4,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,tagBranch,link]
    have mark : tickNatural program (state heap next root b c marker stack source 4) =
        some ⟨state heap next root b yes marker stack source 5,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,Registers.set,marks]
    have emitMark : tickNatural program (state heap next root b yes marker stack source 5) =
        some ⟨state heap next root b yes marker stack source 6,[.emit true],0⟩ := by
      simp [tickNatural,program,state,Registers.get,isTrue]
    have find : tickNatural program (state heap next root b yes marker stack source 6) =
        some ⟨state heap next root b flag marker stack source 7,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,Registers.set,link]
    have output : tickNatural program (state heap next root b flag marker stack source 7) =
        some ⟨state heap next root b flag marker stack source 8,[.emit bit],0⟩ := by
      simp [tickNatural,program,state,Registers.get,value]
    have advance : tickNatural program (state heap next root b flag marker stack source 8) =
        some ⟨state heap next tail b flag marker stack source 3,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,Registers.set,link]
    refine ⟨last,?_⟩
    simpa only [SelfDelimitedWordProgram.encode,List.map_cons,List.length_cons,Nat.mul_succ,Nat.add_assoc,
      List.nil_append,List.cons_append]
      using NaturalRun.step branch (.step mark (.step emitMark (.step find (.step output (.step advance run)))))

/-- The emitted record is self-delimiting and retains every padded bit.
The caller can still use the other word pointer in register one. -/
theorem emit {heap : NaturalHeap} {a : ℕ} {word : Bits}
    (stored : BoolList heap a word) (next b c d : ℕ) (dense : next=heap.length)
    (stack : List (Frame ℕ 12)) (source : Bits) :
    ∃ tail, NaturalRun program (6*word.length+6) (state heap next a b c d stack source 0)
      ((SelfDelimitedWordProgram.encode word).map Event.emit)
      (state (heap++markers next) (next+3) tail b (next+1) (next+2) stack source 11) := by
  let marked := heap++markers next
  have ready : BoolList marked a word := boolList_extend stored (markers next)
  have yes : marked[next]? = some (.flag true) := by
    dsimp only [marked]
    rw [List.getElem?_append_right (by omega)]
    simp [markers,dense]
  have no : marked[next+1]? = some (.flag false) := by
    dsimp only [marked]
    rw [List.getElem?_append_right (by omega)]
    simp [markers,dense]
  have pair : marked[next+2]? = some (.pair next (next+1)) := by
    dsimp only [marked]
    rw [List.getElem?_append_right (by omega)]
    simp [markers,dense]
  have buildTrue : tickNatural program (state heap next a b c d stack source 0) =
      some ⟨state (heap++[.flag true]) (next+1) a b next d stack source 1,[],0⟩ := by
    simp [tickNatural,program,state,Registers.set,allocateNatural,Recipe.cell]
  have buildFalse : tickNatural program (state (heap++[.flag true]) (next+1) a b next d stack source 1) =
      some ⟨state (heap++[.flag true,.flag false]) (next+2) a b next (next+1) stack source 2,[],0⟩ := by
    simp [tickNatural,program,state,Registers.set,allocateNatural,Recipe.cell,List.append_assoc]
  have savePair : tickNatural program
      (state (heap++[.flag true,.flag false]) (next+2) a b next (next+1) stack source 2) =
      some ⟨state marked (next+3) a b next (next+2) stack source 3,[],0⟩ := by
    simp [tickNatural,program,state,Registers.get,Registers.set,allocateNatural,Recipe.cell,
      marked,markers,List.append_assoc]
  obtain ⟨tail,run⟩ := emitLoop ready (next+3) b next (next+2) next (next+1) pair yes no stack source
  exact ⟨tail,NaturalRun.step buildTrue (.step buildFalse (.step savePair run))⟩

end DirectedFlowCutGap.HeapFramedWordEmit
