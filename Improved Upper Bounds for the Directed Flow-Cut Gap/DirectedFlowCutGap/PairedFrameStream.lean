import DirectedFlowCutGap.PairedFrameMachine
import DirectedFlowCutGap.FamilyInputTrace
import DirectedFlowCutGap.AddressedWordOutput

/-! Load the result fields on an empty heap, then emit the exact frame.
The unread tape is the physical source suffix and is never copied. -/
namespace DirectedFlowCutGap.PairedFrameStream
open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open FamilyInputProgram (encode steps cells bits)
open PairedFrameMachine (frame)
open HeapPairEmit (run_append)
open PathCostMaterialization (WordList)

def reader (pc : Fin 32) : Fin 57 := ⟨pc.val,by omega⟩
def writer (pc : Fin 25) : Fin 57 := ⟨32+pc.val,by omega⟩

def program : Program 57 := fun pc =>
  if h : pc.val < 31 then
    ReferenceProgramLabels.instruction reader (FamilyInputProgram.program ⟨pc.val,by omega⟩)
  else if pc.val = 31 then .move .r1 .r3 32
  else ReferenceProgramLabels.instruction writer (PairedFrameMachine.program ⟨pc.val-32,by omega⟩)

theorem reader_slots (pc : Fin 32) (live : FamilyInputProgram.program pc ≠ .halt) :
    program (reader pc) = ReferenceProgramLabels.instruction reader (FamilyInputProgram.program pc) := by
  have ne : pc.val ≠ 31 := fun eq => live (by rw [show pc = 31 from Fin.ext eq]; rfl)
  rw [program,dite_eq_left (show (reader pc).val < 31 by unfold reader; dsimp; omega)]
  rfl

theorem writer_slots (pc : Fin 25) (_live : PairedFrameMachine.program pc ≠ .halt) :
    program (writer pc) = ReferenceProgramLabels.instruction writer (PairedFrameMachine.program pc) := by
  have lo : ¬ 32+pc.val < 31 := by omega
  have ne : 32+pc.val ≠ 31 := by omega
  simp [program,writer,lo,ne]

def initial (src : Bits) : BitState 57 := ⟨[],[],⟨[],[],[],[]⟩,[],30,src⟩

theorem bounded (src : Bits) : (initial src).Bounded 1 0 := by
  simp [initial,State.Bounded,State.records,Registers.All,Heap.Bounded]

theorem load (rows : List Bits) (src : Bits) :
    ∃ h root, WordList h root rows ∧ h.length = cells rows ∧
      NaturalRun program (steps rows+2) (eraseState (initial (encode rows++src)))
        ((encode rows).map Event.request)
        (ReferenceProgramLabels.state writer (PairedFrameMachine.st h src 0 root 0 root 0)) := by
  obtain ⟨ext,root,len,body,rep⟩ :=
    FamilyInputTrace.read_return rows src [] 0 0 0 0 0 rfl ⟨0,0,0,0⟩ 31 []
  let source := encode rows++src
  have start : tickNatural FamilyInputProgram.program (eraseState (FamilyInputProgram.initial source)) =
      some ⟨FamilyInputProgram.state [] 0 0 0 0 0 [⟨31,.r3,⟨0,0,0,0⟩⟩] source 0,[],0⟩ := by
    simp [tickNatural,FamilyInputProgram.program,FamilyInputProgram.initial,eraseState,State.map,
      FamilyInputProgram.state,value,Registers.map]
  have core := ReferenceProgramLabels.run reader FamilyInputProgram.program program reader_slots
    (NaturalRun.step start body)
  let middle : NaturalState 57 := ⟨ext,ext.length,⟨0,0,0,root⟩,[],31,src⟩
  have input : NaturalRun program (steps rows+1) (eraseState (initial source))
      ((encode rows).map Event.request) middle := by
    simpa [ReferenceProgramLabels.state,FamilyInputProgram.initial,initial,FamilyInputProgram.state,
      middle,reader,len,eraseState,State.map,Registers.map] using core
  have mv : tickNatural program middle =
      some ⟨ReferenceProgramLabels.state writer (PairedFrameMachine.st ext src 0 root 0 root 0),[],0⟩ := rfl
  exact ⟨ext,root,by simpa using rep,len,by simpa using run_append input (.step mv (.done _))⟩

def ticks (dim tag : Bits) (xs : List Bits) :=
  steps (dim :: tag :: xs) + 2 + PairedFrameMachine.steps dim tag xs

theorem terminal (dim tag : Bits) (xs : List Bits) (tape : Bits) :
    let src := encode (dim :: tag :: xs)
    let t := ticks dim tag xs
    ∃ q out, Run program t q (initial (src++tape))
        (src.map Event.request ++ (frame dim tag xs).map Event.emit) out ∧
      (attempt program out).result = none ∧ out.pc = 44 ∧ out.source = tape ∧
      q + (attempt program out).operations ≤ completeBound 57 1 0 t := by
  obtain ⟨h,root,table,_,front⟩ := load (dim :: tag :: xs) tape
  obtain ⟨final,run,_,src,_,_,pc⟩ := PairedFrameMachine.trace table 0 0 root tape
  have emit := ReferenceProgramLabels.run writer PairedFrameMachine.program program writer_slots run
  have stop : tickNatural program (ReferenceProgramLabels.state writer final) = none := by
    simp [tickNatural,ReferenceProgramLabels.state,pc,writer,program,PairedFrameMachine.program,
      ReferenceProgramLabels.instruction]
  obtain ⟨q,out,actual,eq,halt,paid,suffix⟩ :=
    terminating_simulation (bounded _) (run_append front emit) stop
  have endpc : out.pc = 44 := by
    change (eraseState out).pc = 44
    rw [eq]
    change writer final.pc = 44
    rw [pc]
    rfl
  exact ⟨q,out,actual,halt,endpc,suffix.trans src,paid⟩

theorem size (rows : List Bits) : (encode rows).length = 2*bits rows+2*rows.length+1 := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [encode,bits,List.length_cons,List.length_append,SelfDelimitedWordProgram.encode_length,ih]
    omega

theorem output_size (rows : List Bits) : (PairedFrameMachine.body rows).length =
    2*bits rows + rows.length := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [PairedFrameMachine.body,List.flatMap_cons,List.length_cons,List.length_append,
      SelfDelimitedWordProgram.encode_length,bits] at *
    omega

theorem shorter (dim tag : Bits) (xs : List Bits) :
    (frame dim tag xs).length ≤ (encode (dim::tag::xs)).length := by
  simp only [frame,List.length_append,SelfDelimitedWordProgram.encode_length,output_size,size,
    bits,List.length_cons]
  omega

def gas {R : Type*} [Semiring R] (n : R) := 14*n+9

theorem enough (dim tag : Bits) (xs : List Bits) :
    ticks dim tag xs ≤ gas (encode (dim::tag::xs)).length := by
  have o := (PairedFrameMachine.step_bound dim tag xs).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 7 (shorter dim tag xs)) 7)
  rw [size] at o
  rw [ticks,gas,size,steps]
  omega

def execute (n : ℕ) (src : Bits) := AddressedWordOutput.observe program (initial src) 44 (gas n)

def budget {R : Type*} [Semiring R] (n : R) := AddressedWordOutput.budget 57 (gas n) n n

theorem correct (dim tag : Bits) (xs : List Bits) (tape : Bits) :
    let src := encode (dim::tag::xs)
    let actual := execute src.length (src++tape)
    actual.1 = some (frame dim tag xs,tape) ∧ actual.2 ≤ budget src.length := by
  obtain ⟨q,out,run,halt,pc,suffix,paid⟩ := terminal dim tag xs tape
  exact AddressedWordOutput.observe_spec run halt pc suffix paid (enough dim tag xs)
    le_rfl (shorter dim tag xs)

end DirectedFlowCutGap.PairedFrameStream
