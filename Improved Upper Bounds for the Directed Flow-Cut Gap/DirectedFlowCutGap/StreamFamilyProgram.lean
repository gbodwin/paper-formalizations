import DirectedFlowCutGap.FamilyInputTrace
import DirectedFlowCutGap.EmittedResidualLaw

/-! A complete input-to-output instruction table for a nonempty stored
family. The caller supplies only a source and an execution budget. -/
namespace DirectedFlowCutGap.StreamFamilyProgram
open ImmutableReferenceSimulation BinaryArithmetic
open FamilyInputProgram (encode steps cells)
open PathCostMaterialization (WordList)
open EmittedFamilyProgram (chain)

def front (p : Fin 32) : Fin 208 := ⟨p.val,by omega⟩
def sampler (p : Fin 174) : Fin 208 := ⟨34+p.val,by omega⟩

def program : Program 208 := fun pc =>
  if h : pc.val<31 then
    ReferenceProgramLabels.instruction front (FamilyInputProgram.program ⟨pc.val,by omega⟩)
  else if h : pc.val<34 then
    match pc.val with
    | 31 => .move .r0 .r3 32
    | 32 => .move .r2 .r3 33
    | _ => .move .r3 .r1 136
  else ReferenceProgramLabels.instruction sampler (EmittedFamilyProgram.program ⟨pc.val-34,by omega⟩)

theorem front_slots (pc : Fin 32) (live : FamilyInputProgram.program pc ≠ .halt) :
    program (front pc) = ReferenceProgramLabels.instruction front (FamilyInputProgram.program pc) := by
  have ne : pc.val ≠ 31 := fun h => live (by rw [show pc = 31 from Fin.ext h]; rfl)
  rw [program,dite_eq_left (show (front pc).val < 31 by unfold front; dsimp; omega)]
  rfl

theorem sampler_slots (pc : Fin 174) (_live : EmittedFamilyProgram.program pc ≠ .halt) :
    program (sampler pc) = ReferenceProgramLabels.instruction sampler (EmittedFamilyProgram.program pc) := by
  have lo : ¬34+pc.val < 31 := by omega
  have hi : ¬34+pc.val < 34 := by omega
  simp [program,sampler,lo,hi]

def state (h : NaturalHeap) (a b c d : ℕ) (tape : Bits) (pc : Fin 208) : NaturalState 208 :=
  ⟨h,h.length,⟨a,b,c,d⟩,[],pc,tape⟩

def initial (source : Bits) : BitState 208 := ⟨[],[],⟨[],[],[],[]⟩,[],30,source⟩

theorem bounded (source : Bits) : (initial source).Bounded 1 0 := by
  simp [initial,State.Bounded,State.records,Registers.All,Heap.Bounded]

theorem build (rows : List Bits) (tape : Bits) :
    ∃ h a, WordList h a rows ∧ h.length = cells rows ∧
      NaturalRun program (steps rows+4) (eraseState (initial (encode rows++tape)))
        ((encode rows).map Event.request) (state h a 0 a 0 tape 136) := by
  obtain ⟨ext,root,len,body,rep⟩ :=
    FamilyInputTrace.read_return rows tape [] 0 0 0 0 0 rfl ⟨0,0,0,0⟩ 31 []
  let source := encode rows++tape
  have start : tickNatural FamilyInputProgram.program (eraseState (FamilyInputProgram.initial source))=
      some ⟨FamilyInputProgram.state [] 0 0 0 0 0 [⟨31,.r3,⟨0,0,0,0⟩⟩] source 0,[],0⟩ := by
    simp [tickNatural,FamilyInputProgram.program,FamilyInputProgram.initial,eraseState,State.map,
      FamilyInputProgram.state,value,Registers.map]
  have core := ReferenceProgramLabels.run front FamilyInputProgram.program program front_slots
    (NaturalRun.step start body)
  have input : NaturalRun program (steps rows+1) (eraseState (initial source))
      ((encode rows).map Event.request) (state ext 0 0 0 root tape 31) := by
    simpa [ReferenceProgramLabels.state,FamilyInputProgram.initial,initial,FamilyInputProgram.state,
      state,front,len,eraseState,State.map,Registers.map] using core
  have t0 : tickNatural program (state ext 0 0 0 root tape 31) =
      some ⟨state ext root 0 0 root tape 32,[],0⟩ := rfl
  have t1 : tickNatural program (state ext root 0 0 root tape 32) =
      some ⟨state ext root 0 root root tape 33,[],0⟩ := rfl
  have t2 : tickNatural program (state ext root 0 root root tape 33) =
      some ⟨state ext root 0 root 0 tape 136,[],0⟩ := rfl
  refine ⟨ext,root,by simpa using rep,len,?_⟩
  simpa using chain input (NaturalRun.step t0 (.step t1 (.step t2 (.done _))))

end DirectedFlowCutGap.StreamFamilyProgram
