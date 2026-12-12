import DirectedFlowCutGap.FusedResidualLaw
import DirectedFlowCutGap.HeapWordEmit

/-! Connect the selected payload to a literal output loop. The original
halt becomes a move and each stored bit generates one emit instruction. -/
namespace DirectedFlowCutGap.EmittedFamilyProgram
open ImmutableReferenceSimulation BinaryArithmetic
open BooleanTableRead (BoolList)

def family (pc : Fin 169) : Fin 174 := ⟨pc.val,by omega⟩
def output (pc : Fin 5) : Fin 174 := ⟨169+pc.val,by omega⟩

def program : Program 174 := fun pc =>
  if pc.val=168 then .move .r0 .r3 169
  else if h : pc.val < 169 then
    ReferenceProgramLabels.instruction family (FusedFamilyProgram.program ⟨pc.val,h⟩)
  else ReferenceProgramLabels.instruction output (HeapWordEmit.program ⟨pc.val-169,by omega⟩)

theorem family_slots (pc : Fin 169) (live : FusedFamilyProgram.program pc ≠ .halt) :
    program (family pc) = ReferenceProgramLabels.instruction family (FusedFamilyProgram.program pc) := by
  have h : pc.val ≠ 168 := fun eq => live (by rw [show pc = 168 from Fin.ext eq]; rfl)
  rw [program,ite_eq_right (show (family pc).val ≠ 168 from h),
    dite_eq_left (show (family pc).val < 169 from pc.isLt)]
  rfl

theorem output_slots (pc : Fin 5) (_live : HeapWordEmit.program pc ≠ .halt) :
    program (output pc) = ReferenceProgramLabels.instruction output (HeapWordEmit.program pc) := by
  fin_cases pc <;> rfl

def state (h : NaturalHeap) (a b c d : ℕ) (tape : Bits) (pc : Fin 174) : NaturalState 174 :=
  ⟨h,h.length,⟨a,b,c,d⟩,[],pc,tape⟩

theorem chain {C t k : ℕ} {p : Program C} {s u v : NaturalState C} {events more : List Event}
    (h : NaturalRun p t s events u) (g : NaturalRun p k u more v) :
    NaturalRun p (t+k) s (events++more) v := by
  induction h with
  | done s => simpa using g
  | step ht _ ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.append_assoc]
      using NaturalRun.step ht (ih g)

theorem print_word {h : NaturalHeap} {p : ℕ} {x : Bits}
    (stored : BoolList h p x) (a b c : ℕ) (tape : Bits) :
    ∃ u v, NaturalRun program (4*x.length+2) (state h a b c p tape 168) (x.map Event.emit)
      (state h u b v p tape 173) := by
  obtain ⟨u,v,run,_⟩ := HeapWordEmit.emit stored h.length b c p [] tape
  have first : tickNatural program (state h a b c p tape 168) =
      some ⟨state h p b c p tape 169,[],0⟩ := rfl
  have tail : NaturalRun program (4*x.length+1) (state h p b c p tape 169) (x.map Event.emit)
      (state h u b v p tape 173) :=
    ReferenceProgramLabels.run output HeapWordEmit.program program output_slots run
  exact ⟨u,v,NaturalRun.step first tail⟩

end DirectedFlowCutGap.EmittedFamilyProgram
