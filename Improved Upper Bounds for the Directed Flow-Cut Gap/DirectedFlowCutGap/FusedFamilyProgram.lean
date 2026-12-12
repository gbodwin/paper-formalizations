import DirectedFlowCutGap.StoredCountLaw
import DirectedFlowCutGap.PhysicalBoundedDrawExecution

/-! A single caller for count, bounded rejection and seek. The binary
count is both the numerical bound and a spine of exactly as many links
as trials. Register 2 saves the original family root. -/
namespace DirectedFlowCutGap.FusedFamilyProgram
open ImmutableReferenceSimulation BinaryArithmetic

def countLabel (p : Fin 24) : Fin 169 := ⟨p.val,by omega⟩
def drawLabel (p : Fin 78) : Fin 169 := ⟨24+p.val,by omega⟩
def seekLabel (p : Fin 64) : Fin 169 := ⟨105+p.val,by omega⟩

def program : Program 169 := fun pc =>
  if pc.val=22 then .ret .r1
  else if pc.val=43 then .field .r0 .r3 false 104
  else if h : pc.val<24 then
    ReferenceProgramLabels.instruction countLabel (BinaryLengthProgram.program ⟨pc.val,h⟩)
  else if h : pc.val<102 then
    ReferenceProgramLabels.instruction drawLabel (PhysicalBoundedDrawProgram.program ⟨pc.val-24,by omega⟩)
  else if h : pc.val<105 then
    match pc.val with
    | 102 => .call 16 103 .r1
    | 103 => .move .r0 .r1 42
    | _ => .move .r1 .r2 153
  else ReferenceProgramLabels.instruction seekLabel
    (StoredFamilyProgram.program ⟨pc.val-105,by have := pc.isLt; omega⟩)

def state (h : NaturalHeap) (a b c d : ℕ) (tape : Bits) (pc : Fin 169) : NaturalState 169 :=
  ⟨h,h.length,⟨a,b,c,d⟩,[],pc,tape⟩

theorem count_slots (pc : Fin 24) (live : BinaryLengthProgram.program pc ≠ .halt) :
    program (countLabel pc) = ReferenceProgramLabels.instruction countLabel (BinaryLengthProgram.program pc) := by
  fin_cases pc <;> first | rfl | exact False.elim (live rfl)

theorem draw_slots (pc : Fin 78) (live : PhysicalBoundedDrawProgram.program pc ≠ .halt) :
    program (drawLabel pc) = ReferenceProgramLabels.instruction drawLabel (PhysicalBoundedDrawProgram.program pc) := by
  have different : pc.val ≠ 19 := fun h => live (by rw [show pc=19 from Fin.ext h]; rfl)
  have stop : 24+pc.val ≠ 43 := by omega
  have low : 24+pc.val ≠ 22 := by omega
  have starts : ¬24+pc.val < 24 := by omega
  have ends : 24+pc.val < 102 := by omega
  simp [program,drawLabel,stop,low,starts,ends]

theorem seek_slots (pc : Fin 64) (_live : StoredFamilyProgram.program pc ≠ .halt) :
    program (seekLabel pc) = ReferenceProgramLabels.instruction seekLabel (StoredFamilyProgram.program pc) := by
  have low : 105+pc.val ≠ 22 := by omega
  have high : 105+pc.val ≠ 43 := by omega
  have one : ¬105+pc.val < 24 := by omega
  have two : ¬105+pc.val < 102 := by omega
  have three : ¬105+pc.val < 105 := by omega
  simp [program,seekLabel,low,high,one,two,three]

theorem chain {s u v : NaturalState 169} {t k : ℕ} {events more : List Event}
    (h : NaturalRun program t s events u) (g : NaturalRun program k u more v) :
    NaturalRun program (t+k) s (events++more) v := by
  induction h with
  | done s => simpa using g
  | step ht _ ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.append_assoc]
      using NaturalRun.step ht (ih g)

end DirectedFlowCutGap.FusedFamilyProgram
