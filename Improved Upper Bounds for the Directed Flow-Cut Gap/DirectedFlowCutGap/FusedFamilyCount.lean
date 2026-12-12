import DirectedFlowCutGap.FusedFamilyProgram

/-! Count once. The caller keeps the family root and uses the returned
count itself as the trial spine of the physical rejection program. -/
namespace DirectedFlowCutGap.FusedFamilyCount
open ImmutableReferenceSimulation BinaryArithmetic
open BooleanTableRead (BoolList)
open BinaryLengthProgram (scanSteps)
open StoredFamilyProgram (Spine)
open FusedFamilyProgram (program state countLabel count_slots chain)

theorem count {heap : NaturalHeap} {a : ℕ} {xs : List ℕ}
    (input : Spine heap a xs) (tape : Bits) :
    ∃ ext p, BoolList (heap++ext) p xs.length.bits ∧
      Spine (heap++ext) a xs ∧
      NaturalRun program (scanSteps xs.length []+4)
        (state heap a 0 a 0 tape 102) [] (state (heap++ext) p p a 0 tape 42) := by
  obtain ⟨out,core,rep,_,_,⟨ext,he,_⟩,dense,frames,src,hpc,_⟩ := StoredCountScan.count_rows
    (BinaryLengthProgram.state heap heap.length a 0 a 0 tape 16) rfl rfl input rfl
  let f : Frame ℕ 169 := ⟨103,.r1,⟨a,0,a,0⟩⟩
  let p := out.registers.b
  have lifted := ReferenceProgramLabels.run countLabel BinaryLengthProgram.program program count_slots core
  have body := ReferenceProgramStack.run program [f] lifted
  let start : NaturalState 169 := ⟨heap,heap.length,⟨a,0,a,0⟩,[f],16,tape⟩
  let last : NaturalState 169 := ⟨heap++ext,(heap++ext).length,out.registers,[f],22,tape⟩
  have run : NaturalRun program (1+scanSteps xs.length []) start [] last := by
    simpa [ReferenceProgramStack.state,ReferenceProgramLabels.state,BinaryLengthProgram.state,
      dense,he,frames,src,hpc,start,last,countLabel] using body
  have beginCall : tickNatural program (state heap a 0 a 0 tape 102) = some ⟨start,[],0⟩ := rfl
  have ret : tickNatural program last = some ⟨state (heap++ext) a p a 0 tape 103,[],0⟩ := rfl
  have move : tickNatural program (state (heap++ext) a p a 0 tape 103) =
      some ⟨state (heap++ext) p p a 0 tape 42,[],0⟩ := rfl
  refine ⟨ext,p,?_,StoredFamilyProgram.extend input ext,?_⟩
  · simpa only [p,he,BinaryLengthProgram.state,StoredCountCost.canonical] using rep
  · have tail := NaturalRun.step ret (NaturalRun.step move (NaturalRun.done _))
    have joined := NaturalRun.step beginCall (chain run tail)
    convert joined using 1 <;> first | omega | rfl

end DirectedFlowCutGap.FusedFamilyCount
