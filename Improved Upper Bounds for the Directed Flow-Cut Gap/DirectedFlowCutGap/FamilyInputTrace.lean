import DirectedFlowCutGap.FamilyInputProgram
import DirectedFlowCutGap.PathCostMaterialization

/-! Exact request count, data order, dense heap size and semantic
representation for a family read from the source. -/
namespace DirectedFlowCutGap.FamilyInputTrace
open ImmutableReferenceSimulation BinaryArithmetic
open BooleanTableRead (BoolList)
open PackedBooleanConstructor (boolList_extend)
open PathCostMaterialization (WordList list_extend)
open FamilyInputProgram
open HeapPairEmit (run_append)

theorem prepend_return {heap : NaturalHeap} {x : Bits} {rows : List Bits}
    (next a b c d : ℕ) (hn : next=heap.length)
    (ra : BoolList heap a x) (tail : WordList heap d rows)
    (saved : Registers ℕ) (pc : Fin 32) (stack : List (Frame ℕ 32)) (source : Bits) :
    let ext : NaturalHeap := [.pair a d]
    NaturalRun program 2
      (state heap next a b c d (⟨pc,.r3,saved⟩::stack) source 9) []
      (state (heap++ext) (next+1) saved.a saved.b saved.c next stack source pc) ∧
    WordList (heap++ext) next (x::rows) := by
  dsimp only
  constructor
  · have t0 : tickNatural program
        (state heap next a b c d (⟨pc,.r3,saved⟩::stack) source 9)=
        some ⟨state (heap++[.pair a d]) (next+1) a b c next
          (⟨pc,.r3,saved⟩::stack) source 11,[],0⟩ := by
      simp [tickNatural,program,state,allocateNatural,Recipe.cell,Registers.get,Registers.set]
    have t1 : tickNatural program
        (state (heap++[.pair a d]) (next+1) a b c next (⟨pc,.r3,saved⟩::stack) source 11)=
        some ⟨state (heap++[.pair a d]) (next+1) saved.a saved.b saved.c next stack source pc,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,Registers.set]
    exact .step t0 (.step t1 (.done _))
  · refine .cons ?_ (boolList_extend ra _) (list_extend tail _)
    simp [hn]

set_option maxHeartbeats 800000 in
/- Exact source requests and order are preserved by the actual recursive
constructor, on any dense incoming heap and beneath any supplied caller. -/
theorem read_return (rows : List Bits) (suffix : Bits) (heap : NaturalHeap)
    (next a b c d : ℕ) (hn : next=heap.length) (saved : Registers ℕ) (pc : Fin 32)
    (stack : List (Frame ℕ 32)) :
    ∃ ext root, ext.length=cells rows ∧
      NaturalRun program (steps rows)
        (state heap next a b c d (⟨pc,.r3,saved⟩::stack) (encode rows++suffix) 0)
        ((encode rows).map Event.request)
        (state (heap++ext) (next+cells rows) saved.a saved.b saved.c root stack suffix pc) ∧
      WordList (heap++ext) root rows := by
  induction rows generalizing heap next a b c d saved pc stack with
  | nil =>
      let ext : NaturalHeap := [.flag false,.nil]
      have t0 : tickNatural program
          (state heap next a b c d (⟨pc,.r3,saved⟩::stack) (encode []++suffix) 0)=
          some ⟨state (heap++[.flag false]) (next+1) a b next d
            (⟨pc,.r3,saved⟩::stack) suffix 1,[.request false],0⟩ := by
        simp [tickNatural,program,state,encode,allocateNatural,Registers.set]
      have t1 : tickNatural program
          (state (heap++[.flag false]) (next+1) a b next d (⟨pc,.r3,saved⟩::stack) suffix 1)=
          some ⟨state (heap++[.flag false]) (next+1) a b next d (⟨pc,.r3,saved⟩::stack) suffix 2,[],0⟩ := by
        simp [tickNatural,program,state,Registers.get,hn,tagBranch]
      have t2 : tickNatural program
          (state (heap++[.flag false]) (next+1) a b next d (⟨pc,.r3,saved⟩::stack) suffix 2)=
          some ⟨state (heap++ext) (next+2) a b next (next+1)
            (⟨pc,.r3,saved⟩::stack) suffix 3,[],0⟩ := by
        simp [tickNatural,program,state,allocateNatural,Recipe.cell,Registers.set,
          ext,List.append_assoc,Nat.add_assoc]
      have t3 : tickNatural program
          (state (heap++ext) (next+2) a b next (next+1) (⟨pc,.r3,saved⟩::stack) suffix 3)=
          some ⟨state (heap++ext) (next+2) saved.a saved.b saved.c (next+1) stack suffix pc,[],0⟩ := by
        simp [tickNatural,program,state,Registers.get,Registers.set]
      refine ⟨ext,next+1,rfl,?_,?_⟩
      · simpa [encode,steps,bits,cells] using NaturalRun.step t0 (.step t1 (.step t2 (.step t3 (.done _))))
      · apply WordList.nil
        rw [List.getElem?_append_right (by omega)];simp [ext,hn]
  | cons x rows ih =>
      let frame : Frame ℕ 32 := ⟨pc,.r3,saved⟩
      let h1 := heap++[.flag true]
      have hn1 : next+1=h1.length := by simp [h1,hn]
      obtain ⟨ex,rx,lx,runX,repX⟩ := word_return x
        (encode rows++suffix) h1 (next+1) a b next d hn1
        ⟨a,b,next,d⟩ 5 (frame::stack)
      let h2 := h1++ex
      let n2 := next+1+3*x.length+2
      have hn2 : n2=h2.length := by simp [n2,h2,hn1,lx,Nat.add_assoc]
      obtain ⟨er,rr,lr,runR,repR⟩ := ih h2 n2 rx b next rx hn2 ⟨rx,b,next,rx⟩ 9 (frame::stack)
      let h4 := h2++er
      let n4 := n2+cells rows
      have hn4 : n4=h4.length := by simp [n4,h4,hn2,lr]
      have ra : BoolList h4 rx x := boolList_extend repX er
      obtain ⟨finish,rep⟩ := prepend_return n4 rx b next rr hn4 ra repR saved pc stack suffix
      have t0 : tickNatural program (state heap next a b c d (frame::stack) (encode (x::rows)++suffix) 0)=
          some ⟨state h1 (next+1) a b next d (frame::stack)
            (SelfDelimitedWordProgram.encode x++encode rows++suffix)
            1,[.request true],0⟩ := by
        simp [tickNatural,program,state,encode,h1,allocateNatural,Registers.set,List.append_assoc]
      have t1 : tickNatural program (state h1 (next+1) a b next d (frame::stack)
          (SelfDelimitedWordProgram.encode x++encode rows++suffix) 1)=
          some ⟨state h1 (next+1) a b next d (frame::stack)
            (SelfDelimitedWordProgram.encode x++encode rows++suffix) 4,[],0⟩ := by
        simp [tickNatural,program,state,h1,Registers.get,hn,tagBranch]
      have t4 : tickNatural program (state h1 (next+1) a b next d (frame::stack)
          (SelfDelimitedWordProgram.encode x++encode rows++suffix) 4)=
          some ⟨state h1 (next+1) a b next d (⟨5,.r3,⟨a,b,next,d⟩⟩::frame::stack)
            (SelfDelimitedWordProgram.encode x++encode rows++suffix) 25,[],0⟩ := by
        simp [tickNatural,program,state]
      have t5 : tickNatural program (state h2 n2 a b next rx (frame::stack)
          (encode rows++suffix) 5)=
          some ⟨state h2 n2 rx b next rx (frame::stack)
            (encode rows++suffix) 6,[],0⟩ := by
        simp [tickNatural,program,state,Registers.get,Registers.set]
      have t6 : tickNatural program (state h2 n2 rx b next rx (frame::stack) (encode rows++suffix) 6)=
          some ⟨state h2 n2 rx b next rx (⟨9,.r3,⟨rx,b,next,rx⟩⟩::frame::stack)
            (encode rows++suffix) 0,[],0⟩ := by
        simp [tickNatural,program,state]
      let ext := [.flag true]++ex++er++[.pair rx rr]
      refine ⟨ext,n4,?_,?_,?_⟩
      · simp [ext,cells,bits,lx,lr];omega
      · simp only [List.append_assoc] at t0 t1 t4 t5 t6 runX
        have all := NaturalRun.step t0 (.step t1 (.step t4
            (run_append runX (.step t5 (.step t6 (run_append runR finish))))))
        convert all using 1 <;>
          simp [steps,cells,bits,encode,ext,h1,h2,h4,n2,n4,
            List.append_assoc,List.map_append,Nat.add_assoc]
        all_goals first | omega | (congr 1; omega)
      · simpa [ext,h1,h2,h4,List.append_assoc] using rep

end DirectedFlowCutGap.FamilyInputTrace
