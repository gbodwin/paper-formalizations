import ReleaseTopologicalSuccessors

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

/-- Take the top ready index, append it to the output order, and load the
first outgoing link of that index. -/
def popTopologicalVertex : Stmt :=
  .assign 13 (.bin .sub (.reg 13) (.const 1)) ;;
  .assign 7 (.load (.reg 13)) ;;
  .store (.bin .add (.reg 14) (.reg 15)) (.reg 7) ;;
  .assign 15 (.bin .add (.reg 15) (.const 1)) ;;
  .assign 8 (.load (.bin .add (.reg 3) (.reg 7)))

theorem popTopologicalVertex_runs {w cursor v link heads output done : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State}
    (hCap : 16 ≤ 2^w) (hStackFit : cursor+1 < 2^w) (hOutputFit : output+done+1 < 2^w)
    (hLow : heads+v < output) (hStack : st.regs 13 = cursor+1)
    (hHeads : st.regs 3 = heads) (hOutput : st.regs 14 = output) (hDone : st.regs 15 = done)
    (hRead : st.mem cursor = v) (hLink : st.mem (heads+v) = link) :
    ∃ after, Runs w host bits popTopologicalVertex st .normal after 25 ∧
      after.mem = Function.update st.mem (output+done) v ∧
      after.regs 13 = cursor ∧ after.regs 15 = done+1 ∧ after.regs 8 = link ∧ after.pos = st.pos ∧
      (∀ i, i ≠ 7 → i ≠ 8 → i ≠ 13 → i ≠ 15 → after.regs i = st.regs i) := by
  have hOne : 1 < 2^w := by omega
  have hCursor : cursor < 2^w := by omega
  have hOutAddr : output+done < 2^w := by omega
  have hDoneFit : done+1 < 2^w := by omega
  have hLinkFit : heads+v < 2^w := by omega
  have hFar : heads+v ≠ output+done := by omega
  let moved := Function.update (Function.update (Function.update st.regs 13 cursor) 7 v) 15 (done+1)
  let written := Function.update st.mem (output+done) v
  let after := {st with regs := Function.update moved 8 link, mem := written}
  refine ⟨after,?_,rfl,by simp [after,moved],by simp [after,moved],by simp [after],rfl,?_⟩
  · refine ⟨5,?_⟩
    simp [popTopologicalVertex,exec,Expr.eval,Expr.size,BinOp.eval,after,moved,written,
      hStack,hHeads,hOutput,hDone,hRead,hLink,hOne,hCursor,hOutAddr,hDoneFit,hLinkFit,hFar]
  · intro i h7 h8 h13 h15
    simp [after,moved,h7,h8,h13,h15]

end GreedyShortcuts.ChainCoverFlow.SparseInput
