import SortIndexedDag

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

def topologicalLayoutFor (cursor vertices edges : ℕ) : TopologicalLayout :=
  let heads := cursor+2*edges
  let degrees := heads+vertices
  let links := degrees+vertices
  let stack := links+edges
  let output := stack+vertices+edges
  ⟨cursor,⟨heads,degrees,links⟩,stack,output⟩

theorem topologicalLayoutFor_limit (cursor vertices edges : ℕ) :
    (topologicalLayoutFor cursor vertices edges).output+vertices = cursor+4*vertices+4*edges := by
  unfold topologicalLayoutFor
  dsimp only
  omega

theorem topologicalLayoutFor_fits {w cursor vertices edges : ℕ}
    (hRoom : cursor+4*vertices+4*edges < 2^w) :
    (topologicalLayoutFor cursor vertices edges).Fits w vertices edges := by
  constructor
  · rfl
  · unfold TopoArrays.Fits topologicalLayoutFor
    dsimp only
    omega
  · rfl
  · rfl
  · rwa [topologicalLayoutFor_limit]

private def rememberCompactTape : Stmt :=
  .assign 0 (.reg 9) ;;
  .assign 16 (.reg 9) ;;
  .assign 1 (.reg 7) ;;
  .assign 2 (.const 0) ;;
  .assign 10 (.reg 8)

private def placeTopologicalBuffers : Stmt :=
  .assign 3 (.bin .add (.reg 9) (.bin .mul (.const 2) (.reg 7))) ;;
  .assign 4 (.bin .add (.reg 3) (.reg 8)) ;;
  .assign 5 (.bin .add (.reg 4) (.reg 8)) ;;
  .assign 12 (.bin .add (.reg 5) (.reg 7)) ;;
  .assign 14 (.bin .add (.bin .add (.reg 12) (.reg 8)) (.reg 7)) ;;
  .assign 15 (.const 0)

/-- Allocate graph, stack and output arrays directly after the indexed tape
using the three registers returned by the native compactor. -/
def allocateTopologicalWorkspace : Stmt := rememberCompactTape ;; placeTopologicalBuffers

theorem allocateTopologicalWorkspace_runs {w cursor vertices edges : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : WordRAM.State}
    (hCap : 16 ≤ 2^w) (hRoom : cursor+4*vertices+4*edges < 2^w)
    (h7 : st.regs 7 = edges) (h8 : st.regs 8 = vertices) (h9 : st.regs 9 = cursor) :
    let layout := topologicalLayoutFor cursor vertices edges
    ∃ after, Runs w host bits allocateTopologicalWorkspace st .normal after 46 ∧
      after.mem = st.mem ∧ after.pos = st.pos ∧
      layout.arrays.LoaderRegs after cursor edges 0 ∧ after.regs 10 = vertices ∧
      after.regs 12 = layout.stack ∧ after.regs 14 = layout.output ∧ after.regs 15 = 0 ∧ after.regs 16 = cursor := by
  have hZero : 0 < 2^w := by omega
  have hTwo : 2 < 2^w := by omega
  have hMul : 2*edges < 2^w := by omega
  let layout := topologicalLayoutFor cursor vertices edges
  have ⟨hSource,⟨hHead,hDegree,hLink⟩,hStack,hOutput,hLimit⟩ := topologicalLayoutFor_fits hRoom
  have hHeadFit : layout.arrays.heads < 2^w := by dsimp [layout]; omega
  have hDegreeFit : layout.arrays.degrees < 2^w := by dsimp [layout]; omega
  have hLinkFit : layout.arrays.links < 2^w := by dsimp [layout]; omega
  have hStackFit : layout.stack < 2^w := by dsimp [layout]; omega
  have hStackMid : layout.stack+vertices < 2^w := by dsimp [layout]; omega
  have hOutputFit : layout.output < 2^w := by dsimp [layout]; omega
  let recorded := Function.update (Function.update (Function.update (Function.update st.regs 0 cursor)
    16 cursor) 1 edges) 2 0
  let mid := {st with regs := Function.update recorded 10 vertices}
  have hRemember : Runs w host bits rememberCompactTape st .normal mid 14 := by
    refine ⟨5,?_⟩
    simp [rememberCompactTape,exec,Expr.eval,Expr.size,mid,recorded,hZero,h7,h8,h9]
  let withArrays := Function.update (Function.update (Function.update mid.regs 3 layout.arrays.heads)
    4 layout.arrays.degrees) 5 layout.arrays.links
  let placed := Function.update (Function.update withArrays 12 layout.stack) 14 layout.output
  let after := {mid with regs := Function.update placed 15 0}
  have hPlace : Runs w host bits placeTopologicalBuffers mid .normal after 31 := by
    refine ⟨6,?_⟩
    simp [placeTopologicalBuffers,exec,Expr.eval,Expr.size,BinOp.eval,after,placed,withArrays,mid,recorded,
      hZero,hTwo,hMul,h7,h8,h9,layout,topologicalLayoutFor,
      show cursor+2*edges < 2^w from hHeadFit,
      show cursor+2*edges+vertices < 2^w from hDegreeFit,
      show cursor+2*edges+vertices+vertices < 2^w from hLinkFit,
      show cursor+2*edges+vertices+vertices+edges < 2^w from hStackFit,
      show cursor+2*edges+vertices+vertices+edges+vertices < 2^w from hStackMid,
      show cursor+2*edges+vertices+vertices+edges+vertices+edges < 2^w from hOutputFit]
  refine ⟨after,runs_seq_iff.mpr (Or.inr ⟨mid,14,31,hRemember,hPlace,rfl⟩),rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨by simp [after,placed,withArrays,mid,recorded],by simp [after,placed,withArrays,mid,recorded],
      by simp [after,placed,withArrays,mid,recorded],by simp [after,placed,withArrays,layout],
      by simp [after,placed,withArrays,layout],by simp [after,placed,withArrays,layout]⟩
  · simp [after,placed,withArrays,mid]
  · simp [after,placed,layout]
  · simp [after,placed,layout]
  · simp [after]
  · simp [after,placed,withArrays,mid,recorded]

end GreedyShortcuts.ChainCoverFlow.SparseInput
