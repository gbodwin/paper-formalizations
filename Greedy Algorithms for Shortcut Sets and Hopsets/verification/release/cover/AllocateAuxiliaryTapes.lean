import ResidualFromHostReply

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

private def vertexCount : Expr := .load (.bin .add (.reg 3) (.const 1))
private def residualCount : Expr := .bin .div (.bin .sub (.reg 6) (.reg 5)) (.const 4)
private def fieldCount : Expr := .bin .add
  (.bin .add (.const 3) (.bin .mul (.const 6) (.reg 7))) (.bin .mul (.const 5) (.reg 8))
private def tapeAddress : Expr := .bin .add (.reg 6) (.reg 9)
private def nextAddress : Expr := .bin .add (.reg 6) (.bin .mul (.const 4) (.reg 9))

/-- Read the first request's vertex count and allocate the second
request's buffers just after the emitted residual words. -/
def allocateAuxiliaryTapes : Stmt :=
  .seq (.assign 7 vertexCount)
    (.seq (.assign 8 residualCount)
      (.seq (.assign 9 fieldCount)
        (.seq (.assign 10 tapeAddress) (.assign 11 nextAddress))))

theorem allocateAuxiliaryTapes_runs {w firstDest residualStart residualEnd n rows : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State}
    (hFirst : st.regs 3 = firstDest) (hStart : st.regs 5 = residualStart)
    (hEnd : st.regs 6 = residualEnd) (hCount : residualEnd = residualStart+4*rows)
    (hVertexCount : st.mem (firstDest+1) = n) (hHeader : firstDest+1 < 2^w)
    (hRoom : residualEnd+4*(3+6*n+5*rows) < 2^w) :
    let len := 3+6*n+5*rows
    ∃ finish, Runs w host bits allocateAuxiliaryTapes st .normal finish 35 ∧
      finish.regs 5 = residualStart ∧ finish.regs 6 = residualEnd ∧ finish.regs 7 = n ∧
      finish.regs 8 = rows ∧ finish.regs 9 = len ∧ finish.regs 10 = residualEnd+len ∧
      finish.regs 11 = residualEnd+4*len ∧ finish.mem = st.mem ∧ finish.pos = st.pos := by
  let len := 3+6*n+5*rows
  let tape := residualEnd+len
  let dest := residualEnd+4*len
  let counted := Function.update (Function.update st.regs 7 n) 8 rows
  let regs := Function.update (Function.update counted 9 len) 10 tape
  let finish := {st with regs := Function.update regs 11 dest}
  have h₁ : 1 < 2^w := by omega
  have h₃ : 3 < 2^w := by omega
  have h₄ : 4 < 2^w := by omega
  have h₅ : 5 < 2^w := by omega
  have h₆ : 6 < 2^w := by omega
  have hDelta : 4*rows < 2^w := by omega
  have hRows : rows < 2^w := by omega
  have hSix : 6*n < 2^w := by omega
  have hFive : 5*rows < 2^w := by omega
  have hPartial : 3+6*n < 2^w := by omega
  have hLen : len < 2^w := by dsimp [len]; omega
  have hTape : tape < 2^w := by dsimp [tape,len]; omega
  have hFour : 4*len < 2^w := by dsimp [len]; omega
  have hDest : dest < 2^w := hRoom
  have hDifference : residualEnd-residualStart = 4*rows := by omega
  have hDivide : 4*rows/4 = rows := by omega
  refine ⟨finish,⟨7,?_⟩,?_,?_,?_,?_,?_,?_,?_,rfl,rfl⟩
  · simp [allocateAuxiliaryTapes,vertexCount,residualCount,fieldCount,tapeAddress,nextAddress,
      exec,Expr.eval,Expr.size,BinOp.eval,hFirst,hStart,hEnd,hVertexCount,hHeader,h₁,h₃,h₄,h₅,h₆,
      hDelta,hRows,hSix,hFive,hPartial,hDifference,hDivide,
      ← show len = 3+6*n+5*rows from rfl,hLen,hFour,
      ← show tape = residualEnd+len from rfl,hTape,← show dest = residualEnd+4*len from rfl,hDest,
      finish,regs,counted]
  all_goals simp [finish,regs,counted,hStart,hEnd,tape,dest,len]

end GreedyShortcuts.ChainCoverFlow.SparseInput
