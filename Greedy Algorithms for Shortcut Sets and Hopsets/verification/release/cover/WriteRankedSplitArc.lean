import CompactSplitRows
import IndexTopologicalOrder

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput MinCostFlow.Spanner

private def loadArcRanks : Stmt :=
  .assign 6 (.load (.bin .add (.reg 4) (.load (.reg 2)))) ;;
  .assign 7 (.load (.bin .add (.reg 4) (.load (.bin .add (.reg 2) (.const 1)))))

private def rankedArcArgs : List Expr :=
  [.reg 0,.reg 1,
   .bin .add (.bin .mul (.const 4) (.reg 6)) (.const 4),
   .bin .add (.bin .mul (.const 4) (.reg 7)) (.const 1),
   .reg 5,.const 0,.const 0]

private def advanceRankedArc : Stmt :=
  .assign 0 (.bin .add (.reg 0) (.const 15)) ;;
  .assign 1 (.bin .add (.reg 1) (.const 5)) ;;
  .assign 2 (.bin .add (.reg 2) (.const 2)) ;;
  .assign 3 (.bin .sub (.reg 3) (.const 1))

/-- Look up the two topological indices of one compact edge and write its
between-vertex split-flow arc on the field and magnitude tapes. -/
def writeRankedSplitArc (arcProc : ℕ) : Stmt :=
  loadArcRanks ;; .call 8 arcProc rankedArcArgs ;; advanceRankedArc

theorem writeRankedSplitArc_runs {w n arcProc blockProc fieldProc cursor remaining table mags tape k : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : WordRAM.State}
    (u v : Fin n) (rank : Fin n → Fin n)
    (hArc : host.procs[arcProc]? = some (writeRequestArc blockProc))
    (hBlock : host.procs[blockProc]? = some (writeRequestBlock fieldProc 5))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hCap : 16 ≤ 2^w) (hNodes : 4*n+2 < 2^w) (hCount : remaining < 2^w)
    (hCursor : cursor+2 ≤ table) (hTable : table+n ≤ mags) (hBelow : mags+5 ≤ tape)
    (hTapeFit : tape+15 < 2^w)
    (h0 : st.regs 0 = tape) (h1 : st.regs 1 = mags) (h2 : st.regs 2 = cursor)
    (h3 : st.regs 3 = remaining+1) (h4 : st.regs 4 = table) (h5 : st.regs 5 = k)
    (hTail : st.mem cursor = u.val) (hHead : st.mem (cursor+1) = v.val)
    (hRanks : ∀ x : Fin n, st.mem (table+x.val) = (rank x).val) :
    let fields := splitRowFields (splitBetweenRow k (rank u,rank v))
    ∃ after, Runs w host bits (writeRankedSplitArc arcProc) st .normal after 222 ∧
      ListAt after.mem tape (fieldsInput fields) ∧ ListAt after.mem mags (fields.map PackedField.magnitude) ∧
      after.regs 0 = tape+15 ∧ after.regs 1 = mags+5 ∧ after.regs 2 = cursor+2 ∧ after.regs 3 = remaining ∧
      (∀ i, (i < tape ∨ tape+15 ≤ i) → (i < mags ∨ mags+5 ≤ i) → after.mem i = st.mem i) ∧
      (∀ i, i=4 ∨ i=5 ∨ 9 ≤ i → after.regs i = st.regs i) ∧ after.pos = st.pos := by
  have hOne : 1 < 2^w := by omega
  have hTwo : 2 < 2^w := by omega
  have hFour : 4 < 2^w := by omega
  have hFive : 5 < 2^w := by omega
  have hFifteen : 15 < 2^w := by omega
  have hZero : 0 < 2^w := by omega
  have hCursorRead : cursor+1 < 2^w := by omega
  have hCursorNext : cursor+2 < 2^w := by omega
  have hMagNext : mags+5 < 2^w := by omega
  have hU : table+u.val < 2^w := by have := u.isLt; omega
  have hV : table+v.val < 2^w := by have := v.isLt; omega
  have hMulU : 4*(rank u).val < 2^w := by have := (rank u).isLt; omega
  have hMulV : 4*(rank v).val < 2^w := by have := (rank v).isLt; omega
  have hExit : 4*(rank u).val+4 < 2^w := by have := (rank u).isLt; omega
  have hEntry : 4*(rank v).val+1 < 2^w := by have := (rank v).isLt; omega
  let read := {st with regs := Function.update (Function.update st.regs 6 (rank u).val) 7 (rank v).val}
  have hRead : Runs w host bits loadArcRanks st .normal read 15 := by
    refine ⟨2,?_⟩
    simp [loadArcRanks,exec,Expr.eval,Expr.size,BinOp.eval,read,h2,h4,hOne,hCursorRead,
      hU,hV,hTail,hHead,hRanks u,hRanks v]
  let arc := splitBetweenRow k (rank u,rank v)
  obtain ⟨packed,hPacked,hFields,hMagnitudes,hFrame,hPos⟩ := writeRequestArc_runs (bits := bits) (mem := st.mem)
    (tape := tape) (mags := mags) (pos := st.pos) arc hBlock hField hTapeFit.le hBelow
  let called := {packed with regs := Function.update read.regs 8 0}
  have hArcTail : arc.arc.tail.val = 4*(rank u).val+4 := by
    change 1+4*(rank u).val+3 = _
    omega
  have hArcHead : arc.arc.head.val = 4*(rank v).val+1 := by
    change 1+4*(rank v).val = _
    omega
  have hEval : evalArgs w read rankedArcArgs = some [tape,mags,arc.arc.tail.val,arc.arc.head.val,
      arc.limit,arc.arc.cost.natAbs,if arc.arc.cost < 0 then 1 else 0] := by
    change _ = some [tape,mags,arc.arc.tail.val,arc.arc.head.val,k,0,0]
    simp [rankedArcArgs,evalArgs,Expr.eval,BinOp.eval,read,h0,h1,h5,hZero,hFour,hOne,
      hMulU,hMulV,hExit,hEntry,hArcTail,hArcHead]
  have hCall : Runs w host bits (.call 8 arcProc rankedArcArgs) read .normal called 186 :=
    runs_call_iff.mpr ⟨_,_,.normal,packed,170,hEval,hArc,hPacked,rfl,rfl,rfl⟩
  let moved := Function.update (Function.update (Function.update called.regs 0 (tape+15)) 1 (mags+5)) 2 (cursor+2)
  let after := {called with regs := Function.update moved 3 remaining}
  have hAdvance : Runs w host bits advanceRankedArc called .normal after 19 := by
    refine ⟨4,?_⟩
    simp [advanceRankedArc,exec,Expr.eval,Expr.size,BinOp.eval,after,moved,called,read,
      h0,h1,h2,h3,hFifteen,hFive,hTwo,hOne,hTapeFit,hMagNext,hCursorNext,hCount]
  have hRest : Runs w host bits (.call 8 arcProc rankedArcArgs ;; advanceRankedArc) read .normal after 206 :=
    runs_seq_iff.mpr (Or.inr ⟨called,186,19,hCall,hAdvance,rfl⟩)
  refine ⟨after,runs_seq_iff.mpr (Or.inr ⟨read,15,206,hRead,hRest,rfl⟩),hFields,hMagnitudes,
    by simp [after,moved],by simp [after,moved],by simp [after,moved],by simp [after],hFrame,?_,hPos⟩
  intro i hi
  simp [after,moved,called,read,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,
    show i ≠ 3 by omega,show i ≠ 6 by omega,show i ≠ 7 by omega,show i ≠ 8 by omega]

end GreedyShortcuts.ChainCoverFlow.SparseInput
