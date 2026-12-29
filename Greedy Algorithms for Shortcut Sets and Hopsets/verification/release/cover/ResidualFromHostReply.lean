import CoverEncodeSolveHost
import PreparedResidualTape

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput

private def heapAddress : Expr := .bin .add (.reg 3) (.reg 4)
private def flowAddress : Expr := .bin .add (.bin .add heapAddress (.const 1)) (.load heapAddress)
private def startRowsAddress : Expr := .bin .add (.reg 1) (.const 6)
private def rowsFromRequest : Expr := .load (.bin .add (.reg 3) (.const 2))
private def residualArgs : List Expr := [startRowsAddress,flowAddress,.reg 5,rowsFromRequest]

/-- Read the first reply length and row count directly from memory.
Register six receives the end of the resulting residual tape. -/
def residualFromHostReply (loopProc : ℕ) : Stmt := .call 6 loopProc residualArgs

theorem residualFromHostReply_runs (p : Prepared) (ell : ℕ) (values out : List ℕ)
    {w loopProc rowProc arcProc tape dest next : ℕ} {host : Program} {bits : ℕ → Bool} {st : State}
    (hLoop : host.procs[loopProc]? = some (emitResidualRows rowProc))
    (hRow : host.procs[rowProc]? = some (emitResidualRow arcProc))
    (hArc : host.procs[arcProc]? = some emitResidualArc)
    (hTape : ListAt st.mem tape (fieldsInput (requestFields (preparedSplitRequest p ell).externalInstance)))
    (hRequest : ListAt st.mem dest (preparedSplitRequest p ell).externalInstance.encode)
    (hTag : st.mem (dest+(preparedSplitRequest p ell).externalInstance.encode.length) = out.length)
    (hDecoded : ListAt st.mem (dest+(preparedSplitRequest p ell).externalInstance.encode.length+1+out.length) values)
    (hOpt : (preparedSplitRequest p ell).ReturnedOptimum values)
    (hTapeReg : st.regs 1 = tape) (hDestReg : st.regs 3 = dest)
    (hLenReg : st.regs 4 = (preparedSplitRequest p ell).externalInstance.encode.length)
    (hNextReg : st.regs 5 = next)
    (hTapeBelow : tape+6+15*(preparedSplitRequest p ell).arcs.length ≤ next)
    (hFlowBelow : dest+(preparedSplitRequest p ell).externalInstance.encode.length+1+out.length+values.length < next)
    (hRoom : next+4*(residualArcs (min ell p.labels.size) p.edges values).length < 2^w) :
    let q := preparedSplitRequest p ell
    let rs := residualArcs (min ell p.labels.size) p.edges values
    ∃ finish cost, Runs w host bits (residualFromHostReply loopProc) st .normal finish cost ∧
      ListAt finish.mem next (rs.flatMap residualRecord) ∧
      (∀ a, a < next ∨ next+4*rs.length ≤ a → finish.mem a = st.mem a) ∧
      finish.regs = Function.update st.regs 6 (next+4*rs.length) ∧ finish.pos = st.pos ∧
      cost ≤ 135*q.arcs.length+24 := by
  let q := preparedSplitRequest p ell
  let I := q.externalInstance
  let heap := dest+I.encode.length
  let flow := heap+1+out.length
  let rs := residualArcs (min ell p.labels.size) p.edges values
  let finishAddr := next+4*rs.length
  change flow+values.length < next at hFlowBelow
  change finishAddr < 2^w at hRoom
  have hNextFit : next < 2^w := (Nat.le_add_right next (4*rs.length)).trans_lt hRoom
  have hFitFlow : flow < 2^w := by omega
  have hFitHeap1 : heap+1 < 2^w := by dsimp [flow] at hFitFlow; omega
  have hFitHeap : heap < 2^w := by omega
  have hTape6 : tape+6 < 2^w := by omega
  have hHeader : 2 < I.encode.length := by simp [MinCostFlow.Instance.encode]
  have hDest2 : dest+2 < 2^w := by dsimp [heap] at hFitHeap; omega
  have hFirst : 1 < 2^w := by omega
  have hTwo : 2 < 2^w := by omega
  have hSix : 6 < 2^w := by omega
  have hRowsWord : st.mem (dest+2) = q.arcs.length := by
    have h := hRequest 2 hHeader
    simpa [q,MinCostFlow.Instance.encode] using h
  obtain ⟨emitted,work,hRun,hOutput,hFrame,hPos,hCost⟩ :=
    emitPreparedResidual_runs p ell values (w := w) (bits := bits) (pos := st.pos)
      (tape := tape) (flow := flow) (dest := next) hRow hArc hTape hDecoded hOpt hTapeBelow hFlowBelow.le hRoom
  let finish := {emitted with regs := Function.update st.regs 6 finishAddr}
  have hFlow : flowAddress.eval w st = some flow := by
    change st.mem heap = out.length at hTag
    change st.regs 4 = I.encode.length at hLenReg
    simp [flowAddress,heapAddress,Expr.eval,BinOp.eval,hDestReg,hLenReg,hFirst,
      ← show heap = dest+I.encode.length from rfl,hFitHeap,hFitHeap1,hTag,
      ← show flow = heap+1+out.length from rfl,hFitFlow]
  have hArgs : evalArgs w st residualArgs = some [tape+6,flow,next,q.arcs.length] := by
    simp only [residualArgs,evalArgs,hFlow]
    simp [startRowsAddress,rowsFromRequest,Expr.eval,BinOp.eval,hTapeReg,hDestReg,hNextReg,
      hSix,hTwo,hTape6,hDest2,hRowsWord]
  have hCall : Runs w host bits (residualFromHostReply loopProc) st .normal finish (work+19) := by
    refine runs_call_iff.mpr ⟨[tape+6,flow,next,q.arcs.length],_,.returned finishAddr,emitted,work,
      hArgs,hLoop,hRun,rfl,rfl,?_⟩
    simp [residualArgs,flowAddress,heapAddress,startRowsAddress,rowsFromRequest,argsSize,Expr.size]
    omega
  exact ⟨finish,work+19,hCall,hOutput,hFrame,rfl,hPos,by omega⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
