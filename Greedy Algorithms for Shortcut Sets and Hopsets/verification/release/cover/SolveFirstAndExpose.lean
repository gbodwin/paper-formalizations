import CoverEncodeSolveHost

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput

private def rememberDecodedAmounts : Stmt :=
  .assign 6 (.bin .add (.reg 3) (.reg 4)) ;;
  .store (.bin .sub (.reg 3) (.const 1))
    (.bin .add (.bin .add (.reg 6) (.const 1)) (.load (.reg 6))) ;;
  .ret (.reg 5)

/-- Perform one exact split solve. The word immediately before the encoded
request is reserved for the decoded amount address. Return the fresh frontier. -/
def solveFirstAndExpose (encoderProc solverProc : ℕ) : Stmt :=
  encodeSolvePrefix encoderProc solverProc ;; rememberDecodedAmounts

theorem WordRAMCostedSolver.solveFirstAndExpose_runs (solver : WordRAMCostedSolver) {n : ℕ}
    (q : Request n) (hDim : n ≤ q.arcs.length+1) (hData : q.DataBound (q.arcs.length+1) 1)
    (hFeasible : ∃ amounts : q.Amounts, q.RowsFeasible amounts)
    {w mags tape dest pos encoderProc solverProc widthProc fieldsProc scanProc logProc
      fieldProc integerProc runnerProc loopProc amountProc : ℕ}
    {host : Program} {mem : ℕ → ℕ}
    (hEncoder : host.procs[encoderProc]? = some (encodePackedRequest widthProc fieldsProc))
    (hSolver : host.procs[solverProc]? = some (solveDecodeBody runnerProc loopProc))
    (hWidth : host.procs[widthProc]? = some (requestWidthBody scanProc logProc))
    (hFields : host.procs[fieldsProc]? = some (encodePackedFieldsBody fieldProc))
    (hScan : host.procs[scanProc]? = some (sumFieldBitsBody logProc))
    (hLog : host.procs[logProc]? = some log2Word)
    (hField : host.procs[fieldProc]? = some (encodePackedField integerProc))
    (hInt : host.procs[integerProc]? = some encodeIntWord)
    (hRunner : host.HasAt runnerProc (runner solver.program solver.wordConstant runnerProc))
    (hLoop : host.procs[loopProc]? = some (decodeAmountsLoop amountProc))
    (hAmount : host.procs[amountProc]? = some decodeAmount)
    (hMags : ListAt mem mags (inputMagnitudes q.externalInstance))
    (hTape : ListAt mem tape (fieldsInput (requestFields q.externalInstance)))
    (hMagsBelow : mags+(inputMagnitudes q.externalInstance).length ≤ dest)
    (hTapeBelow : tape+3*(requestFields q.externalInstance).length ≤ dest)
    (hStart : 0 < dest) (hZero : ZeroFrom mem dest) (hWord : 18*(q.arcs.length+1)^2 < 2^w)
    (hRoom : dest+q.externalInstance.encode.length+
        2^(wordSize solver.wordConstant q.externalInstance.encode+1)+2 ≤ 2^w) :
    let I := q.externalInstance
    let M := q.arcs.length+1
    let width := wordSize solver.wordConstant I.encode
    ∃ values finish next decoded cost,
      (solver.solve q).1 = some values ∧ q.ReturnedOptimum values ∧
      Runs w host (fun _ => false) (solveFirstAndExpose encoderProc solverProc)
        (startState [mags,tape,(requestFields I).length,dest] mem pos) (.returned next) finish cost ∧
      finish.mem (dest-1) = decoded ∧ ListAt finish.mem decoded values ∧ decoded+values.length < next ∧
      next < 2^w ∧ ZeroFrom finish.mem next ∧ (∀ i < dest-1, finish.mem i = mem i) ∧
      cost ≤ runnerScale solver.program*((solver.solve q).2+I.encode.length+width+1)+
        36*q.arcs.length+114+6*M*(26*Nat.log 2 M+111) ∧
      next = dest+I.encode.length+1+2^width := by
  let I := q.externalInstance
  let heap := dest+I.encode.length
  let next := heap+1+2^(wordSize solver.wordConstant I.encode)
  obtain ⟨values,out,solved,work,hValue,hOpt,_,_,hKeep,hInput,hOut,_,hDecoded,hZeroNext,hBounds,hNextFit,
    hPrefix,_,h3,h4,h5,hWork⟩ := solver.encodeSolveHost_runs q hDim hData hFeasible (w := w) (pos := pos)
      hEncoder hSolver hWidth hFields hScan hLog hField hInt hRunner hLoop hAmount
      hMags hTape hMagsBelow hTapeBelow hZero hWord hRoom
  let decoded := heap+1+out.length
  let updated := Function.update solved.mem (dest-1) decoded
  let after := {solved with regs := Function.update solved.regs 6 heap, mem := updated}
  have hD : decoded+values.length < next := hBounds
  have hNext : next < 2^w := hNextFit
  have hHeap : heap < 2^w := by dsimp only [decoded] at hD; omega
  have hPlus : heap+1 < 2^w := by dsimp only [decoded] at hD; omega
  have hDecFit : decoded < 2^w := by omega
  have hMeta : dest-1 < 2^w := by dsimp only [heap] at hHeap; omega
  have hOne : 1 < 2^w := by omega
  have hExpose : Runs w host (fun _ => false) rememberDecodedAmounts solved (.returned next) after 18 := by
    change solved.regs 4 = I.encode.length at h4
    change solved.regs 5 = next at h5
    change solved.mem heap = out.length at hOut
    refine ⟨3,?_⟩
    simp [rememberDecodedAmounts,exec,Expr.eval,Expr.size,BinOp.eval,after,updated,h3,h4,h5,hOne,
      ← show heap = dest+I.encode.length from rfl,hHeap,hPlus,hOut,← show decoded = heap+1+out.length from rfl,
      hDecFit,hMeta]
  have hAbove (a : ℕ) (ha : dest ≤ a) : after.mem a = solved.mem a := by
    simp [after,updated,Function.update_of_ne (show a ≠ dest-1 by omega)]
  refine ⟨values,after,next,decoded,work-3+19,hValue,hOpt,?_,by simp [after,updated],?_,hD,
    hNext,?_,?_,?_,rfl⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨solved,work-3,18,hPrefix,hExpose,by omega⟩)
  · intro i hi
    exact (hAbove (decoded+i) (by dsimp only [decoded,heap]; omega)).trans (hDecoded i hi)
  · intro i hi
    exact (hAbove i (by dsimp only [next,heap] at hi; omega)).trans (hZeroNext i hi)
  · intro i hi
    exact (show after.mem i = solved.mem i from Function.update_of_ne (by omega : i ≠ dest-1) _ _).trans
      (hKeep i (by omega))
  · omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
