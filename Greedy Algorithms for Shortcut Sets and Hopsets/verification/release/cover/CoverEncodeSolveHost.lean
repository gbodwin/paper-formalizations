import CoverHostWordBound

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput

private def encodeArgs : List Expr := [.reg 0,.reg 1,.reg 2,.reg 3]

private def solveArgs : List Expr := [.reg 3,.reg 4,.bin .add (.reg 3) (.reg 4)]

/-- Leave the encoded length and the fresh heap pointer available for a
following host statement in registers four and five. -/
def encodeSolvePrefix (encoderProc solverProc : ℕ) : Stmt :=
  .seq (.call 4 encoderProc encodeArgs) (.call 5 solverProc solveArgs)

/-- Encode one request at the current heap frontier, then run and decode its
solver call in the very next fresh region. Return the resulting frontier. -/
def encodeSolveBody (encoderProc solverProc : ℕ) : Stmt :=
  .seq (.call 4 encoderProc encodeArgs)
    (.seq (.call 5 solverProc solveArgs) (.ret (.reg 5)))

/-- The same instruction sequence runs the parent encoder, verified guest,
and parent decoder. Old input buffers and the words of the request survive. -/
theorem WordRAMCostedSolver.encodeSolveHost_runs (solver : WordRAMCostedSolver) {n : ℕ}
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
    (hZero : ZeroFrom mem dest) (hWord : 18*(q.arcs.length+1)^2 < 2^w)
    (hRoom : dest+q.externalInstance.encode.length+
        2^(wordSize solver.wordConstant q.externalInstance.encode+1)+2 ≤ 2^w) :
    let I := q.externalInstance
    let M := q.arcs.length+1
    let width := wordSize solver.wordConstant I.encode
    let heap := dest+I.encode.length
    let next := heap+1+2^width
    ∃ values out finish cost,
      (solver.solve q).1 = some values ∧ q.ReturnedOptimum values ∧
      out = 1 :: amountsWords I.limbWidth values ∧
      Runs w host (fun _ => false) (encodeSolveBody encoderProc solverProc)
        (startState [mags,tape,(requestFields I).length,dest] mem pos) (.returned next) finish cost ∧
      (∀ j < dest, finish.mem j = mem j) ∧ ListAt finish.mem dest I.encode ∧
      finish.mem heap = out.length ∧ ListAt finish.mem (heap+1) out ∧
      ListAt finish.mem (heap+1+out.length) values ∧ ZeroFrom finish.mem next ∧
      heap+1+out.length+values.length < next ∧ next < 2^w ∧
      Runs w host (fun _ => false) (encodeSolvePrefix encoderProc solverProc)
        (startState [mags,tape,(requestFields I).length,dest] mem pos) .normal finish (cost-3) ∧
      finish.regs 1 = tape ∧ finish.regs 3 = dest ∧ finish.regs 4 = I.encode.length ∧ finish.regs 5 = next ∧
      cost ≤ runnerScale solver.program*((solver.solve q).2+I.encode.length+width+1)+
        36*q.arcs.length+95+6*M*(26*Nat.log 2 M+111) := by
  let I := q.externalInstance
  let M := q.arcs.length+1
  let width := wordSize solver.wordConstant I.encode
  let heap := dest+I.encode.length
  let next := heap+1+2^width
  let len := (requestFields I).length
  let initial := startState [mags,tape,len,dest] mem pos
  change heap+2^(width+1)+2 ≤ 2^w at hRoom
  have hHeap : heap < 2^w := by
    have hPositive := Nat.two_pow_pos (width+1)
    omega
  obtain ⟨hBits,hEncoderBound⟩ := packed_requestEncoding_bounds q hDim hData
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hWordBound : M ≤ 18*M^2 := by nlinarith only [hM,Nat.mul_le_mul_left M hM]
  have hMagnitudes : ∀ a ∈ inputMagnitudes I, a < 2^w ∧ a < 2^I.limbWidth := by
    intro a ha
    have h := packed_magnitude_bound q hDim hData a ha
    exact ⟨(h.trans hWordBound).trans_lt hWord,h.trans_lt q.rows_lt_externalRadix⟩
  obtain ⟨encoded,encodeCost,hEncoded,hStored,hFrame,hPos,_,hEncodeCost⟩ :=
    encodePackedRequest_runs (w := w) (bits := fun _ => false) (pos := pos) I hWidth hFields
      hScan hLog hField hInt hMags hTape hMagsBelow hTapeBelow hHeap (hBits.trans_lt hWord) hMagnitudes
  let before := {encoded with regs := Function.update initial.regs 4 I.encode.length}
  have hEncode : Runs w host (fun _ => false) (.call 4 encoderProc encodeArgs)
      initial .normal before (encodeCost+5) := by
    refine runs_call_iff.mpr ⟨[mags,tape,len,dest],_,.returned I.encode.length,encoded,encodeCost,
      ?_,hEncoder,hEncoded,rfl,rfl,?_⟩
    · simp [initial,startState,encodeArgs,evalArgs,Expr.eval]
    · simp [encodeArgs,argsSize,Expr.size]
      omega
  have hFresh : ZeroFrom encoded.mem heap := by
    intro a ha
    exact (hFrame a (Or.inr ha)).trans (hZero a (by dsimp [heap] at ha; omega))
  obtain ⟨values,out,solved,solveCost,hResponse,hOpt,hOut,hSolved,hOld,hTag,hWords,hValues,hZero',
    hAmountEnd,hNextFit,hSolveCost⟩ :=
    solver.packedHost_runs q hData hFeasible (pos := pos) hRunner hLoop hAmount (a := dest) (heap := heap)
      (by rfl) hStored hFresh hRoom
  let after := {solved with regs := Function.update before.regs 5 next}
  have hSolve : Runs w host (fun _ => false) (.call 5 solverProc solveArgs) before .normal after (solveCost+6) := by
    refine runs_call_iff.mpr ⟨[dest,I.encode.length,heap],_,.returned next,solved,solveCost,
      ?_,hSolver,?_,rfl,rfl,?_⟩
    · simp [before,initial,startState,solveArgs,evalArgs,Expr.eval,BinOp.eval,← show heap = dest+I.encode.length from rfl,hHeap]
    · simpa only [before,hPos] using hSolved
    · simp [solveArgs,argsSize,Expr.size]
      omega
  have hReturn : Runs w host (fun _ => false) (.ret (.reg 5)) after (.returned next) after 2 :=
    runs_ret_iff.mpr ⟨next,by simp [after,Expr.eval],rfl,rfl,rfl⟩
  have hSuffix : Runs w host (fun _ => false) (.seq (.call 5 solverProc solveArgs) (.ret (.reg 5)))
      before (.returned next) after (solveCost+9) :=
    runs_seq_iff.mpr (Or.inr ⟨after,_,_,hSolve,hReturn,by omega⟩)
  refine ⟨values,out,after,encodeCost+solveCost+15,hResponse,hOpt,hOut,?_,?_,?_,hTag,hWords,hValues,hZero',
    hAmountEnd,hNextFit,?_,?_,?_,?_,?_,?_⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨before,_,_,hEncode,hSuffix,by omega⟩)
  · intro j hj
    exact (hOld j (by dsimp [heap]; omega)).trans (hFrame j (Or.inl hj))
  · intro i hi
    have hIndex : i < I.encode.length := hi
    exact (hOld (dest+i) (Nat.add_lt_add_left hIndex dest)).trans (hStored i hi)
  · exact runs_seq_iff.mpr (Or.inr ⟨before,_,_,hEncode,hSolve,by omega⟩)
  · simp [after,before,initial,startState]
  · simp [after,before,initial,startState]
  · simp [after,before,I]
  · simp [after,next,heap,width,I]
  · change encodeCost+solveCost+15 ≤ runnerScale solver.program*
      ((solver.solve q).2+I.encode.length+width+1)+36*q.arcs.length+95+6*M*(26*Nat.log 2 M+111)
    have hBound : encodeCost ≤ 53+6*M*(26*Nat.log 2 M+111) := hEncodeCost.trans hEncoderBound
    change solveCost ≤ runnerScale solver.program*((solver.solve q).2+I.encode.length+width+1)+
      36*q.arcs.length+27 at hSolveCost
    omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
