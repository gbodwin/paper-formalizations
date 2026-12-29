import SolverWordCapacity
import DecodeWordStep
import WordRAM.Link
import WordRAM.Logic

/-! One physical WordRAM call parses the row count, invokes the pinned
guest runner, and decodes its reply into the same allocated region. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput

private def offsetRegister (r k : ℕ) : Expr := .bin .add (.reg r) (.const k)

private def runnerArgs : List Expr := [.reg 0, .reg 1, .reg 2]

private def replyArgs : List Expr :=
  [offsetRegister 2 2, .bin .add (offsetRegister 2 1) (.load (.reg 2)), .reg 5]

/-- The inputs are the address and length of the already encoded request
and a fresh heap pointer. The result is the next fresh heap pointer. -/
def solveDecodeBody (runnerProc loopProc : ℕ) : Stmt :=
  .seq (.assign 5 (.load (offsetRegister 0 2)))
    (.seq (.call 4 runnerProc runnerArgs)
      (.seq (.call 6 loopProc replyArgs) (.ret (.reg 4))))

/-- Relocate the solver call, execute the decoder in that very program,
and leave the original input and future fresh memory intact. The packed
amounts follow the untouched length-prefixed encoded answer. -/
theorem WordRAMCostedSolver.packedHost_runs (solver : WordRAMCostedSolver) {n : ℕ}
    (q : Request n) (hData : q.DataBound (q.arcs.length+1) 1)
    (hFeas : ∃ amounts : q.Amounts, q.RowsFeasible amounts)
    {w a heap pos runnerProc loopProc amountProc : ℕ} {host : Program} {mem : ℕ → ℕ}
    (hRunner : host.HasAt runnerProc (runner solver.program solver.wordConstant runnerProc))
    (hLoop : host.procs[loopProc]? = some (decodeAmountsLoop amountProc))
    (hAmount : host.procs[amountProc]? = some decodeAmount)
    (hOld : a + q.externalInstance.encode.length ≤ heap)
    (hInput : ListAt mem a q.externalInstance.encode) (hZero : ZeroFrom mem heap)
    (hRoom : heap + 2^(wordSize solver.wordConstant q.externalInstance.encode+1)+2 ≤ 2^w) :
    let I := q.externalInstance
    let guestWidth := wordSize solver.wordConstant I.encode
    let next := heap+1+2^guestWidth
    ∃ values out finish cost,
      (solver.solve q).1 = some values ∧ q.ReturnedOptimum values ∧
      out = 1 :: amountsWords I.limbWidth values ∧
      Runs w host (fun _ => false) (solveDecodeBody runnerProc loopProc)
        (startState [a,I.encode.length,heap] mem pos) (.returned next) finish cost ∧
      (∀ j < heap, finish.mem j = mem j) ∧
      finish.mem heap = out.length ∧ ListAt finish.mem (heap+1) out ∧
      ListAt finish.mem (heap+1+out.length) values ∧ ZeroFrom finish.mem next ∧
      heap+1+out.length+values.length < next ∧ next < 2^w ∧
      cost ≤ runnerScale solver.program * ((solver.solve q).2 + I.encode.length + guestWidth + 1)
        + 36*q.arcs.length+27 := by
  let I := q.externalInstance
  let guestWidth := wordSize solver.wordConstant I.encode
  let next := heap+1+2^guestWidth
  change heap + 2^(guestWidth+1)+2 ≤ 2^w at hRoom
  have hDouble : 2^(guestWidth+1) = 2^guestWidth+2^guestWidth := by
    rw [Nat.pow_succ]; omega
  have hPositive : 0 < 2^guestWidth := Nat.two_pow_pos _
  have hNext : next < 2^w := by
    dsimp only [next]
    omega
  have hOne : 1 < 2^w := by omega
  have hTwo : 2 < 2^w := by omega
  have hHeap1 : heap+1 < 2^w := by omega
  have hHeap2 : heap+2 < 2^w := by omega
  obtain ⟨out,hRun,hCorrect,hResponse,_⟩ := solver.realization q
  obtain ⟨values,hEncoding,hOpt⟩ := q.externalAnswer_to_packed hFeas hCorrect
  have hLength : values.length = q.arcs.length := by
    obtain ⟨amounts,rfl,_⟩ := hOpt
    simp [Request.serialize]
  rw [hEncoding,q.readExternalAnswer_canonical values hLength] at hResponse
  let words := amountsWords I.limbWidth values
  have hWords : out = 1 :: words := hEncoding
  have hBound := q.externalOutput_words hData hFeas hCorrect
  have hBuffer := solver.packedOutputBuffer_fits q
  change 1+4*q.arcs.length < 2^guestWidth at hBuffer
  let dest := heap+1+out.length
  have hEnd : dest+values.length < next := by
    dsimp only [dest,next]
    omega
  have hDest : dest < 2^w := by omega
  have hFit : dest+values.length < 2^w := by omega
  have hLimb : ∀ z ∈ values, z < 2^I.limbWidth := by
    intro z hz
    obtain ⟨amounts,rfl,hAmounts⟩ := hOpt
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    have hi : q.atRow i ∈ q.arcs := List.getElem_mem i.isLt
    exact ((hAmounts.1.1 i).trans (hData.capacity _ hi)).trans_lt q.rows_lt_externalRadix
  have hGuest : RunsTo guestWidth solver.program I.encode
      (subBits w guestWidth pos (fun _ => false)) out (solver.solve q).2 := hRun
  obtain ⟨body,outcome,runnerEnd,runnerCost,hProc,hRunnerBody,hReturned,hTag,hOut,hLow,
    hFresh,hRunnerCost⟩ := runner_spec (ω := fun _ => false) (pos := pos) hRunner hOld rfl
      hInput hZero hRoom hGuest
  change outcome.value = next at hReturned
  change ZeroFrom runnerEnd.mem next at hFresh
  have hHeaderSize : 2 < I.encode.length := by simp [MinCostFlow.Instance.encode]
  have hHeader : mem (a+2) = q.arcs.length := by
    have hRowCount := hInput 2 hHeaderSize
    have hRowCount' : mem (a+2) = I.edges.length := by
      simpa [I,MinCostFlow.Instance.encode,MinCostFlow.Instance.m] using hRowCount
    exact hRowCount'.trans q.externalInstance_rows
  have hHeaderAddr : a+2 < 2^w := by omega
  let initial := startState [a,I.encode.length,heap] mem pos
  let before := {initial with regs := Function.update initial.regs 5 q.arcs.length}
  have hRead : Runs w host (fun _ => false) (.assign 5 (.load (offsetRegister 0 2)))
      initial .normal before 5 := by
    refine runs_assign_iff.mpr ⟨q.arcs.length,?_,rfl,rfl,rfl⟩
    simp [initial,startState,offsetRegister,Expr.eval,BinOp.eval,hTwo,hHeaderAddr,hHeader]
  let after := {runnerEnd with regs := Function.update before.regs 4 next}
  have hCall : Runs w host (fun _ => false) (.call 4 runnerProc runnerArgs)
      before .normal after (runnerCost+4) := by
    refine runs_call_iff.mpr ⟨[a,I.encode.length,heap],body,outcome,runnerEnd,runnerCost,
      ?_,hProc,hRunnerBody,rfl,?_,?_⟩
    · simp [before,initial,startState,runnerArgs,evalArgs,Expr.eval]
    · simp only [after,hReturned]
    · simp [runnerArgs,argsSize,Expr.size]; omega
  have hAmountMem : Stores runnerEnd.mem (heap+2) words := by
    intro i hi
    have hCanonical : ListAt runnerEnd.mem (heap+1) (1::words) := hWords ▸ hOut
    have hLookup := hCanonical (i+1) (by simp; omega)
    rw [show heap+1+(i+1) = heap+2+i by omega] at hLookup
    exact hLookup
  have hSeparate : heap+2+words.length ≤ dest := by simp [dest,hWords]; omega
  let decoderStart := startState [heap+2,dest,q.arcs.length] runnerEnd.mem runnerEnd.pos
  obtain ⟨decoded,decodeCost,hDecoded,hStored,hFrame,_,_,_,hDecodeCost⟩ :=
    decodeAmountsLoop_exec (p := host) (ω := fun _ => false) (fuel := values.length+7)
      hAmount values (st := decoderStart) (src := heap+2) (dst := dest)
      (by simp [decoderStart,startState]) (by simp [decoderStart,startState])
      (by simp [decoderStart,startState,hLength]) hLimb hAmountMem hSeparate hFit le_rfl
  let finish := {decoded with regs := Function.update after.regs 6 0}
  have hArgs : evalArgs w after replyArgs = some [heap+2,dest,q.arcs.length] := by
    simp [after,before,initial,startState,replyArgs,offsetRegister,evalArgs,Expr.eval,BinOp.eval,
      hOne,hTwo,hHeap1,hHeap2,hTag,← show dest = heap+1+out.length from rfl,hDest]
  have hDecodeCall : Runs w host (fun _ => false) (.call 6 loopProc replyArgs) after .normal
      finish (decodeCost+11) := by
    refine runs_call_iff.mpr ⟨[heap+2,dest,q.arcs.length],decodeAmountsLoop amountProc,.normal,
      decoded,decodeCost,hArgs,hLoop,⟨_,hDecoded⟩,rfl,rfl,?_⟩
    simp [replyArgs,offsetRegister,argsSize,Expr.size]; omega
  have hRet : Runs w host (fun _ => false) (.ret (.reg 4)) finish (.returned next) finish 2 := by
    exact runs_ret_iff.mpr ⟨next,by simp [finish,after,Expr.eval],rfl,rfl,rfl⟩
  have hSuffix : Runs w host (fun _ => false) (.seq (.call 6 loopProc replyArgs) (.ret (.reg 4)))
      after (.returned next) finish (decodeCost+14) :=
    runs_seq_iff.mpr (Or.inr ⟨finish,_,_,hDecodeCall,hRet,by omega⟩)
  have hCalls : Runs w host (fun _ => false)
      (.seq (.call 4 runnerProc runnerArgs) (.seq (.call 6 loopProc replyArgs) (.ret (.reg 4))))
      before (.returned next) finish (runnerCost+decodeCost+19) :=
    runs_seq_iff.mpr (Or.inr ⟨after,_,_,hCall,hSuffix,by omega⟩)
  refine ⟨values,out,finish,runnerCost+decodeCost+25,hResponse,hOpt,hWords,
    runs_seq_iff.mpr (Or.inr ⟨before,_,_,hRead,hCalls,by omega⟩),?_,?_,?_,hStored,?_,hEnd,hNext,?_⟩
  · intro j hj
    exact (hFrame j (Or.inl (by dsimp only [dest]; omega))).trans (hLow j hj)
  · exact (hFrame heap (Or.inl (by dsimp only [dest]; omega))).trans hTag
  · intro i hi
    exact (hFrame (heap+1+i) (Or.inl (by dsimp only [dest]; omega))).trans (hOut i hi)
  · intro j hj
    exact (hFrame j (Or.inr (hEnd.le.trans hj))).trans (hFresh j hj)
  · rw [hLength] at hDecodeCost
    omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
