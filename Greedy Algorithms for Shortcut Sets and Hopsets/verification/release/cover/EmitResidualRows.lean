import EmitResidualRow

namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM PriceInput

def splitRowTape {n : ℕ} (rows : List (BoundedArc n)) : List ℕ :=
  rows.flatMap (fun a => fieldsInput (splitRowFields a))

def residualWords {n : ℕ} (rows : List (BoundedArc n × ℕ)) : List ℕ :=
  rows.flatMap (fun r => residualRowWords r.1 r.2)

@[simp] theorem splitRowTape_length {n : ℕ} (rows : List (BoundedArc n)) :
    (splitRowTape rows).length = 15*rows.length := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    change (fieldsInput (splitRowFields row)++splitRowTape rest).length = 15*(rest.length+1)
    rw [List.length_append,fieldsInput_length,ih]
    change 15+15*rest.length = 15*(rest.length+1)
    omega

private def nextResidual (rowProc : ℕ) : Stmt :=
  .seq (.call 2 rowProc [.reg 0,.reg 1,.reg 2])
    (.seq (.assign 0 (.bin .add (.reg 0) (.const 15)))
      (.seq (.assign 1 (.bin .add (.reg 1) (.const 1)))
        (.assign 3 (.bin .sub (.reg 3) (.const 1)))))

private def residualLoop (rowProc : ℕ) : Stmt := .loop (.reg 3) (nextResidual rowProc)

/-- The arguments are the fixed split-row tape, first solver's decoded
amounts, the destination and the number of split rows. -/
def emitResidualRows (rowProc : ℕ) : Stmt :=
  .seq (residualLoop rowProc) (.ret (.reg 2))

private theorem nextResidual_runs {n w rowProc arcProc src flow dest num amount : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State} (row : BoundedArc n)
    (hRow : host.procs[rowProc]? = some (emitResidualRow arcProc))
    (hArc : host.procs[arcProc]? = some emitResidualArc)
    (hSrc : st.regs 0 = src) (hFlow : st.regs 1 = flow) (hDest : st.regs 2 = dest)
    (hNum : st.regs 3 = num) (hCountFit : num < 2^w)
    (hSrcFit : src+15 < 2^w) (hFlowFit : flow+1 < 2^w)
    (hTape : ListAt st.mem src (fieldsInput (splitRowFields row))) (hAmount : st.mem flow = amount)
    (hFit : dest+(residualRowWords row amount).length < 2^w) :
    let out := residualRowWords row amount
    ∃ finish steps, Runs w host bits (nextResidual rowProc) st .normal finish steps ∧
      ListAt finish.mem dest out ∧
      (∀ a, a < dest ∨ dest+out.length ≤ a → finish.mem a = st.mem a) ∧
      finish.regs 0 = src+15 ∧ finish.regs 1 = flow+1 ∧ finish.regs 2 = dest+out.length ∧
      finish.regs 3 = num-1 ∧ finish.pos = st.pos ∧ steps ≤ 133 := by
  let next := dest+(residualRowWords row amount).length
  obtain ⟨emitted,cost,hEmit,hData,hFrame,hPos,hCost⟩ := emitResidualRow_runs
    (host := host) (bits := bits) (pos := st.pos) row hArc hTape hAmount hSrcFit.le hFit
  let called := {emitted with regs := Function.update st.regs 2 next}
  have hCall : Runs w host bits (.call 2 rowProc [.reg 0,.reg 1,.reg 2])
      st .normal called (cost+4) := by
    refine runs_call_iff.mpr ⟨[src,flow,dest],_,.returned next,emitted,cost,
      by simp [evalArgs,Expr.eval,hSrc,hFlow,hDest],hRow,hEmit,rfl,rfl,?_⟩
    simp [argsSize,Expr.size]
    omega
  let moved := Function.update (Function.update called.regs 0 (src+15)) 1 (flow+1)
  let finish := {called with regs := Function.update moved 3 (num-1)}
  have hFifteen : 15 < 2^w := by omega
  have hOne : 1 < 2^w := by omega
  have hDec : num-1 < 2^w := by omega
  have hAdvance : Runs w host bits
      (.seq (.assign 0 (.bin .add (.reg 0) (.const 15)))
        (.seq (.assign 1 (.bin .add (.reg 1) (.const 1)))
          (.assign 3 (.bin .sub (.reg 3) (.const 1))))) called .normal finish 14 := by
    exact ⟨4,by simp [exec,Expr.eval,Expr.size,BinOp.eval,called,finish,moved,
      hSrc,hFlow,hNum,hFifteen,hSrcFit,hOne,hFlowFit,hDec]⟩
  refine ⟨finish,cost+19,?_,hData,hFrame,?_,?_,?_,?_,hPos,by omega⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨called,cost+4,14,hCall,hAdvance,by omega⟩)
  all_goals simp [finish,moved,called,next]

private theorem residualLoop_runs {n w rowProc arcProc : ℕ} {host : Program} {bits : ℕ → Bool}
    (rows : List (BoundedArc n × ℕ))
    (hRow : host.procs[rowProc]? = some (emitResidualRow arcProc))
    (hArc : host.procs[arcProc]? = some emitResidualArc) {st : State} {src flow dest : ℕ}
    (hSrc : st.regs 0 = src) (hFlow : st.regs 1 = flow) (hDest : st.regs 2 = dest)
    (hNum : st.regs 3 = rows.length)
    (hTape : ListAt st.mem src (splitRowTape (rows.map Prod.fst)))
    (hAmounts : ListAt st.mem flow (rows.map Prod.snd))
    (hOldTape : src+15*rows.length ≤ dest) (hOldFlow : flow+rows.length ≤ dest)
    (hFit : dest+(residualWords rows).length < 2^w) :
    ∃ finish steps, Runs w host bits (residualLoop rowProc) st .normal finish steps ∧
      ListAt finish.mem dest (residualWords rows) ∧
      (∀ a, a < dest ∨ dest+(residualWords rows).length ≤ a → finish.mem a = st.mem a) ∧
      finish.regs 2 = dest+(residualWords rows).length ∧ finish.pos = st.pos ∧
      steps ≤ 135*rows.length+2 := by
  induction rows generalizing st src flow dest with
  | nil =>
    refine ⟨st,2,?_,listAt_nil _ _,fun _ _ => rfl,by simpa [residualWords] using hDest,rfl,by omega⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simpa [Expr.eval] using hNum,rfl,rfl,rfl⟩)
  | cons entry rest ih =>
    let fst := residualRowWords entry.1 entry.2
    let tail := residualWords rest
    have hOut : residualWords (entry::rest) = fst++tail := rfl
    rw [hOut,List.length_append] at hFit
    simp only [List.length_cons] at hOldTape hOldFlow
    obtain ⟨hEntry,hRemaining⟩ := listAt_append.mp (show ListAt st.mem src
      (fieldsInput (splitRowFields entry.1)++splitRowTape (rest.map Prod.fst)) from hTape)
    change ListAt st.mem (src+15) (splitRowTape (rest.map Prod.fst)) at hRemaining
    obtain ⟨hAmount,hRestAmounts⟩ := listAt_cons.mp (show ListAt st.mem flow
      (entry.2::rest.map Prod.snd) from hAmounts)
    obtain ⟨mid,cost,hStep,hFirst,hFrame,hNextSrc,hNextFlow,hNextDest,hNextNum,hPos,hCost⟩ :=
      nextResidual_runs (w := w) (rowProc := rowProc) (bits := bits) entry.1 hRow hArc hSrc hFlow hDest hNum
        (by rw [List.length_cons]; omega) (by omega) (by omega) hEntry hAmount
        (by change dest+fst.length < 2^w; omega)
    have hRestTape : ListAt mid.mem (src+15) (splitRowTape (rest.map Prod.fst)) := by
      intro i hi
      rw [splitRowTape_length,List.length_map] at hi
      exact (hFrame _ (Or.inl (by omega))).trans (hRemaining i (by simpa using hi))
    have hAmountsTail : ListAt mid.mem (flow+1) (rest.map Prod.snd) := by
      intro i hi
      rw [List.length_map] at hi
      exact (hFrame _ (Or.inl (by omega))).trans (hRestAmounts i (by simpa using hi))
    have hRecNum : mid.regs 3 = rest.length := by rw [hNextNum,List.length_cons]; omega
    obtain ⟨finish,restCost,hRun,hData,hTailFrame,hFinal,hFinalPos,hRestCost⟩ :=
      ih hNextSrc hNextFlow hNextDest hRecNum hRestTape hAmountsTail
        (by omega) (by omega)
        (by change dest+fst.length+tail.length < 2^w; omega)
    refine ⟨finish,cost+restCost+2,?_,?_,?_,?_,hFinalPos.trans hPos,?_⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨(entry::rest).length,mid,cost,restCost,
        by simp [Expr.eval,hNum],by simp,hStep,hRun,by simp [Expr.size]; omega⟩))
    · rw [hOut,listAt_append]
      refine ⟨?_,hData⟩
      intro i hi
      exact (hTailFrame _ (Or.inl (Nat.add_lt_add_left hi _))).trans (hFirst i hi)
    · intro i hi
      rw [hOut,List.length_append] at hi
      change ∀ a, a < dest ∨ dest+fst.length ≤ a → mid.mem a = st.mem a at hFrame
      change ∀ a, a < dest+fst.length ∨ dest+fst.length+tail.length ≤ a → finish.mem a = mid.mem a at hTailFrame
      exact (hTailFrame i (by omega)).trans (hFrame i (by omega))
    · rw [hOut,List.length_append]
      change finish.regs 2 = dest+fst.length+tail.length at hFinal
      omega
    · simp only [List.length_cons]
      omega

/-- Generate the actual residual tape by scanning the original split
rows and the first solver's literal decoded vector in lockstep. -/
theorem emitResidualRows_runs {n w rowProc arcProc src flow dest pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} (rows : List (BoundedArc n × ℕ))
    (hRow : host.procs[rowProc]? = some (emitResidualRow arcProc))
    (hArc : host.procs[arcProc]? = some emitResidualArc)
    (hTape : ListAt mem src (splitRowTape (rows.map Prod.fst)))
    (hAmounts : ListAt mem flow (rows.map Prod.snd))
    (hOldTape : src+15*rows.length ≤ dest) (hOldFlow : flow+rows.length ≤ dest)
    (hFit : dest+(residualWords rows).length < 2^w) :
    ∃ finish steps, Runs w host bits (emitResidualRows rowProc)
      (startState [src,flow,dest,rows.length] mem pos)
        (.returned (dest+(residualWords rows).length)) finish steps ∧
      ListAt finish.mem dest (residualWords rows) ∧
      (∀ a, a < dest ∨ dest+(residualWords rows).length ≤ a → finish.mem a = mem a) ∧
      finish.pos = pos ∧ steps ≤ 135*rows.length+5 := by
  let initial := startState [src,flow,dest,rows.length] mem pos
  obtain ⟨finish,steps,hRun,hOutput,hFrame,hFinal,hPos,hCost⟩ :=
    residualLoop_runs (st := initial) (bits := bits) rows hRow hArc
      (by simp [initial,startState]) (by simp [initial,startState])
      (by simp [initial,startState]) (by simp [initial,startState]) hTape hAmounts hOldTape hOldFlow hFit
  have hRet : Runs w host bits (.ret (.reg 2)) finish (.returned (dest+(residualWords rows).length))
      finish 2 := runs_ret_iff.mpr ⟨_,by simp [Expr.eval,hFinal],rfl,rfl,rfl⟩
  exact ⟨finish,steps+3,runs_seq_iff.mpr (Or.inr ⟨finish,steps,2,hRun,hRet,by omega⟩),
    hOutput,hFrame,hPos,by omega⟩

end GreedyShortcuts.ChainCoverFlow.WordCodec
