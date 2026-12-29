import EmitResidualArc
import PackedRequestBridge

namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM PriceInput

/-- The five fields of a split request row, before variable-length encoding. -/
def splitRowFields {n : ℕ} (a : BoundedArc n) : List PackedField :=
  [.unsigned a.arc.tail.val,.unsigned a.arc.head.val,.signed 0,.signed a.limit,.signed a.arc.cost]

def forwardResidualWords {n : ℕ} (a : BoundedArc n) (amount : ℕ) : List ℕ :=
  if amount < a.limit then residualArcWords a.arc.tail.val a.arc.head.val a.arc.cost else []

def reverseResidualWords {n : ℕ} (a : BoundedArc n) (amount : ℕ) : List ℕ :=
  if 0 < amount then residualArcWords a.arc.head.val a.arc.tail.val (-a.arc.cost) else []

/-- The literal order agrees with `residualArcs`: forward, then backward. -/
def residualRowWords {n : ℕ} (a : BoundedArc n) (amount : ℕ) : List ℕ :=
  forwardResidualWords a amount ++ reverseResidualWords a amount

private def sourceAt (i : ℕ) : Expr := .load (.bin .add (.reg 0) (.const i))

private def loadResidualInputs : Stmt :=
  .seq (.assign 3 (sourceAt 1))
    (.seq (.assign 4 (sourceAt 4))
      (.seq (.assign 5 (sourceAt 10))
        (.seq (.assign 6 (sourceAt 13))
          (.seq (.assign 7 (sourceAt 14)) (.assign 8 (.load (.reg 1)))))))

private def forwardTest : Expr := .bin .lt (.reg 8) (.reg 5)
private def forwardArgs : List Expr := [.reg 2,.reg 3,.reg 4,.reg 6,.reg 7]
private def reverseSign : Expr :=
  .bin .mul (.bin .lt (.const 0) (.reg 6)) (.bin .sub (.const 1) (.reg 7))
private def reverseArgs : List Expr := [.reg 2,.reg 4,.reg 3,.reg 6,reverseSign]
private def forwardCode (proc : ℕ) : Stmt := .cond forwardTest (.call 2 proc forwardArgs) .nop
private def reverseCode (proc : ℕ) : Stmt := .cond (.reg 8) (.call 2 proc reverseArgs) .nop
private def emitResidualDirections (proc : ℕ) : Stmt :=
  .seq (forwardCode proc) (.seq (reverseCode proc) (.ret (.reg 2)))

/-- Read one fixed split row and its decoded amount, then emit its live
directions. The arguments are the field tape, amount address and destination. -/
def emitResidualRow (proc : ℕ) : Stmt := .seq loadResidualInputs (emitResidualDirections proc)

private theorem emitResidualDirections_runs {n w proc dest amount : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State} (a : BoundedArc n)
    (hProc : host.procs[proc]? = some emitResidualArc) (hDest : st.regs 2 = dest)
    (hTail : st.regs 3 = a.arc.tail.val) (hHead : st.regs 4 = a.arc.head.val)
    (hCapacity : st.regs 5 = a.limit) (hCost : st.regs 6 = a.arc.cost.natAbs)
    (hSign : st.regs 7 = (if a.arc.cost < 0 then 1 else 0)) (hAmount : st.regs 8 = amount)
    (hWord : 1 < 2^w) (hFit : dest+(residualRowWords a amount).length < 2^w) :
    ∃ finish steps, Runs w host bits (emitResidualDirections proc) st
        (.returned (dest+(residualRowWords a amount).length)) finish steps ∧
      ListAt finish.mem dest (residualRowWords a amount) ∧
      (∀ i, i < dest ∨ dest+(residualRowWords a amount).length ≤ i → finish.mem i = st.mem i) ∧
      finish.pos = st.pos ∧ steps ≤ 80 := by
  let left := forwardResidualWords a amount
  let right := reverseResidualWords a amount
  have hCombined : residualRowWords a amount = left++right := rfl
  rw [hCombined,List.length_append] at hFit
  have hLeftRoom : dest+left.length < 2^w := by omega
  have hValue : forwardTest.eval w st = some (if amount < a.limit then 1 else 0) := by
    have hFitBit : (if amount < a.limit then 1 else 0 : ℕ) < 2^w := by split <;> omega
    simp [forwardTest,Expr.eval,BinOp.eval,hCapacity,hAmount,hFitBit]
  have hFArgs : evalArgs w st forwardArgs = some
      [dest,a.arc.tail.val,a.arc.head.val,a.arc.cost.natAbs,if a.arc.cost < 0 then 1 else 0] := by
    simp [forwardArgs,evalArgs,Expr.eval,hDest,hTail,hHead,hCost,hSign]
  have hForward : (if (if amount < a.limit then 1 else 0 : ℕ) = 0 then [] else
      residualArcWords a.arc.tail.val a.arc.head.val a.arc.cost) = left := by
    by_cases h : amount < a.limit <;> simp [left,forwardResidualWords,h]
  obtain ⟨mid,steps₁,hForRun,hForData,hForFrame,hRegs,hForPos,hFirst⟩ := emitResidualArcIf_runs
    (bits := bits) a.arc.cost hProc hDest hValue hFArgs (hForward.symm ▸ hLeftRoom)
  rw [hForward] at hForData hForFrame hRegs
  have hMidDest : mid.regs 2 = dest+left.length := by simp [hRegs]
  have hReverse : (if amount = 0 then [] else
      residualArcWords a.arc.head.val a.arc.tail.val (-a.arc.cost)) = right := by
    by_cases h : amount = 0
    · simp [right,reverseResidualWords,h]
    · simp [right,reverseResidualWords,h,Nat.pos_of_ne_zero h]
  have hRArgs : evalArgs w mid reverseArgs = some
      [dest+left.length,a.arc.head.val,a.arc.tail.val,(-a.arc.cost).natAbs,
        if -a.arc.cost < 0 then 1 else 0] := by
    have hWordZero : (0:ℕ) < 2^w := by omega
    by_cases hZero : a.arc.cost = 0
    · simp [reverseArgs,reverseSign,evalArgs,Expr.eval,BinOp.eval,hRegs,hHead,hTail,hCost,hSign,
        hWord,hWordZero,hZero]
    by_cases hNegative : a.arc.cost < 0
    · have hNotPositive : ¬ 0 < a.arc.cost := by omega
      simp [reverseArgs,reverseSign,evalArgs,Expr.eval,BinOp.eval,hRegs,hHead,hTail,hCost,hSign,
        hWord,hWordZero,hZero,hNegative,hNotPositive]
    · have hPositive : 0 < a.arc.cost := by omega
      simp [reverseArgs,reverseSign,evalArgs,Expr.eval,BinOp.eval,hRegs,hHead,hTail,hCost,hSign,
        hWord,hWordZero,hZero,hNegative,hPositive]
  have hRRoom : dest+left.length+right.length < 2^w := by omega
  obtain ⟨finish,steps₂,hRevRun,hRevData,hRevFrame,hFinalRegs,hRevPos,hSecond⟩ := emitResidualArcIf_runs
    (bits := bits) (condition := .reg 8) (value := amount) (-a.arc.cost) hProc hMidDest
    (by simp [Expr.eval,hRegs,hAmount]) hRArgs
    (hReverse.symm ▸ hRRoom)
  rw [hReverse] at hRevData hRevFrame hFinalRegs
  let next := dest+(residualRowWords a amount).length
  have hNext : finish.regs 2 = next := by
    simp [hFinalRegs,next,hCombined,Nat.add_assoc]
  have hRet : Runs w host bits (.ret (.reg 2)) finish (.returned next) finish 2 :=
    runs_ret_iff.mpr ⟨next,by simp [Expr.eval,hNext],rfl,rfl,rfl⟩
  have hRevRet : Runs w host bits (.seq (reverseCode proc) (.ret (.reg 2)))
      mid (.returned next) finish (steps₂+3) :=
    runs_seq_iff.mpr (Or.inr ⟨finish,steps₂,2,hRevRun,hRet,by omega⟩)
  refine ⟨finish,steps₁+steps₂+4,?_,?_,?_,hRevPos.trans hForPos,?_⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨mid,steps₁,steps₂+3,hForRun,hRevRet,by omega⟩)
  · rw [hCombined,listAt_append]
    refine ⟨?_,hRevData⟩
    intro i hi
    exact (hRevFrame _ (Or.inl (Nat.add_lt_add_left hi _))).trans (hForData i hi)
  · intro i hi
    rw [hCombined,List.length_append] at hi
    exact (hRevFrame i (by omega)).trans (hForFrame i (by omega))
  · simp [forwardArgs,forwardTest,reverseArgs,reverseSign,Expr.size,argsSize] at hFirst hSecond
    omega

/-- The executed row operation uses the actual split field tape and the
amount word at its assigned address. It writes at most two residual records. -/
theorem emitResidualRow_runs {n w proc src flow dest amount pos : ℕ} {host : Program}
    {bits : ℕ → Bool} {mem : ℕ → ℕ} (a : BoundedArc n)
    (hProc : host.procs[proc]? = some emitResidualArc)
    (hInput : ListAt mem src (fieldsInput (splitRowFields a))) (hFlow : mem flow = amount)
    (hSrc : src+15 ≤ 2^w) (hFit : dest+(residualRowWords a amount).length < 2^w) :
    ∃ finish steps, Runs w host bits (emitResidualRow proc) (startState [src,flow,dest] mem pos)
        (.returned (dest+(residualRowWords a amount).length)) finish steps ∧
      ListAt finish.mem dest (residualRowWords a amount) ∧
      (∀ i, i < dest ∨ dest+(residualRowWords a amount).length ≤ i → finish.mem i = mem i) ∧
      finish.pos = pos ∧ steps ≤ 114 := by
  let sign : ℕ := if a.arc.cost < 0 then 1 else 0
  let initial := startState [src,flow,dest] mem pos
  let loaded := {initial with regs := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update initial.regs 3 a.arc.tail.val) 4 a.arc.head.val) 5 a.limit)
    6 a.arc.cost.natAbs) 7 sign) 8 amount}
  have hTail : mem (src+1) = a.arc.tail.val := by
    simpa [fieldsInput,splitRowFields,PackedField.inputWords] using hInput 1 (by simp [splitRowFields])
  have hHead : mem (src+4) = a.arc.head.val := by
    simpa [fieldsInput,splitRowFields,PackedField.inputWords] using hInput 4 (by simp [splitRowFields])
  have hCapacity : mem (src+10) = a.limit := by
    simpa [fieldsInput,splitRowFields,PackedField.inputWords] using hInput 10 (by simp [splitRowFields])
  have hCost : mem (src+13) = a.arc.cost.natAbs := by
    simpa [fieldsInput,splitRowFields,PackedField.inputWords] using hInput 13 (by simp [splitRowFields])
  have hSign : mem (src+14) = sign := by
    simpa [fieldsInput,splitRowFields,PackedField.inputWords,sign] using hInput 14 (by simp [splitRowFields])
  have hW₁ : 1 < 2^w := by omega
  have hW₄ : 4 < 2^w := by omega
  have hW₁₀ : 10 < 2^w := by omega
  have hW₁₃ : 13 < 2^w := by omega
  have hW₁₄ : 14 < 2^w := by omega
  have hAt₁ : src+1 < 2^w := by omega
  have hAt₄ : src+4 < 2^w := by omega
  have hAt₁₀ : src+10 < 2^w := by omega
  have hAt₁₃ : src+13 < 2^w := by omega
  have hAt₁₄ : src+14 < 2^w := by omega
  have hLoad : Runs w host bits loadResidualInputs initial .normal loaded 33 := by
    refine ⟨8,?_⟩
    simp [loadResidualInputs,sourceAt,exec,initial,startState,loaded,sign,Expr.eval,BinOp.eval,Expr.size,
      hW₁,hW₄,hW₁₀,hW₁₃,hW₁₄,hAt₁,hAt₄,hAt₁₀,hAt₁₃,hAt₁₄,hTail,hHead,hCapacity,hCost,hSign,hFlow]
  obtain ⟨finish,cost,hRun,hData,hFrame,hPos,hBound⟩ :=
    emitResidualDirections_runs (st := loaded) (bits := bits) a hProc
      (by simp [loaded,initial,startState]) (by simp [loaded]) (by simp [loaded])
      (by simp [loaded]) (by simp [loaded]) (by simp [loaded,sign]) (by simp [loaded]) hW₁ hFit
  refine ⟨finish,cost+34,?_,hData,hFrame,hPos,by omega⟩
  exact runs_seq_iff.mpr (Or.inr ⟨loaded,33,cost,hLoad,hRun,by omega⟩)

end GreedyShortcuts.ChainCoverFlow.WordCodec
