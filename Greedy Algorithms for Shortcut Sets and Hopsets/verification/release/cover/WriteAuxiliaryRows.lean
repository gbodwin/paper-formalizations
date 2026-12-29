import WriteAuxiliaryArc

namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM PriceInput FlowPriceTransport SparseInput

def rowMagnitudes {n : ℕ} (rows : List (BoundedArc n)) : List ℕ :=
  rows.flatMap (fun a => (splitRowFields a).map PackedField.magnitude)

@[simp] theorem rowMagnitudes_length {n : ℕ} (rows : List (BoundedArc n)) :
    (rowMagnitudes rows).length = 5*rows.length := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    change ((splitRowFields a).map PackedField.magnitude++rowMagnitudes rest).length = 5*(rest.length+1)
    rw [List.length_append,List.length_map,ih]
    change 5+5*rest.length = 5*(rest.length+1)
    omega

private def advance (r n : ℕ) : Stmt := .assign r (.bin .add (.reg r) (.const n))

private def advanceRow (stride : ℕ) : Stmt :=
  .seq (advance 0 15) (.seq (advance 1 5) (.seq (advance 2 stride)
    (.assign 4 (.bin .sub (.reg 4) (.const 1)))))

private def rowStep (proc stride : ℕ) : Stmt :=
  .seq (.call 5 proc [.reg 0,.reg 1,.reg 2,.reg 3]) (advanceRow stride)

/-- Registers hold the tape destination, magnitude destination, row cursor,
common capacity and remaining row count. -/
def writeAuxiliaryRows (rowProc stride : ℕ) : Stmt := .loop (.reg 4) (rowStep rowProc stride)

private theorem writeRows_runs {n w rowProc stride cap rowBudget : ℕ} {host : Program}
    {bits : ℕ → Bool} {body : Stmt} (hProc : host.procs[rowProc]? = some body)
    (Ready : (ℕ → ℕ) → ℕ → List (BoundedArc n) → Prop)
    (hRead : ∀ mem src pos t m row rest, Ready mem src (row::rest) → src+stride ≤ 2^w →
      t+15 ≤ 2^w → m+5 ≤ t → ∃ st cost,
        Runs w host bits body (startState [t,m,src,cap] mem pos) .normal st cost ∧
        ListAt st.mem t (fieldsInput (splitRowFields row)) ∧
        ListAt st.mem m ((splitRowFields row).map PackedField.magnitude) ∧
        (∀ i, (i < t ∨ t+15 ≤ i) → (i < m ∨ m+5 ≤ i) → st.mem i = mem i) ∧
        st.pos = pos ∧ cost ≤ rowBudget)
    (hTail : ∀ mem mem' src row rest, Ready mem src (row::rest) →
      (∀ i < src+stride*(rest.length+1),mem' i = mem i) → Ready mem' (src+stride) rest)
    (rows : List (BoundedArc n)) {st : State} {src tape mags : ℕ}
    (hT : st.regs 0 = tape) (hM : st.regs 1 = mags) (hSrc : st.regs 2 = src)
    (hCap : st.regs 3 = cap) (hNum : st.regs 4 = rows.length)
    (hReady : Ready st.mem src rows) (hSrcBelow : src+stride*rows.length ≤ mags)
    (hMagBelow : mags+5*rows.length ≤ tape) (hFit : tape+15*rows.length < 2^w) :
    ∃ finish cost, Runs w host bits (writeAuxiliaryRows rowProc stride) st .normal finish cost ∧
      ListAt finish.mem tape (splitRowTape rows) ∧ ListAt finish.mem mags (rowMagnitudes rows) ∧
      (∀ i, (i < tape ∨ tape+15*rows.length ≤ i) →
        (i < mags ∨ mags+5*rows.length ≤ i) → finish.mem i = st.mem i) ∧
      finish.pos = st.pos ∧ cost ≤ (rowBudget+27)*rows.length+2 := by
  induction rows generalizing st src tape mags with
  | nil =>
    refine ⟨st,2,?_,listAt_nil _ _,listAt_nil _ _,fun _ _ _ => rfl,rfl,by omega⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simpa [Expr.eval] using hNum,rfl,rfl,rfl⟩)
  | cons row rest ih =>
    have hLen : (row::rest).length = rest.length+1 := rfl
    rw [hLen] at hSrcBelow hMagBelow hFit
    have hSpan : stride*(rest.length+1) = stride*rest.length+stride := Nat.mul_succ _ _
    have hAdvanceSrc : src+stride < 2^w := by omega
    have hAdvanceTape : tape+15 < 2^w := by omega
    have hAdvanceMags : mags+5 < 2^w := by omega
    have hStride : stride < 2^w := by omega
    have hFifteen : 15 < 2^w := by omega
    have hFive : 5 < 2^w := by omega
    have hOne : 1 < 2^w := by omega
    have hCount : rest.length < 2^w := by omega
    obtain ⟨packed,rowCost,hPack,hTape,hMags,hFrame,hPos,hCost⟩ :=
      hRead st.mem src st.pos tape mags row rest hReady hAdvanceSrc.le hAdvanceTape.le (by omega)
    let after := {packed with regs := Function.update st.regs 5 0}
    have hCall : Runs w host bits (.call 5 rowProc [.reg 0,.reg 1,.reg 2,.reg 3])
        st .normal after (rowCost+5) := by
      refine runs_call_iff.mpr ⟨[tape,mags,src,cap],body,.normal,packed,rowCost,
        by simp [evalArgs,Expr.eval,hT,hM,hSrc,hCap],hProc,hPack,rfl,rfl,?_⟩
      simp [argsSize,Expr.size]
      omega
    let moved := Function.update (Function.update (Function.update after.regs 0 (tape+15))
      1 (mags+5)) 2 (src+stride)
    let mid := {after with regs := Function.update moved 4 rest.length}
    have hMove : Runs w host bits (advanceRow stride) after .normal mid 19 := by
      refine ⟨5,?_⟩
      simp [advanceRow,advance,exec,Expr.eval,Expr.size,BinOp.eval,after,moved,mid,hT,hM,hSrc,hNum,hLen,
        hAdvanceSrc,hAdvanceMags,hAdvanceTape,hFifteen,hFive,hStride,hOne,hCount]
    have hStep : Runs w host bits (rowStep rowProc stride) st .normal mid (rowCost+25) :=
      runs_seq_iff.mpr (Or.inr ⟨after,_,19,hCall,hMove,by omega⟩)
    have hRemain : Ready mid.mem (src+stride) rest := hTail st.mem mid.mem src row rest hReady
      (fun i hi => hFrame i (Or.inl (by omega)) (Or.inl (by omega)))
    obtain ⟨finish,restCost,hRun,hTailTape,hTailMags,hTailFrame,hEndPos,hEndCost⟩ :=
      ih (st := mid) (src := src+stride) (tape := tape+15) (mags := mags+5)
        (by simp [mid,moved]) (by simp [mid,moved]) (by simp [mid,moved])
        (by simp [mid,moved,after,hCap]) (by simp [mid]) hRemain
        (by omega) (by omega) (by omega)
    have hMidPos : mid.pos = st.pos := hPos
    refine ⟨finish,rowCost+restCost+27,?_,?_,?_,?_,hEndPos.trans hMidPos,?_⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨(row::rest).length,mid,rowCost+25,restCost,
        by simp [Expr.eval,hNum],by simp,hStep,hRun,by simp [Expr.size]; omega⟩))
    · change ListAt finish.mem tape (fieldsInput (splitRowFields row)++splitRowTape rest)
      rw [listAt_append,fieldsInput_length]
      refine ⟨?_,hTailTape⟩
      intro i hi
      have hIndex : i < 15 := hi
      exact (hTailFrame _ (Or.inl (by omega)) (Or.inr (by omega))).trans (hTape i hi)
    · change ListAt finish.mem mags
        ((splitRowFields row).map PackedField.magnitude++rowMagnitudes rest)
      rw [listAt_append,List.length_map]
      refine ⟨?_,hTailMags⟩
      intro i hi
      have hIndex : i < 5 := hi
      exact (hTailFrame _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hMags i hi)
    · intro i ht hm
      rw [hLen] at ht hm
      exact (hTailFrame i (by omega) (by omega)).trans (hFrame i (by omega) (by omega))
    · rw [hLen]
      rw [Nat.mul_succ]
      omega

private def StartReady (n : ℕ) (_mem : ℕ → ℕ) (src : ℕ) (rows : List (BoundedArc (n+1))) : Prop :=
  ∃ indices : List (Fin n), rows = indices.map artificialRow ∧
    indices.map Fin.val = List.range' src indices.length

private theorem startReady_cons {n src : ℕ} {mem : ℕ → ℕ} {row : BoundedArc (n+1)}
    {rest : List (BoundedArc (n+1))} (h : StartReady n mem src (row::rest)) :
    ∃ j : Fin n, row = artificialRow j ∧ j.val = src ∧ ∀ mem', StartReady n mem' (src+1) rest := by
  obtain ⟨indices,hRows,hIdx⟩ := h
  cases indices with
  | nil => simp at hRows
  | cons j later =>
    obtain ⟨hr,ht⟩ := List.cons.inj hRows
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at hIdx
    exact ⟨j,hr,hIdx.1,fun _ => ⟨later,ht,hIdx.2⟩⟩

/-- Emit the artificial source rows in increasing target-index order. -/
theorem writeAuxiliaryStartRows_runs {n w rowProc arcProc blockProc fieldProc tape mags pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ}
    (hRow : host.procs[rowProc]? = some (writeAuxiliaryStartRow arcProc))
    (hArc : host.procs[arcProc]? = some (writeRequestArc blockProc))
    (hBlock : host.procs[blockProc]? = some (writeRequestBlock fieldProc 5))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hSrcBelow : n ≤ mags) (hBelow : mags+5*n ≤ tape) (hFit : tape+15*n < 2^w) :
    let rows := (List.finRange n).map artificialRow
    ∃ finish cost, Runs w host bits (writeAuxiliaryRows rowProc 1)
        (startState [tape,mags,0,n,n] mem pos) .normal finish cost ∧
      ListAt finish.mem tape (splitRowTape rows) ∧ ListAt finish.mem mags (rowMagnitudes rows) ∧
      (∀ i, (i < tape ∨ tape+15*n ≤ i) → (i < mags ∨ mags+5*n ≤ i) → finish.mem i = mem i) ∧
      finish.pos = pos ∧ cost ≤ 205*n+2 := by
  let rows := (List.finRange n).map artificialRow
  let st := startState [tape,mags,0,n,n] mem pos
  have hLength : rows.length = n := by simp [rows]
  have hReady : StartReady n mem 0 rows := by
    refine ⟨List.finRange n,rfl,?_⟩
    simp [List.range_eq_range']
  obtain ⟨finish,cost,hRun,hTape,hMags,hFrame,hPos,hCost⟩ := writeRows_runs
    (w := w) (bits := bits) (stride := 1) (cap := n) (rowBudget := 178)
    hRow (StartReady n)
    (by intro mem' src pos' t m row rest h _ hT hM
        obtain ⟨j,rfl,hj,_⟩ := startReady_cons h
        obtain ⟨finish,hRun,hTape,hMags,hFrame,hPos⟩ :=
          writeAuxiliaryStartRow_runs (w := w) (bits := bits) (mem := mem') (pos := pos') j
            hArc hBlock hField hT hM
        rw [hj] at hRun
        exact ⟨finish,178,hRun,hTape,hMags,hFrame,hPos,le_rfl⟩)
    (fun _ mem' _ _ _ h _ => by obtain ⟨_,_,_,ht⟩ := startReady_cons h; exact ht mem')
    rows (st := st) (src := 0) (tape := tape) (mags := mags)
      (by simp [st,startState]) (by simp [st,startState]) (by simp [st,startState]) (by simp [st,startState])
      (by simp [st,startState,hLength]) hReady (by simpa [hLength] using hSrcBelow)
      (by simpa [hLength] using hBelow) (by simpa [hLength] using hFit)
  exact ⟨finish,cost,hRun,hTape,hMags,by simpa [hLength,st,startState] using hFrame,hPos,
    by simpa [hLength] using hCost⟩

private def ResidualReady (n : ℕ) (mem : ℕ → ℕ) (src : ℕ) (rows : List (BoundedArc (n+1))) : Prop :=
  ∃ rs : List (Sweep.Arc n), rows = rs.map auxiliaryResidualRow ∧ ListAt mem src (rs.flatMap residualRecord)

private theorem residualReady_cons {n src : ℕ} {mem : ℕ → ℕ} {row : BoundedArc (n+1)}
    {rest : List (BoundedArc (n+1))} (h : ResidualReady n mem src (row::rest)) :
    ∃ (a : Sweep.Arc n) (rs : List (Sweep.Arc n)), row = auxiliaryResidualRow a ∧
      rest = rs.map auxiliaryResidualRow ∧ ListAt mem src (residualRecord a) ∧
      ListAt mem (src+4) (rs.flatMap residualRecord) := by
  obtain ⟨rs,hRows,hData⟩ := h
  cases rs with
  | nil => simp at hRows
  | cons a rest =>
    obtain ⟨hr,ht⟩ := List.cons.inj hRows
    obtain ⟨hFirst,hTail⟩ := listAt_append.mp (show ListAt mem src
      (residualRecord a++rest.flatMap residualRecord) from hData)
    exact ⟨a,rest,hr,ht,hFirst,hTail⟩

/-- Pack the streamed residual rows into the same two buffers as the
artificial rows. The input tape remains unchanged. -/
theorem writeAuxiliaryResidualRows_runs {n w rowProc arcProc blockProc fieldProc tape mags src pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} (rs : List (Sweep.Arc n))
    (hRow : host.procs[rowProc]? = some (writeAuxiliaryResidualRow arcProc))
    (hArc : host.procs[arcProc]? = some (writeRequestArc blockProc))
    (hBlock : host.procs[blockProc]? = some (writeRequestBlock fieldProc 5))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hData : ListAt mem src (rs.flatMap residualRecord))
    (hSrcBelow : src+4*rs.length ≤ mags) (hBelow : mags+5*rs.length ≤ tape)
    (hFit : tape+15*rs.length < 2^w) :
    let rows := rs.map auxiliaryResidualRow
    ∃ finish cost, Runs w host bits (writeAuxiliaryRows rowProc 4)
        (startState [tape,mags,src,n,rs.length] mem pos) .normal finish cost ∧
      ListAt finish.mem tape (splitRowTape rows) ∧ ListAt finish.mem mags (rowMagnitudes rows) ∧
      (∀ i, (i < tape ∨ tape+15*rs.length ≤ i) → (i < mags ∨ mags+5*rs.length ≤ i) → finish.mem i = mem i) ∧
      finish.pos = pos ∧ cost ≤ 215*rs.length+2 := by
  let rows := rs.map auxiliaryResidualRow
  let st := startState [tape,mags,src,n,rs.length] mem pos
  have hLength : rows.length = rs.length := by simp [rows]
  obtain ⟨finish,cost,hRun,hTape,hMags,hFrame,hPos,hCost⟩ := writeRows_runs
    (w := w) (bits := bits) (stride := 4) (cap := n) (rowBudget := 188)
    hRow (ResidualReady n)
    (by intro mem' addr pos' t m row rest h hs ht hm
        obtain ⟨a,_,rfl,_,hFirst,_⟩ := residualReady_cons h
        obtain ⟨finish,hRun,hTape,hMags,hFrame,hPos⟩ :=
          writeAuxiliaryResidualRow_runs (w := w) (bits := bits) (mem := mem') (pos := pos') a
            hArc hBlock hField ht hm hFirst hs
        exact ⟨finish,188,hRun,hTape,hMags,hFrame,hPos,le_rfl⟩)
    (by intro _ mem' addr row rest h hKeep
        obtain ⟨a,other,hr,ht,hFirst,hTail⟩ := residualReady_cons h
        refine ⟨other,ht,?_⟩
        intro i hi
        have hOther : other.length = rest.length := by simp [ht]
        rw [residualRecords_length] at hi
        exact (hKeep (addr+4+i) (by omega)).trans (hTail i (by rw [residualRecords_length]; exact hi)))
    rows (st := st) (src := src) (tape := tape) (mags := mags)
      (by simp [st,startState]) (by simp [st,startState]) (by simp [st,startState]) (by simp [st,startState])
      (by simp [st,startState,hLength]) ⟨rs,rfl,hData⟩ (by simpa [hLength] using hSrcBelow)
      (by simpa [hLength] using hBelow) (by simpa [hLength] using hFit)
  exact ⟨finish,cost,hRun,hTape,hMags,by simpa [hLength,st,startState] using hFrame,hPos,
    by simpa [hLength] using hCost⟩

end GreedyShortcuts.ChainCoverFlow.WordCodec
