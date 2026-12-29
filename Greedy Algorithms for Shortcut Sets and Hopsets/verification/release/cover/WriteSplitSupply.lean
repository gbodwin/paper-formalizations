import CompactSplitRows
import RequestTapeWrites

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec

def splitSupplyFields (n k : ℕ) : List PackedField :=
  .signed k :: (List.replicate (4*n) (.signed 0) ++ [.signed (-(k : ℤ))])

theorem splitSupplyFields_eq (p : Prepared) (ell : ℕ) :
    (preparedSplitRequest p ell).externalInstance.demand.map PackedField.signed =
      splitSupplyFields p.labels.size (min ell p.labels.size) := by
  rw [splitRequest_supplyValues]
  simp [splitSupplyFields]

private def supplyArgs (magnitude sign : Expr) : List Expr :=
  [.reg 0,.reg 1,.const 1,magnitude,sign]

private def advanceSupply : Stmt :=
  .assign 0 (.bin .add (.reg 0) (.const 3)) ;;
  .assign 1 (.bin .add (.reg 1) (.const 1))

private def emitSupply (fieldProc : ℕ) (magnitude sign : Expr) : Stmt :=
  .call 4 fieldProc (supplyArgs magnitude sign) ;; advanceSupply

private theorem emitSupply_runs {w fieldProc tape mags : ℕ} {host : Program}
    {bits : ℕ → Bool} {st : WordRAM.State} (value : ℤ) (mag sign : Expr)
    (hProc : host.procs[fieldProc]? = some writeRequestField)
    (hTape : tape+3 < 2^w) (hBelow : mags+1 ≤ tape)
    (h0 : st.regs 0 = tape) (h1 : st.regs 1 = mags)
    (hMag : mag.eval w st = some value.natAbs)
    (hSign : sign.eval w st = some (if value < 0 then 1 else 0)) :
    ∃ after, Runs w host bits (emitSupply fieldProc mag sign) st .normal after (33+mag.size+sign.size) ∧
      ListAt after.mem tape (PackedField.signed value).inputWords ∧ after.mem mags = value.natAbs ∧
      after.regs 0 = tape+3 ∧ after.regs 1 = mags+1 ∧
      (∀ i, 2 ≤ i → i ≠ 4 → after.regs i = st.regs i) ∧
      (∀ i, (i < tape ∨ tape+3 ≤ i) → i ≠ mags → after.mem i = st.mem i) ∧ after.pos = st.pos := by
  have hOne : 1 < 2^w := by omega
  have hThree : 3 < 2^w := by omega
  have hMags : mags+1 < 2^w := by omega
  obtain ⟨stored,hStore,hFields,hMagnitude,hFrame,hPos⟩ := writeRequestField_runs (w := w)
    (bits := bits) (tape := tape) (mags := mags) (mem := st.mem) (pos := st.pos)
    (tag := 1) (magnitude := value.natAbs) (sign := if value < 0 then 1 else 0) hTape.le (Or.inl (by omega))
  let called := {stored with regs := Function.update st.regs 4 0}
  have hCall : Runs w host bits (.call 4 fieldProc (supplyArgs mag sign)) st .normal called (23+mag.size+sign.size) := by
    refine runs_call_iff.mpr ⟨[tape,mags,1,value.natAbs,if value < 0 then 1 else 0],_,.normal,stored,19,
      by simp [supplyArgs,evalArgs,Expr.eval,h0,h1,hMag,hSign,hOne],hProc,hStore,rfl,rfl,?_⟩
    simp [supplyArgs,argsSize,Expr.size]
    omega
  let after := {called with regs := Function.update (Function.update called.regs 0 (tape+3)) 1 (mags+1)}
  have hMove : Runs w host bits advanceSupply called .normal after 9 := by
    refine ⟨2,?_⟩
    simp [advanceSupply,exec,Expr.eval,BinOp.eval,Expr.size,after,called,h0,h1,hOne,hThree,hTape,hMags]
  refine ⟨after,runs_seq_iff.mpr (Or.inr ⟨called,_,9,hCall,hMove,by omega⟩),hFields,hMagnitude,
    by simp [after],by simp [after],?_,hFrame,hPos⟩
  intro i hi hn
  simp [after,called,hn,show i ≠ 0 by omega,show i ≠ 1 by omega]

private def supplyZeroStep (fieldProc : ℕ) : Stmt :=
  emitSupply fieldProc (.const 0) (.const 0) ;; .assign 2 (.bin .sub (.reg 2) (.const 1))

private def writeSupplyZeros (fieldProc : ℕ) : Stmt := .loop (.reg 2) (supplyZeroStep fieldProc)

private theorem writeSupplyZeros_runs {w fieldProc tape mags count : ℕ} {host : Program}
    {bits : ℕ → Bool} {st : WordRAM.State} (hProc : host.procs[fieldProc]? = some writeRequestField)
    (hTape : tape+3*count < 2^w) (hBelow : mags+count ≤ tape)
    (h0 : st.regs 0 = tape) (h1 : st.regs 1 = mags) (h2 : st.regs 2 = count) :
    let fields := List.replicate count (PackedField.signed 0)
    ∃ after, Runs w host bits (writeSupplyZeros fieldProc) st .normal after (42*count+2) ∧
      ListAt after.mem tape (fieldsInput fields) ∧ ListAt after.mem mags (fields.map PackedField.magnitude) ∧
      after.regs 0 = tape+3*count ∧ after.regs 1 = mags+count ∧
      after.regs 3 = st.regs 3 ∧
      (∀ i, (i < tape ∨ tape+3*count ≤ i) → (i < mags ∨ mags+count ≤ i) → after.mem i = st.mem i) ∧
      after.pos = st.pos := by
  induction count generalizing st tape mags with
  | zero =>
    refine ⟨st,?_,listAt_nil _ _,listAt_nil _ _,by simpa using h0,by simpa using h1,rfl,fun _ _ _ => rfl,rfl⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,h2],rfl,rfl,rfl⟩)
  | succ count ih =>
    have hOne : 1 < 2^w := by omega
    have hCount : count < 2^w := by omega
    obtain ⟨stored,hWrite,hFront,hFrontMag,hStored0,hStored1,hStoredKeep,hStoredFrame,hStoredPos⟩ :=
      emitSupply_runs (w := w) (bits := bits) 0 (.const 0) (.const 0) hProc (by omega) (by omega) h0 h1
        (by simp [Expr.eval]) (by simp [Expr.eval])
    let mid := {stored with regs := Function.update stored.regs 2 count}
    have hDec : Runs w host bits (.assign 2 (.bin .sub (.reg 2) (.const 1))) stored .normal mid 4 := by
      refine runs_assign_iff.mpr ⟨count,?_,rfl,rfl,rfl⟩
      simp [Expr.eval,BinOp.eval,hOne,hCount,(hStoredKeep 2 le_rfl (by decide)).trans h2]
    have hStep : Runs w host bits (supplyZeroStep fieldProc) st .normal mid 40 :=
      runs_seq_iff.mpr (Or.inr ⟨stored,35,4,hWrite,hDec,rfl⟩)
    obtain ⟨after,hRun,hTail,hTailMags,hAfter0,hAfter1,hAfter3,hAfterFrame,hAfterPos⟩ :=
      ih (st := mid) (tape := tape+3) (mags := mags+1) (by omega) (by omega)
        (by simpa [mid] using hStored0) (by simpa [mid] using hStored1) (by simp [mid])
    let front := [PackedField.signed 0]
    let tail := List.replicate count (PackedField.signed 0)
    have hHead : RequestTapeWrites st.mem mid.mem tape mags front := by
      refine ⟨by simpa [mid,front,fieldsInput] using hFront,listAt_singleton.mpr hFrontMag,?_⟩
      intro i ht hm
      change i < tape ∨ tape+3 ≤ i at ht
      change i < mags ∨ mags+1 ≤ i at hm
      exact hStoredFrame i ht (by omega)
    have hTailPacked : RequestTapeWrites mid.mem after.mem (tape+3) (mags+1) tail := by
      refine ⟨hTail,hTailMags,?_⟩
      intro i ht hm
      simpa [tail] using hAfterFrame i (by simpa [tail] using ht) (by simpa [tail] using hm)
    have hPacked := hHead.append hTailPacked (by change mags+1+tail.length ≤ tape; simp [tail]; omega)
    have hLen : (front++tail).length = count+1 := by simp [front,tail]
    have hFrame := hPacked.frame
    rw [hLen] at hFrame
    refine ⟨after,?_,hPacked.words,hPacked.magnitudes,hAfter0.trans (by omega),hAfter1.trans (by omega),?_,
      hFrame,hAfterPos.trans hStoredPos⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨count+1,mid,40,42*count+2,
        by simp [Expr.eval,h2],by omega,hStep,hRun,by simp [Expr.size]; omega⟩))
    · exact hAfter3.trans (by simpa [mid] using hStoredKeep 3 (by decide) (by decide))

private def sinkSign : Expr := .bin .sub (.const 1) (.bin .eq (.reg 3) (.const 0))

/-- Emit the source supply, the zero internal demands, and the sink demand. -/
def writeSplitSupply (fieldProc : ℕ) : Stmt :=
  emitSupply fieldProc (.reg 3) (.const 0) ;;
  writeSupplyZeros fieldProc ;;
  emitSupply fieldProc (.reg 3) sinkSign

theorem writeSplitSupply_runs {w fieldProc tape mags n k : ℕ} {host : Program}
    {bits : ℕ → Bool} {st : WordRAM.State} (hProc : host.procs[fieldProc]? = some writeRequestField)
    (hTape : tape+3*(4*n+2) < 2^w) (hBelow : mags+4*n+2 ≤ tape)
    (h0 : st.regs 0 = tape) (h1 : st.regs 1 = mags) (h2 : st.regs 2 = 4*n) (h3 : st.regs 3 = k) :
    let fields := splitSupplyFields n k
    ∃ after, Runs w host bits (writeSplitSupply fieldProc) st .normal after (168*n+78) ∧
      ListAt after.mem tape (fieldsInput fields) ∧ ListAt after.mem mags (fields.map PackedField.magnitude) ∧
      after.regs 0 = tape+3*(4*n+2) ∧ after.regs 1 = mags+4*n+2 ∧
      (∀ i, (i < tape ∨ tape+3*(4*n+2) ≤ i) → (i < mags ∨ mags+4*n+2 ≤ i) →
        after.mem i = st.mem i) ∧ after.pos = st.pos := by
  have hZero : 0 < 2^w := by omega
  have hOne : 1 < 2^w := by omega
  obtain ⟨first,hFirst,hFirstTape,hFirstMag,hFirst0,hFirst1,hFirstKeep,hFirstFrame,hFirstPos⟩ :=
    emitSupply_runs (w := w) (bits := bits) (k : ℤ) (.reg 3) (.const 0) hProc (by omega) (by omega) h0 h1
      (by simp [Expr.eval,h3]) (by simp [Expr.eval])
  obtain ⟨zeros,hZeros,hZeroTape,hZeroMag,hZeros0,hZeros1,hZeros3,hZerosFrame,hZerosPos⟩ :=
    writeSupplyZeros_runs (w := w) (bits := bits) (count := 4*n) hProc (st := first) (by omega) (by omega)
      hFirst0 hFirst1 ((hFirstKeep 2 le_rfl (by decide)).trans h2)
  have hK := hZeros3.trans ((hFirstKeep 3 (by decide) (by decide)).trans h3)
  obtain ⟨after,hLast,hLastTape,hLastMag,hLast0,hLast1,_,hLastFrame,hLastPos⟩ :=
    emitSupply_runs (w := w) (bits := bits) (-(k : ℤ)) (.reg 3) sinkSign hProc (by omega) (by omega) hZeros0 hZeros1
      (by simp [Expr.eval,hK]) (by
        by_cases hk : k=0
        · simp [sinkSign,Expr.eval,BinOp.eval,hK,hk,hOne,hZero]
        · have hk' : 0 < k := Nat.pos_of_ne_zero hk
          simp [sinkSign,Expr.eval,BinOp.eval,hK,hk,hk',hOne,hZero])
  let middle := List.replicate (4*n) (PackedField.signed 0)
  let last := [PackedField.signed (-(k : ℤ))]
  let front := [PackedField.signed (k : ℤ)]
  have hMiddleLen : middle.length = 4*n := by simp [middle]
  have hFirstLen : front.length = 1 := rfl
  have hLastLen : last.length = 1 := rfl
  have hTailLen : (middle++last).length = 4*n+1 := by simp [hMiddleLen,hLastLen]
  have hHead : RequestTapeWrites st.mem first.mem tape mags front := by
    refine ⟨by simpa [fieldsInput,front] using hFirstTape,listAt_singleton.mpr hFirstMag,?_⟩
    intro i ht hm
    rw [hFirstLen] at ht hm
    exact hFirstFrame i (by omega) (by omega)
  have hMiddle : RequestTapeWrites first.mem zeros.mem (tape+3) (mags+1) middle := by
    exact ⟨hZeroTape,hZeroMag,by rw [hMiddleLen]; exact hZerosFrame⟩
  have hEnd : RequestTapeWrites zeros.mem after.mem (tape+3+3*middle.length) (mags+1+middle.length) last := by
    refine ⟨by simpa [fieldsInput,last,hMiddleLen] using hLastTape,?_,?_⟩
    · rw [List.map_cons,List.map_nil,listAt_singleton]
      simpa [last,PackedField.magnitude,hMiddleLen] using hLastMag
    · intro i ht hm
      rw [hMiddleLen,hLastLen] at ht hm
      exact hLastFrame i (by omega) (by omega)
  have hTail := hMiddle.append hEnd (by rw [hMiddleLen,hLastLen]; omega)
  have hPacked := hHead.append hTail (by rw [hFirstLen,hTailLen]; omega)
  refine ⟨after,?_,hPacked.words,hPacked.magnitudes,hLast0.trans (by omega),hLast1.trans (by omega),?_,
    hLastPos.trans (hZerosPos.trans hFirstPos)⟩
  · have hRest : Runs w host bits (writeSupplyZeros fieldProc ;; emitSupply fieldProc (.reg 3) sinkSign)
        first .normal after (168*n+42) :=
      runs_seq_iff.mpr (Or.inr ⟨zeros,42*(4*n)+2,39,hZeros,hLast,by omega⟩)
    exact runs_seq_iff.mpr (Or.inr ⟨first,35,168*n+42,hFirst,hRest,by omega⟩)
  · have hFrame := hPacked.frame
    rw [List.length_append,hFirstLen,hTailLen] at hFrame
    intro i ht hm
    exact hFrame i (by omega) (by omega)

end GreedyShortcuts.ChainCoverFlow.SparseInput
