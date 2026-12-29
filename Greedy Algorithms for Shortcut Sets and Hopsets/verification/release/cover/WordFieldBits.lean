import LogWordStep

/-! The first pass of a packed request encoder can count bits from a
contiguous buffer of absolute values. Signs need no separate scan. -/
namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM

def fieldBits (magnitudes : List ℕ) : ℕ :=
  (magnitudes.map (fun x => Nat.log 2 x+2)).sum

def fieldScanCost (magnitudes : List ℕ) : ℕ :=
  (magnitudes.map (fun x => 13*Nat.log 2 x+32)).sum

private def scanField (logProc : ℕ) : Stmt :=
  .seq (.call 3 logProc [.load (.reg 0)])
    (.seq (.assign 2 (.bin .add (.reg 2) (.bin .add (.reg 3) (.const 2))))
      (.seq (.assign 0 (.bin .add (.reg 0) (.const 1)))
        (.assign 1 (.bin .sub (.reg 1) (.const 1)))))

private def countFields (logProc : ℕ) : Stmt := .loop (.reg 1) (scanField logProc)

/-- Register zero is the magnitude buffer and register one its length.
Return the sum of the signed encoding bit lengths. -/
def sumFieldBitsBody (logProc : ℕ) : Stmt :=
  .seq (.assign 2 (.const 0)) (.seq (countFields logProc) (.ret (.reg 2)))

private theorem countFields_runs {w logProc : ℕ} {host : Program} {bits : ℕ → Bool}
    (hProc : host.procs[logProc]? = some log2Word) (hTwo : 2 < 2^w) (xs : List ℕ)
    {st : State} {src acc : ℕ} (hSrc : st.regs 0 = src) (hCount : st.regs 1 = xs.length)
    (hAcc : st.regs 2 = acc) (hData : ListAt st.mem src xs)
    (hWord : ∀ x ∈ xs, x < 2^w) (hBuffer : src+xs.length < 2^w)
    (hFit : acc+fieldBits xs < 2^w) :
    ∃ finish, Runs w host bits (countFields logProc) st .normal finish (fieldScanCost xs+2) ∧
      finish.regs 2 = acc+fieldBits xs ∧ finish.mem = st.mem ∧ finish.pos = st.pos := by
  have hOne : 1 < 2^w := by omega
  induction xs generalizing st src acc with
  | nil =>
    refine ⟨st,?_,by simpa [fieldBits] using hAcc,rfl,rfl⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simpa [Expr.eval] using hCount,rfl,rfl,rfl⟩)
  | cons x rest ih =>
    let b := Nat.log 2 x+2
    have hHead : st.mem src = x := by
      have h := hData 0 (by simp)
      change st.mem (src+0) = x at h
      simpa only [Nat.add_zero] using h
    have hLength : (x::rest).length = rest.length+1 := rfl
    have hTotal : fieldBits (x::rest) = b+fieldBits rest := rfl
    have hNext : (src+1)+rest.length < 2^w := by omega
    have hAccNext : (acc+b)+fieldBits rest < 2^w := by omega
    have hBitsFit : b < 2^w := by omega
    have hSumFit : acc+b < 2^w := by omega
    have hPtrFit : src+1 < 2^w := by omega
    have hRestFit : rest.length < 2^w := by omega
    let logStart := startState [x] st.mem st.pos
    obtain ⟨logEnd,hLog,hMem,hPos⟩ := log2Word_runs (p := host) (bits := bits) (start := logStart)
      hTwo (by simp [logStart,startState]) (hWord x List.mem_cons_self)
    change _ = st.mem at hMem
    change _ = st.pos at hPos
    let got := {logEnd with regs := Function.update st.regs 3 (Nat.log 2 x)}
    have hCall : Runs w host bits (.call 3 logProc [.load (.reg 0)]) st .normal got
        (13*Nat.log 2 x+13) := by
      refine runs_call_iff.mpr ⟨[x],log2Word,.returned (Nat.log 2 x),logEnd,_,?_,hProc,hLog,rfl,rfl,?_⟩
      · simp [evalArgs,Expr.eval,hSrc,hHead]
      · simp [argsSize,Expr.size]; omega
    let counted := {got with regs := Function.update got.regs 2 (acc+b)}
    let shifted := {counted with regs := Function.update counted.regs 0 (src+1)}
    let next := {shifted with regs := Function.update shifted.regs 1 rest.length}
    have hAdd : Runs w host bits (.assign 2 (.bin .add (.reg 2) (.bin .add (.reg 3) (.const 2))))
        got .normal counted 6 := by
      refine runs_assign_iff.mpr ⟨acc+b,?_,rfl,rfl,rfl⟩
      simp [got,Expr.eval,BinOp.eval,hAcc,hTwo,← show b = Nat.log 2 x+2 from rfl,hBitsFit,hSumFit]
    have hMove : Runs w host bits (.assign 0 (.bin .add (.reg 0) (.const 1)))
        counted .normal shifted 4 :=
      runs_assign_iff.mpr ⟨src+1,by simp [counted,got,Expr.eval,BinOp.eval,hSrc,hOne,hPtrFit],rfl,rfl,rfl⟩
    have hDec : Runs w host bits (.assign 1 (.bin .sub (.reg 1) (.const 1)))
        shifted .normal next 4 := by
      refine runs_assign_iff.mpr ⟨rest.length,?_,rfl,rfl,rfl⟩
      simp [shifted,counted,got,Expr.eval,BinOp.eval,hCount,hLength,hOne,hRestFit]
    have hStep : Runs w host bits (scanField logProc) st .normal next (13*Nat.log 2 x+30) := by
      unfold scanField
      exact runs_seq_iff.mpr (Or.inr ⟨got,_,16,hCall,runs_seq_iff.mpr
        (Or.inr ⟨counted,_,9,hAdd,runs_seq_iff.mpr (Or.inr ⟨shifted,_,_,hMove,hDec,rfl⟩),rfl⟩),by omega⟩)
    have hShift : ListAt next.mem (src+1) rest := by
      intro i hi
      have h := hData (i+1) (by simp; omega)
      rw [show src+(i+1) = src+1+i by omega] at h
      simpa only [next,shifted,counted,got,hMem,List.getElem_cons_succ] using h
    obtain ⟨finish,hRest,hReg,hFrame,hBits⟩ := ih (st := next) (src := src+1) (acc := acc+b)
      (by simp [next,shifted]) (by simp [next]) (by simp [next,shifted,counted]) hShift
      (fun z hz => hWord z (List.mem_cons_of_mem _ hz)) hNext hAccNext
    refine ⟨finish,?_,by omega,hFrame.trans hMem,hBits.trans hPos⟩
    unfold countFields at hRest ⊢
    apply runs_loop_iff.mpr
    refine Or.inr (Or.inr ⟨(x::rest).length,next,_,_,by simp [Expr.eval,hCount],by simp,hStep,hRest,?_⟩)
    simp only [fieldScanCost,List.map_cons,List.sum_cons,Expr.size]
    omega

/-- Execute the magnitude scan with the already placed log procedure.
The exact returned bit count and cost refer to the supplied memory. -/
theorem sumFieldBitsBody_runs {w logProc : ℕ} {host : Program} {bits : ℕ → Bool}
    (hProc : host.procs[logProc]? = some log2Word) (hTwo : 2 < 2^w)
    (xs : List ℕ) {st : State} {src : ℕ} (hSrc : st.regs 0 = src) (hCount : st.regs 1 = xs.length)
    (hData : ListAt st.mem src xs) (hWord : ∀ x ∈ xs, x < 2^w)
    (hBuffer : src+xs.length < 2^w) (hFit : fieldBits xs < 2^w) :
    ∃ finish, Runs w host bits (sumFieldBitsBody logProc) st (.returned (fieldBits xs)) finish
      (fieldScanCost xs+8) ∧ finish.mem = st.mem ∧ finish.pos = st.pos := by
  let ready := {st with regs := Function.update st.regs 2 0}
  have hInit : Runs w host bits (.assign 2 (.const 0)) st .normal ready 2 :=
    runs_assign_iff.mpr ⟨0,by simp [Expr.eval],rfl,rfl,rfl⟩
  obtain ⟨finish,hLoop,hReturn,hMem,hPos⟩ := countFields_runs hProc hTwo xs
    (st := ready) (acc := 0) (by simp [ready,hSrc]) (by simp [ready,hCount]) (by simp [ready])
    hData hWord hBuffer (by simpa using hFit)
  have hRet : Runs w host bits (.ret (.reg 2)) finish (.returned (fieldBits xs)) finish 2 :=
    runs_ret_iff.mpr ⟨_,by simp [Expr.eval,hReturn],rfl,rfl,rfl⟩
  have hLast : Runs w host bits (.seq (countFields logProc) (.ret (.reg 2))) ready
      (.returned (fieldBits xs)) finish (fieldScanCost xs+5) :=
    runs_seq_iff.mpr (Or.inr ⟨finish,_,_,hLoop,hRet,by omega⟩)
  exact ⟨finish,runs_seq_iff.mpr (Or.inr ⟨ready,_,_,hInit,hLast,by omega⟩),hMem,hPos⟩

end GreedyShortcuts.ChainCoverFlow.WordCodec
