import MaterializeFirstRequest
import SolveFirstAndExpose
import CoverEncodeSpace
import PreparedCoverHost

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput MinCostFlow.DynSpanner.Program MinCostFlow.Spanner

/-- Three input words precede the raw edge records. The ambient vertex
count includes isolated labels. -/
def nativeCoverInput (n ell : ℕ) (records : List (ℕ × ℕ)) : List ℕ :=
  [n,ell,records.length]++endpointWords records

def nativeCoverSpace (R : ℕ) : CompactSortSpace :=
  ⟨3+2*R,3+3*R,3+5*R,3+6*R,3+8*R,3+9*R⟩

def nativeCoverSolverStart (R : ℕ) : ℕ := 317*R+40

def nativeCoverRawArgs (n R : ℕ) : List ℕ :=
  let s := nativeCoverSpace R
  [3,R,s.keysSource,s.labelsSource,n,0,0,s.keysDest,s.labelsDest,s.keysScratch,s.labelsScratch]

structure NativeSplitCompiler (host : Program) where
  sortBase : ℕ
  translateBase : ℕ
  opsBase : ℕ
  rowProc : ℕ
  zeroBase : ℕ
  builderProc : ℕ
  headerProc : ℕ
  arcProc : ℕ
  localProc : ℕ
  rankedProc : ℕ
  supplyProc : ℕ
  headerBlock : ℕ
  arcBlock : ℕ
  fieldProc : ℕ
  sortAt : host.HasAt sortBase (sortProcs sortBase)
  translateAt : host.HasAt translateBase (gtProcs sortBase opsBase)
  rowAt : host.procs[rowProc]? = some (relabelCompactPair sortBase)
  zeroAt : host.HasAt zeroBase zeroRangeProcs
  builderAt : host.procs[builderProc]? = some (buildFirstSplitTapes headerProc arcProc localProc rankedProc supplyProc)
  headerAt : host.procs[headerProc]? = some (writeRequestHeader headerBlock)
  arcAt : host.procs[arcProc]? = some (writeRequestArc arcBlock)
  localAt : host.procs[localProc]? = some (writeAllSplitVertexArcs arcProc)
  rankedAt : host.procs[rankedProc]? = some (writeRankedSplitArcs arcProc)
  supplyAt : host.procs[supplyProc]? = some (writeSplitSupply fieldProc)
  headerBlockAt : host.procs[headerBlock]? = some (writeRequestBlock fieldProc 2)
  arcBlockAt : host.procs[arcBlock]? = some (writeRequestBlock fieldProc 5)
  fieldAt : host.procs[fieldProc]? = some writeRequestField

/-- The placed procedures used by one exact solver call. -/
structure NativeFirstSolverLayout (solver : WordRAMCostedSolver) (host : Program) where
  encodeProc : ℕ
  solveProc : ℕ
  widthProc : ℕ
  fieldsProc : ℕ
  scanProc : ℕ
  logProc : ℕ
  inputFieldProc : ℕ
  intProc : ℕ
  runnerProc : ℕ
  decodeLoopProc : ℕ
  decodeWordProc : ℕ
  encodeAt : host.procs[encodeProc]? = some (encodePackedRequest widthProc fieldsProc)
  solveAt : host.procs[solveProc]? = some (solveDecodeBody runnerProc decodeLoopProc)
  widthAt : host.procs[widthProc]? = some (requestWidthBody scanProc logProc)
  fieldsAt : host.procs[fieldsProc]? = some (encodePackedFieldsBody inputFieldProc)
  scanAt : host.procs[scanProc]? = some (sumFieldBitsBody logProc)
  logAt : host.procs[logProc]? = some log2Word
  inputFieldAt : host.procs[inputFieldProc]? = some (encodePackedField intProc)
  intAt : host.procs[intProc]? = some encodeIntWord
  runnerAt : host.HasAt runnerProc (runner solver.program solver.wordConstant runnerProc)
  decodeLoopAt : host.procs[decodeLoopProc]? = some (decodeAmountsLoop decodeWordProc)
  decodeWordAt : host.procs[decodeWordProc]? = some decodeAmount

private def firstSolveAddress : Expr :=
  .bin .add (.bin .mul (.const 317) (.load (.const 2))) (.const 40)

private def firstSolveArgs : List Expr := [.reg 20,.reg 22,.reg 21,firstSolveAddress]

private def readDecodedAddress : Stmt :=
  .assign 27 (.load (.bin .sub firstSolveAddress (.const 1)))

/-- Compile the raw graph and invoke one exact split-flow solve. WordRAM
registers 26 and 27 report the fresh heap and the decoded amount array. -/
def rawCoverFirstSolve (translateBase rowProc zeroBase builderProc solveProc : ℕ) : Stmt :=
  materializeFirstRequest translateBase rowProc zeroBase builderProc 1 ;;
  .call 26 solveProc firstSolveArgs ;;
  readDecodedAddress

def NativeSplitCompiler.solveFirst {host : Program} (layout : NativeSplitCompiler host) (solveProc : ℕ) : Stmt :=
  rawCoverFirstSolve layout.translateBase layout.rowProc layout.zeroBase layout.builderProc solveProc

private theorem nativeCoverInput_records (n ell : ℕ) (records : List (ℕ × ℕ)) :
    ListAt (initMem (nativeCoverInput n ell records)) 3 (endpointWords records) := by
  intro i hi
  change (n::ell::records.length::endpointWords records).getD (3+i) 0 = (endpointWords records)[i]
  rw [show 3+i = i+1+1+1 by omega]
  rw [List.getD_cons_succ,List.getD_cons_succ,List.getD_cons_succ]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]

private theorem nativeCoverSpace_fits {R w : ℕ} (hFit : nativeCoverSolverStart R < 2^w) :
    (nativeCoverSpace R).Fits R w := by
  unfold CompactSortSpace.Fits nativeCoverSpace nativeCoverSolverStart at *
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem firstSolveAddress_eval {w R : ℕ} {st : State}
    (hRead : st.mem 2 = R) (hWord : 317 < 2^w) (hFit : nativeCoverSolverStart R < 2^w) :
    firstSolveAddress.eval w st = some (nativeCoverSolverStart R) := by
  have hTwo : 2 < 2^w := by omega
  have hForty : 40 < 2^w := by omega
  have hMul : 317*R < 2^w := by dsimp only [nativeCoverSolverStart] at hFit; omega
  simp [firstSolveAddress,Expr.eval,BinOp.eval,hRead,hWord,hTwo,hForty,hMul,
    ← show nativeCoverSolverStart R = 317*R+40 from rfl,hFit]

set_option maxHeartbeats 800000 in
/-- The complete raw compiler and one linked exact solver run in one
statement. This stage preserves the maps needed for original-label extraction. -/
theorem NativeSplitCompiler.solveFirst_runs {host : Program} (layout : NativeSplitCompiler host)
    (solver : WordRAMCostedSolver) (calls : NativeFirstSolverLayout solver host) {solveProc : ℕ}
    (hSolve : host.procs[solveProc]? = some (solveFirstAndExpose calls.encodeProc calls.solveProc))
    (n ell b : ℕ) (records : List (ℕ × ℕ)) (rank : ℕ → ℕ)
    (hRank : ∀ e ∈ records, e.1 ≠ e.2 → rank e.1 < rank e.2)
    (hRange : ∀ e ∈ records, e.1 < n ∧ e.2 < n)
    (hRadix : n^2 ≤ 2^(b+3))
    (hStart : nativeCoverSolverStart records.length ≤ 2^b)
    (hData : 18*(13*records.length+2)^2 < 2^b)
    (hGuest : solver.wordConstant*(2*Nat.log 2 (13*records.length+2)+8) ≤ b) :
    let s := nativeCoverSpace records.length
    let dest := nativeCoverSolverStart records.length
    let mem := initMem (nativeCoverInput n ell records)
    ∃ (after : State) (p : Prepared) (first : List ℕ) (work : ℕ),
      Runs (b+3) host (fun _ => false) (layout.solveFirst solveProc)
        (startState (nativeCoverRawArgs n records.length) mem 0) .normal after work ∧
      p.Matches records ∧ (preparedSplitRequest p ell).ReturnedOptimum first ∧
      (∀ j : Fin p.labels.size, p.label j = after.mem (s.labelsDest+after.mem (after.regs 14+j.val)) ∧
        after.regs 14+j.val < dest-1 ∧ s.labelsDest+after.mem (after.regs 14+j.val) < dest-1) ∧
      ListAt after.mem (after.regs 27) first ∧ after.regs 27+first.length < after.regs 26 ∧
      ZeroFrom after.mem (after.regs 26) ∧ after.regs 26 < 2^(b+3) ∧
      ListAt after.mem (after.regs 22) (fieldsInput (requestFields (preparedSplitRequest p ell).externalInstance)) ∧
      after.regs 22+3*(requestFields (preparedSplitRequest p ell).externalInstance).length ≤ dest-1 ∧
      after.regs 15 = p.labels.size ∧ after.regs 24 = min ell p.labels.size ∧
      work ≤ 3383*records.length+840*records.length*(Nat.log 2 (2*records.length+1)+1)+975+
        preparedCallBound solver (preparedSplitRequest p ell) ∧
      after.regs 26 ≤ 3*2^b ∧ after.mem 2 = records.length ∧ dest ≤ after.regs 26 := by
  let R := records.length
  let w := b+3
  let s := nativeCoverSpace R
  let dest := nativeCoverSolverStart R
  let mem := initMem (nativeCoverInput n ell records)
  change dest ≤ 2^b at hStart
  have hCapB : 40 ≤ 2^b := (by dsimp only [dest,nativeCoverSolverStart]; omega : 40 ≤ dest).trans hStart
  have hCapAll : 2^w = 8*2^b := by
    rw [show w = b+3 from rfl,pow_add,show (2:ℕ)^3 = 8 from rfl,Nat.mul_comm]
  have hCap : 16 ≤ 2^w := by omega
  have hDestFit : dest < 2^w := by omega
  have hWord : 317 < 2^w := by omega
  have hBefore : s.labelsScratch+308*R+36 = dest-1 := by
    dsimp [s,nativeCoverSpace,dest,nativeCoverSolverStart]
    omega
  have hRead : mem 1 = ell := rfl
  have hCount : mem 2 = R := rfl
  have hSrc : 3+2*R = s.keysSource := rfl
  have hHeader : 1 < s.keysSource := by dsimp [s,nativeCoverSpace]; omega
  have hInit : ListAt mem 3 (endpointWords records) := nativeCoverInput_records n ell records
  obtain ⟨packed,buildWork,p,hBuilt,hPrepared,hLabels,hMags,hTape,h15,_,hF,h24,hMT,hTE,hEnd,hBuildFrame,hBuildWork⟩ :=
    materializeFirstRequest_runs (w := w) (bits := fun _ => false) (pos := 0) (opsBase := layout.opsBase)
      (radix := n) (ellAt := 1) s records rank hRank layout.sortAt layout.translateAt layout.rowAt layout.zeroAt
      layout.builderAt layout.headerAt layout.arcAt layout.localAt layout.rankedAt layout.supplyAt
      layout.headerBlockAt layout.arcBlockAt layout.fieldAt hCap hRadix hRange (nativeCoverSpace_fits hDestFit)
      hSrc.le hHeader hRead (by rw [hBefore]; omega) hInit
  let q := preparedSplitRequest p ell
  let I := q.externalInstance
  let M := q.arcs.length+1
  let mags := packed.regs 20
  let tape := packed.regs 22
  have hM : 1 ≤ M := by dsimp only [M]; omega
  have hMUpper : M ≤ 13*R+2 := by
    dsimp only [M,q]
    rw [preparedSplitRequest_length,hPrepared.edges_length_eq]
    have hSmall := hPrepared.size_le.trans (Nat.mul_le_mul_left 2 (strictRecords_length_le records))
    have hm := strictRecords_length_le records
    omega
  obtain ⟨hDim,hMagnitude⟩ := splitRequest_dataBound_rows p ell
  have hEncodeLen : I.encode.length ≤ 13*M := by
    have hSmall := q.externalInput_words hMagnitude
    change I.encode.length ≤ 3+10*q.arcs.length+3*(4*p.labels.size+2) at hSmall
    change 4*p.labels.size+2 ≤ M at hDim
    have hEq : M = q.arcs.length+1 := rfl
    omega
  have hExp : wordSize solver.wordConstant I.encode ≤ b := by
    apply (packed_guestWidth_le q solver hDim hMagnitude).trans
    have hLog := Nat.log_mono_right (b := 2) hMUpper
    have h := Nat.mul_le_mul_left solver.wordConstant
      (show 2*Nat.log 2 M+8 ≤ 2*Nat.log 2 (13*R+2)+8 by omega)
    exact h.trans hGuest
  have hDataSmall : 18*M^2 < 2^b :=
    (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left hMUpper 2)).trans_lt hData
  have hSquare : M ≤ M^2 := by nlinarith only [Nat.mul_le_mul_left M hM]
  have hLen : I.encode.length < 2^b := by omega
  have hRoom : dest+I.encode.length+2^(wordSize solver.wordConstant I.encode+1)+2 ≤ 2^w :=
    (successive_encoded_guest_buffers (len₂ := 0) (gap := 0) (w₂ := 0)
      hStart hLen (Nat.two_pow_pos _) (Nat.zero_le _) hExp (Nat.zero_le _)).1
  have hTapeBelow : tape+3*(requestFields I).length ≤ dest-1 := by
    change packed.regs 22+3*(requestFields I).length = packed.regs 23 at hTE
    exact hTE.le.trans (hEnd.trans hBefore.le)
  have hMagsBelow : mags+(inputMagnitudes I).length ≤ dest := by
    rw [← requestFields_length,show mags+(requestFields I).length = tape from hMT]
    exact (Nat.le_add_right tape _).trans (hTapeBelow.trans (Nat.sub_le _ _))
  have hOldZero : ZeroFrom mem dest := by
    intro i hi
    unfold mem initMem
    apply List.getD_eq_default
    have hLen : (nativeCoverInput n ell records).length = 3+2*R := by
      simp [nativeCoverInput,R]
      omega
    rw [hLen]
    dsimp only [dest,nativeCoverSolverStart] at hi
    omega
  have hZero : ZeroFrom packed.mem dest := by
    intro i hi
    exact (hBuildFrame i (Or.inr (hBefore.le.trans ((Nat.sub_le _ _).trans hi)))).trans (hOldZero i hi)
  have hReadPacked : packed.mem 2 = R :=
    (hBuildFrame 2 (Or.inl (by dsimp [s,nativeCoverSpace]; omega))).trans hCount
  have hStartPos : 0 < dest := by dsimp only [dest,nativeCoverSolverStart]; omega
  have hDataFit : 18*M^2 < 2^w := by have := hDataSmall; omega
  obtain ⟨first,solved,next,decoded,solveWork,_,hOpt,hRun,hPtr,hValues,hDecodedEnd,hNext,hZeroNext,hKeeps,hCost,hNextExact⟩ :=
    solver.solveFirstAndExpose_runs q hDim hMagnitude (splitRequest_has_feasible_rows hPrepared ell)
      (w := w) (pos := packed.pos) calls.encodeAt calls.solveAt calls.widthAt calls.fieldsAt
      calls.scanAt calls.logAt calls.inputFieldAt calls.intAt calls.runnerAt calls.decodeLoopAt calls.decodeWordAt
      hMags hTape hMagsBelow (hTapeBelow.trans (Nat.sub_le _ _)) hStartPos hZero hDataFit hRoom
  let called := {solved with regs := Function.update packed.regs 26 next}
  have hArg : evalArgs w packed firstSolveArgs = some [mags,tape,(requestFields I).length,dest] := by
    have hEval := firstSolveAddress_eval (w := w) hReadPacked hWord hDestFit
    change firstSolveAddress.eval w packed = some dest at hEval
    simp only [firstSolveArgs,evalArgs,hEval,Expr.eval,hF,mags,tape,I,q]
  have hCall : Runs w host (fun _ => false) (.call 26 solveProc firstSolveArgs) packed .normal called (solveWork+10) := by
    exact runs_call_iff.mpr ⟨_,_,.returned next,solved,solveWork,hArg,hSolve,hRun,rfl,rfl,by
      simp [firstSolveArgs,firstSolveAddress,argsSize,Expr.size]; omega⟩
  have hReadCalled : called.mem 2 = R := (hKeeps 2 (by dsimp only [dest,nativeCoverSolverStart]; omega)).trans hReadPacked
  have hFeat := firstSolveAddress_eval (w := w) hReadCalled hWord hDestFit
  change firstSolveAddress.eval w called = some dest at hFeat
  let after := {called with regs := Function.update called.regs 27 decoded}
  have hPrev : dest-1 < 2^w := by omega
  have hOne : 1 < 2^w := by omega
  have hLoad : Runs w host (fun _ => false) readDecodedAddress called .normal after 10 := by
    refine runs_assign_iff.mpr ⟨decoded,?_,rfl,rfl,?_⟩
    · simp [hFeat,Expr.eval,BinOp.eval,hOne,hPrev,called,hPtr]
    · rfl
  have hRegs (i : ℕ) (hi : i ≠ 26) (hj : i ≠ 27) : after.regs i = packed.regs i := by
    simp [after,called,Function.update_of_ne hi,Function.update_of_ne hj]
  have hLabels' (v : Fin p.labels.size) : p.label v =
      after.mem (s.labelsDest+after.mem (after.regs 14+v.val)) ∧
      after.regs 14+v.val < dest-1 ∧ s.labelsDest+after.mem (after.regs 14+v.val) < dest-1 := by
    obtain ⟨hVal,hIdx,hAddr⟩ := hLabels v
    have hIdx' : packed.regs 14+v.val < dest-1 := hIdx.trans_le hBefore.le
    have hAddr' : s.labelsDest+packed.mem (packed.regs 14+v.val) < dest-1 := hAddr.trans_le hBefore.le
    rw [hRegs 14 (by decide) (by decide)]
    change p.label v = solved.mem (s.labelsDest+solved.mem (packed.regs 14+v.val)) ∧
      packed.regs 14+v.val < dest-1 ∧ s.labelsDest+solved.mem (packed.regs 14+v.val) < dest-1
    rw [hKeeps _ hIdx',hKeeps _ hAddr']
    exact ⟨hVal,hIdx',hAddr'⟩
  have hTaped (i : ℕ) (hi : i < (fieldsInput (requestFields I)).length) :
      after.mem (tape+i) = (fieldsInput (requestFields I))[i] := by
    have hIndex : i < 3*(requestFields I).length := by simpa only [fieldsInput_length] using hi
    exact (hKeeps (tape+i) ((Nat.add_lt_add_left hIndex tape).trans_le hTapeBelow)).trans (hTape i hi)
  have hTail : Runs w host (fun _ => false) (.call 26 solveProc firstSolveArgs ;; readDecodedAddress)
      packed .normal after (solveWork+21) :=
    runs_seq_iff.mpr (Or.inr ⟨called,solveWork+10,10,hCall,hLoad,by omega⟩)
  refine ⟨after,p,first,buildWork+solveWork+22,?_,hPrepared,hOpt,hLabels',?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    hReadCalled,?_⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨packed,buildWork,solveWork+21,hBuilt,hTail,by omega⟩)
  · simpa [after,called] using hValues
  · simpa [after,called] using hDecodedEnd
  · simpa [after,called] using hZeroNext
  · simpa [after,called] using hNext
  · rw [hRegs 22 (by decide) (by decide)]
    exact hTaped
  · rw [hRegs 22 (by decide) (by decide)]
    exact hTapeBelow
  · exact (hRegs 15 (by decide) (by decide)).trans h15
  · exact (hRegs 24 (by decide) (by decide)).trans h24
  · have hBound : solveWork ≤ preparedCallBound solver q+19 := by
      unfold preparedCallBound
      dsimp only
      omega
    change buildWork ≤ 3383*R+840*R*(Nat.log 2 (2*R+1)+1)+930 at hBuildWork
    change buildWork+solveWork+22 ≤ 3383*R+840*R*(Nat.log 2 (2*R+1)+1)+975+preparedCallBound solver q
    omega
  · have hPower := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hExp
    change next = dest+I.encode.length+1+2^(wordSize solver.wordConstant I.encode) at hNextExact
    have hBound : next ≤ 3*2^b := by omega
    simpa [after,called] using hBound
  · change dest ≤ next
    change next = dest+I.encode.length+1+2^(wordSize solver.wordConstant I.encode) at hNextExact
    rw [hNextExact]
    calc
      dest ≤ dest+I.encode.length := Nat.le_add_right _ _
      _ ≤ dest+I.encode.length+1 := Nat.le_add_right _ _
      _ ≤ _ := Nat.le_add_right _ _

end GreedyShortcuts.ChainCoverFlow.SparseInput
