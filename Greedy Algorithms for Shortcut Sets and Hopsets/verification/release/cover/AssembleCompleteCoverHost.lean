import AssembleRawCoverHost
import NativeExtractCover

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput

private def placedExtraction (base : ℕ) : NativeExtractionProcedures :=
  ⟨base+1,base+2,base+3,base+4,base+5,
    ⟨base+6,base+7,base+8,base+9,⟨base+10,base+11,base+12,base+13,base+14,base+15,base+16⟩⟩,
    ⟨base+17,base+18,base+19,base+20⟩⟩

def completeExtractionBodies (base : ℕ) : List Stmt :=
  let p := placedExtraction base
  let s := p.sweepBodies
  let q := s.quota
  [nativeExtractCover p,log2Word,loadPositiveSplitRows,seedTokenDirectory q.insert,
    sweepReturningHeap s,finishOwnerOutput p.outputBodies,claimFlowVertex s.directory,
    pickDirectoryToken s.pick,pickTokenRoot,scatterPositiveSplitProcedure q.transfer,
    transferTokenQuota q.slice q.merge,sliceTokenDirectory q.split,splitTokenBlockProcedure,
    mergeTokenDirectories q.move,moveTokenBlock q.insert,insertTokenBlock q.insert q.join,joinTokenRoots,
    collectCoverMarks,emitCoverOutput p.outputBodies.chain,emitCoverChain,copyCoverWords]

private def rowCountAfterSolve : Expr := .load (.bin .add (.reg 22) (.const 4))
private def rowsAfterSolve : Expr := .bin .add (.reg 22) (.const 6)
private def labelsAfterSolve : Expr := .bin .add (.const 3) (.bin .mul (.const 6) (.load (.const 2)))

private def finishAfterSolveArgs : List Expr :=
  [.reg 15,.reg 24,rowCountAfterSolve,rowsAfterSolve,.reg 27,.reg 26,.reg 14,labelsAfterSolve]

def completeCoverFinish (base : ℕ) : Stmt := .call 28 base finishAfterSolveArgs ;; .ret (.reg 28)

/-- The complete linked program, including output in the standard
address-zero convention. -/
def completeNativeCoverProgram (solver : WordRAMCostedSolver) : Program :=
  nativeCoverProgram solver completeCoverFinish completeExtractionBodies

private theorem extractionProcedureAt (solver : WordRAMCostedSolver) {i : ℕ} (hi : i<21) :
    (completeNativeCoverProgram solver).procs[nativeCoverExtractionBase solver+i]? =
      (completeExtractionBodies (nativeCoverExtractionBase solver))[i]? := by
  have h := nativeCoverProgram_extractionAt solver completeCoverFinish completeExtractionBodies
  exact (h i hi).trans ((List.getElem?_eq_getElem hi).symm)

private theorem placedExtraction_provided (solver : WordRAMCostedSolver) :
    (placedExtraction (nativeCoverExtractionBase solver)).Provided (completeNativeCoverProgram solver) := by
  have atSlot {i : ℕ} (hi : i<21) := extractionProcedureAt solver hi
  refine ⟨(atSlot (i := 1) (by decide)).trans rfl,(atSlot (i := 2) (by decide)).trans rfl,
    (atSlot (i := 3) (by decide)).trans rfl,(atSlot (i := 4) (by decide)).trans rfl,
    (atSlot (i := 5) (by decide)).trans rfl,?_,?_⟩
  · exact ⟨(atSlot (i := 6) (by decide)).trans rfl,(atSlot (i := 7) (by decide)).trans rfl,
      (atSlot (i := 8) (by decide)).trans rfl,(atSlot (i := 9) (by decide)).trans rfl,
      ⟨(atSlot (i := 10) (by decide)).trans rfl,(atSlot (i := 11) (by decide)).trans rfl,
        (atSlot (i := 12) (by decide)).trans rfl,(atSlot (i := 13) (by decide)).trans rfl,
        (atSlot (i := 14) (by decide)).trans rfl,(atSlot (i := 15) (by decide)).trans rfl,
        (atSlot (i := 16) (by decide)).trans rfl⟩⟩
  · exact ⟨(atSlot (i := 17) (by decide)).trans rfl,(atSlot (i := 18) (by decide)).trans rfl,
      (atSlot (i := 19) (by decide)).trans rfl,(atSlot (i := 20) (by decide)).trans rfl⟩

private theorem requestTapeHeader {n tape : ℕ} {mem : ℕ → ℕ} (q : Request n)
    (h : ListAt mem tape (fieldsInput (requestFields q.externalInstance))) :
    mem (tape+4) = q.arcs.length ∧ 6+15*q.arcs.length ≤ 3*(requestFields q.externalInstance).length := by
  have hFields : requestFields q.externalInstance =
      [.unsigned n,.unsigned q.arcs.length]++q.arcs.flatMap splitRowFields++q.supply.toList.map .signed := by
    simp only [requestFields,Request.externalInstance,MinCostFlow.Instance.m,List.length_map,List.flatMap_map]
    rfl
  have hWords : fieldsInput (requestFields q.externalInstance) =
      [0,n,0,0,q.arcs.length,0]++splitRowTape q.arcs++fieldsInput (q.supply.toList.map .signed) := by
    rw [hFields,fieldsInput,List.flatMap_append,List.flatMap_append,List.flatMap_assoc]
    rfl
  have hPrefix := (listAt_append.mp (listAt_append.mp (hWords ▸ h)).1).1
  refine ⟨hPrefix 4 (by change 4<6; decide),?_⟩
  have he := congrArg List.length hWords
  simp only [fieldsInput_length,List.length_append,splitRowTape_length,List.length_cons,List.length_nil] at he
  omega

set_option maxHeartbeats 1100000 in
theorem completeCoverFinish_runs {total ell w : ℕ} (solver : WordRAMCostedSolver)
    (records : List (ℕ × ℕ)) {p : Prepared} (first : List ℕ) {st : State}
    (hp : p.Matches records) (hRange : ∀ e ∈ records, e.1 < total ∧ e.2 < total)
    (hEll : 0<ell) (hTotal : ell≤total)
    (hOpt : (preparedSplitRequest p ell).ReturnedOptimum first)
    (hLabels : ∀ j : Fin p.labels.size,
      p.label j = st.mem ((nativeCoverSpace records.length).labelsDest+st.mem (st.regs 14+j.val)) ∧
      st.regs 14+j.val < nativeCoverSolverStart records.length-1 ∧
      (nativeCoverSpace records.length).labelsDest+st.mem (st.regs 14+j.val) <
        nativeCoverSolverStart records.length-1)
    (hValues : ListAt st.mem (st.regs 27) first) (hAmounts : st.regs 27+first.length < st.regs 26)
    (hZero : ZeroFrom st.mem (st.regs 26))
    (hTape : ListAt st.mem (st.regs 22) (fieldsInput (requestFields (preparedSplitRequest p ell).externalInstance)))
    (hTapeBelow : st.regs 22+3*(requestFields (preparedSplitRequest p ell).externalInstance).length ≤
      nativeCoverSolverStart records.length-1)
    (hN : st.regs 15 = p.labels.size) (hK : st.regs 24 = min ell p.labels.size)
    (hCount : st.mem 2 = records.length) (hFront : nativeCoverSolverStart records.length ≤ st.regs 26)
    (hSpace : nativeExtractLimit (st.regs 26) p.labels.size (min ell p.labels.size)
      (preparedSplitRequest p ell).arcs.length < 2^w)
    (hWord : 16 ≤ 2^w) (hHeight : 2^((min ell p.labels.size).log2+1) < 2^w) :
    ∃ after out work, Runs w (completeNativeCoverProgram solver) (fun _ => false)
      (completeCoverFinish (nativeCoverExtractionBase solver)) st (.returned (decodedCoverWords out).length) after work ∧
      ListAt after.mem 0 (decodedCoverWords out) ∧ out.Realizes records total ell ∧
      out.slots = min ell p.labels.size ∧
      work ≤ nativeExtractWork p.labels.size (min ell p.labels.size) (preparedSplitRequest p ell).arcs.length+26 := by
  let q := preparedSplitRequest p ell
  let arena := st.regs 26
  let R := records.length
  let L : CoverLabelTape := ⟨st.regs 14,(nativeCoverSpace R).labelsDest⟩
  have hNative : nativeCoverSolverStart R ≤ arena := hFront
  have hArena : arena < 2^w := by
    unfold nativeExtractLimit nativeTransportLayout at hSpace
    dsimp only at hSpace
    omega
  have hLabel : L.Holds st.mem arena p.label := by
    refine ⟨fun j => (hLabels j).2.1.trans_le (by omega),
      fun j => (hLabels j).2.2.trans_le (by omega),fun j => (hLabels j).1.symm⟩
  obtain ⟨hRead,hLength⟩ := requestTapeHeader q hTape
  have hFields : st.regs 22+6+15*q.arcs.length ≤ arena := by
    change st.regs 22+3*(requestFields q.externalInstance).length ≤ nativeCoverSolverStart R-1 at hTapeBelow
    omega
  let base := nativeCoverExtractionBase solver
  let pcode := placedExtraction base
  obtain ⟨wrote,work,out,hRun,hOut,hReal,hSlots,hWork⟩ :=
    nativeExtractCover_runs (bits := fun _ => false) (labels := L) (pos := st.pos) first hp hRange hEll hTotal
      (placedExtraction_provided solver) hOpt hTape hValues hLabel hFields hAmounts.le hZero hSpace hWord hHeight
  let after := {wrote with regs := Function.update st.regs 28 (decodedCoverWords out).length}
  have hCall : Runs w (completeNativeCoverProgram solver) (fun _ => false)
      (.call 28 base finishAfterSolveArgs) st .normal after (work+19) := by
    have hAt : (completeNativeCoverProgram solver).procs[base]? = some (nativeExtractCover pcode) := by
      have h0 := extractionProcedureAt solver (i := 0) (by decide)
      rw [Nat.add_zero] at h0
      exact h0
    refine runs_call_iff.mpr ⟨_,_,.returned (decodedCoverWords out).length,wrote,work,?_,hAt,hRun,rfl,rfl,?_⟩
    · have hFour : 4<2^w := by omega
      have hSix : 6<2^w := by omega
      have hThree : 3<2^w := by omega
      have hTwo : 2<2^w := by omega
      have h4 : st.regs 22+4<2^w := by omega
      have h6 : st.regs 22+6<2^w := by omega
      have hLabelFit : 3+6*R < 2^w := by
        have hD : 317*R+40≤arena := hNative
        omega
      have hOffset : 6*R < 2^w := by omega
      simp [finishAfterSolveArgs,rowCountAfterSolve,rowsAfterSolve,labelsAfterSolve,evalArgs,Expr.eval,BinOp.eval,
        hFour,hSix,hThree,hTwo,h4,h6,hLabelFit,hOffset,hCount,hRead,hN,hK,nativeExtractionArgs,L,nativeCoverSpace,R]
      exact ⟨rfl,rfl⟩
    · simp [finishAfterSolveArgs,rowCountAfterSolve,rowsAfterSolve,labelsAfterSolve,argsSize,Expr.size]
      omega
  have hRet : Runs w (completeNativeCoverProgram solver) (fun _ => false) (.ret (.reg 28)) after
      (.returned (decodedCoverWords out).length) after 2 :=
    runs_ret_iff.mpr ⟨_,by simp [Expr.eval,after],rfl,rfl,rfl⟩
  exact ⟨after,out,work+22,runs_seq_iff.mpr (Or.inr ⟨after,work+19,2,hCall,hRet,by omega⟩),hOut,hReal,hSlots,by omega⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
