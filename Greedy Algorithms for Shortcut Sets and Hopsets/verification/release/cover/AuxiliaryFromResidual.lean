import AllocateAuxiliaryTapes
import BuildAuxiliaryTapes

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput FlowPriceTransport

private def prepareArgs : List Expr := [.reg 10,.reg 6,.reg 5,.reg 7,.reg 8]

/-- Allocate and populate the dependent second request from the first
request's dimensions and the actual emitted residual tape. -/
def auxiliaryFromResidual (builderProc : ℕ) : Stmt :=
  .seq allocateAuxiliaryTapes (.call 12 builderProc prepareArgs)

theorem auxiliaryFromResidual_runs {n w builderProc headerProc startsProc residualProc supplyProc
    headerBlock startRowProc residualRowProc arcProc arcBlock fieldProc firstDest src : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State} (rs : List (Sweep.Arc n))
    (hBuilder : host.procs[builderProc]? = some (buildAuxiliaryTapes headerProc startsProc residualProc supplyProc))
    (hHeader : host.procs[headerProc]? = some (writeRequestHeader headerBlock))
    (hHeaderBlock : host.procs[headerBlock]? = some (writeRequestBlock fieldProc 2))
    (hStarts : host.procs[startsProc]? = some (writeAuxiliaryRows startRowProc 1))
    (hStartRow : host.procs[startRowProc]? = some (writeAuxiliaryStartRow arcProc))
    (hResidual : host.procs[residualProc]? = some (writeAuxiliaryRows residualRowProc 4))
    (hResidualRow : host.procs[residualRowProc]? = some (writeAuxiliaryResidualRow arcProc))
    (hArc : host.procs[arcProc]? = some (writeRequestArc arcBlock))
    (hArcBlock : host.procs[arcBlock]? = some (writeRequestBlock fieldProc 5))
    (hSupply : host.procs[supplyProc]? = some (writeAuxiliarySupply fieldProc))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hFirst : st.regs 3 = firstDest) (hSource : st.regs 5 = src)
    (hEnd : st.regs 6 = src+4*rs.length) (hHeaderWord : st.mem (firstDest+1) = n)
    (hHeaderFit : firstDest+1 < 2^w) (hData : ListAt st.mem src (rs.flatMap residualRecord))
    (hNarrow : n ≤ src+4*rs.length) (hConst : 15 < 2^w)
    (hRoom : src+4*rs.length+4*(3+6*n+5*rs.length) < 2^w) :
    let I := (AuxiliaryModel.request rs).externalInstance
    let mags := src+4*rs.length
    let count := 3+6*n+5*rs.length
    let tape := mags+count
    let dest := mags+4*count
    ∃ finish cost, Runs w host bits (auxiliaryFromResidual builderProc) st .normal finish cost ∧
      RequestTapeWrites st.mem finish.mem tape mags (requestFields I) ∧
      finish.regs 6 = mags ∧ finish.regs 9 = count ∧ finish.regs 10 = tape ∧ finish.regs 11 = dest ∧
      finish.pos = st.pos ∧ cost ≤ 247*n+215*rs.length+206 := by
  let mags := src+4*rs.length
  let count := 3+6*n+5*rs.length
  let tape := mags+count
  let dest := mags+4*count
  obtain ⟨allocated,hAllocated,h5,h6,h7,h8,h9,h10,h11,hMem,hPos⟩ :=
    allocateAuxiliaryTapes_runs (w := w) (bits := bits) (host := host) hFirst hSource
      hEnd rfl hHeaderWord hHeaderFit hRoom
  have hDataAfter : ListAt allocated.mem src (rs.flatMap residualRecord) := hMem.symm ▸ hData
  have hFit : tape+3*(3+6*n+5*rs.length) < 2^w := by dsimp [tape,mags,count]; omega
  obtain ⟨made,work,hMade,hTapes,hMadePos,hCost⟩ := buildAuxiliaryTapes_runs (w := w) (bits := bits)
    (tape := tape) (mags := mags) (pos := allocated.pos) rs hHeader hHeaderBlock hStarts hStartRow
    hResidual hResidualRow hArc hArcBlock hSupply hField hDataAfter le_rfl hNarrow hConst le_rfl hFit
  let finish := {made with regs := Function.update allocated.regs 12 0}
  have hArgs : evalArgs w allocated prepareArgs = some [tape,mags,src,n,rs.length] := by
    simp [prepareArgs,evalArgs,Expr.eval,h10,h6,h5,h7,h8,tape,mags,count]
  have hCall : Runs w host bits (.call 12 builderProc prepareArgs) allocated .normal finish (work+6) := by
    refine runs_call_iff.mpr ⟨[tape,mags,src,n,rs.length],_,.normal,made,work,hArgs,hBuilder,hMade,rfl,rfl,?_⟩
    simp [prepareArgs,argsSize,Expr.size]
    omega
  refine ⟨finish,work+42,?_,hMem ▸ hTapes,?_,?_,?_,?_,hMadePos.trans hPos,by omega⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨allocated,35,work+6,hAllocated,hCall,by omega⟩)
  · simp [finish,h6]
  · simp [finish,h9]
  · simp [finish,h10]
  · simp [finish,h11]

end GreedyShortcuts.ChainCoverFlow.SparseInput
