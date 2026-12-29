import RequestTapeWrites
import GreedyShortcuts.ChainCoverAuxiliaryOptima

namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM PriceInput FlowPriceTransport SparseInput

private def countRows : Expr := .bin .add (.reg 3) (.reg 4)

private def addOffset (r k : ℕ) : Expr := .bin .add (.reg r) (.const k)

private def rowOffset (r base stride : ℕ) (rows : Expr) : Expr :=
  .bin .add (addOffset r base) (.bin .mul (.const stride) rows)

private def headerArgs : List Expr := [.reg 0,.reg 1,addOffset 3 1,countRows]
private def startArgs : List Expr := [addOffset 0 6,addOffset 1 2,.const 0,.reg 3,.reg 3]
private def residualArgs : List Expr :=
  [rowOffset 0 6 15 (.reg 3),rowOffset 1 2 5 (.reg 3),.reg 2,.reg 3,.reg 4]
private def supplyArgs : List Expr := [rowOffset 0 6 15 countRows,rowOffset 1 2 5 countRows,.reg 3,.reg 3]

/-- Input registers hold the field tape, magnitude tape, residual source,
number of residual vertices and number of residual rows. -/
def buildAuxiliaryTapes (headerProc startsProc residualProc supplyProc : ℕ) : Stmt :=
  .seq (.call 5 headerProc headerArgs)
    (.seq (.call 5 startsProc startArgs)
      (.seq (.call 5 residualProc residualArgs) (.call 5 supplyProc supplyArgs)))

theorem auxiliary_request_fields {n : ℕ} (rs : List (Sweep.Arc n)) :
    requestFields (AuxiliaryModel.request rs).externalInstance =
      [.unsigned (n+1),.unsigned (n+rs.length)]++
        ((List.finRange n).map artificialRow).flatMap splitRowFields++
        (rs.map auxiliaryResidualRow).flatMap splitRowFields++auxiliarySupplyFields n := by
  simp only [requestFields,Request.externalInstance,AuxiliaryModel.request,MinCostFlow.Instance.m,
    List.length_map,List.length_append,List.length_finRange,List.flatMap_map,auxiliaryArcs_eq_rows,
    List.flatMap_append,auxiliarySupplyFields_eq,List.append_assoc]
  rfl

theorem auxiliary_request_fields_length {n : ℕ} (rs : List (Sweep.Arc n)) :
    (requestFields (AuxiliaryModel.request rs).externalInstance).length = 3+6*n+5*rs.length := by
  rw [auxiliary_request_fields]
  simp only [List.length_append,rowFields_length,List.length_map,List.length_finRange,
    auxiliarySupplyFields,List.length_replicate,List.length_cons,List.length_nil]
  omega

private theorem rowOffset_eval {w r base stride count out : ℕ} {e : Expr} {st : State}
    (hReg : st.regs r = out) (hCount : e.eval w st = some count) (hStride : stride < 2^w)
    (hFit : out+base+stride*count < 2^w) :
    (rowOffset r base stride e).eval w st = some (out+base+stride*count) := by
  have hBase : base < 2^w := by omega
  have hAdd : out+base < 2^w := by omega
  have hMultiply : stride*count < 2^w := by omega
  simp [rowOffset,addOffset,Expr.eval,BinOp.eval,hReg,hCount,hBase,hAdd,hStride,hMultiply,hFit]

/-- Produce both complete buffers for the second solver. Its residual
quadruples are read directly from the preserved preceding output. -/
theorem buildAuxiliaryTapes_runs {n w headerProc startsProc residualProc supplyProc headerBlock startRowProc
    residualRowProc arcProc arcBlock fieldProc tape mags src pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} (rs : List (Sweep.Arc n))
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
    (hData : ListAt mem src (rs.flatMap residualRecord)) (hInput : src+4*rs.length ≤ mags)
    (hStart : n ≤ mags) (hConstant : 15 < 2^w)
    (hSeparate : mags+(3+6*n+5*rs.length) ≤ tape) (hFit : tape+3*(3+6*n+5*rs.length) < 2^w) :
    ∃ finish cost, Runs w host bits (buildAuxiliaryTapes headerProc startsProc residualProc supplyProc)
        (startState [tape,mags,src,n,rs.length] mem pos) .normal finish cost ∧
      RequestTapeWrites mem finish.mem tape mags (requestFields (AuxiliaryModel.request rs).externalInstance) ∧
      finish.pos = pos ∧ cost ≤ 247*n+215*rs.length+164 := by
  let m := rs.length
  let t₁ := tape+6
  let m₁ := mags+2
  let t₂ := t₁+15*n
  let m₂ := m₁+5*n
  let t₃ := t₁+15*(n+m)
  let m₃ := m₁+5*(n+m)
  let initial := startState [tape,mags,src,n,m] mem pos
  have hOne : 1 < 2^w := by omega
  have hZero : 0 < 2^w := by omega
  have hTwo : 2 < 2^w := by omega
  have hSix : 6 < 2^w := by omega
  have hFive : 5 < 2^w := by omega
  have hn : n+1 < 2^w := by omega
  have hm : n+m < 2^w := by dsimp [m]; omega
  have ht₁ : t₁ < 2^w := by dsimp [t₁]; omega
  have hm₁ : m₁ < 2^w := by dsimp [m₁]; omega
  have ht₂ : t₂ < 2^w := by dsimp [t₂,t₁]; omega
  have hm₂ : m₂ < 2^w := by dsimp [m₂,m₁]; omega
  have ht₃ : t₃ < 2^w := by dsimp [t₃,t₁,m]; omega
  have hm₃ : m₃ < 2^w := by dsimp [m₃,m₁,m]; omega
  obtain ⟨headed,hHeadRun,hHeadTape,hHeadMags,hHeadFrame,hHeadPos⟩ :=
    writeRequestHeader_runs (w := w) (bits := bits) (mem := mem) (pos := pos)
      (tape := tape) (mags := mags) (n := n+1) (m := n+m) hHeaderBlock hField ht₁.le (by omega)
  let afterHead := {headed with regs := Function.update initial.regs 5 0}
  have hHead : Runs w host bits (.call 5 headerProc headerArgs) initial .normal afterHead 80 := by
    refine runs_call_iff.mpr ⟨[tape,mags,n+1,n+m],_,.normal,headed,71,?_,hHeader,hHeadRun,rfl,rfl,rfl⟩
    simp [headerArgs,addOffset,countRows,Expr.eval,BinOp.eval,evalArgs,initial,startState,hOne,hn,hm]
  obtain ⟨started,startCost,hStartRun,hStartTape,hStartMags,hStartFrame,hStartPos,hStartCost⟩ :=
    writeAuxiliaryStartRows_runs (w := w) (bits := bits) (mem := headed.mem) (pos := headed.pos)
      (n := n) (tape := t₁) (mags := m₁) hStartRow hArc hArcBlock hField
      (by dsimp [m₁]; omega) (by dsimp [t₁,m₁]; omega) ht₂
  let afterStart := {started with regs := Function.update afterHead.regs 5 0}
  have hStartCall : Runs w host bits (.call 5 startsProc startArgs)
      afterHead .normal afterStart (startCost+10) := by
    refine runs_call_iff.mpr ⟨[t₁,m₁,0,n,n],_,.normal,started,startCost,
      ?_,hStarts,hStartRun,rfl,rfl,?_⟩
    · simp [startArgs,addOffset,Expr.eval,BinOp.eval,evalArgs,afterHead,initial,startState,
        hZero,hTwo,hSix,← show t₁ = tape+6 from rfl,← show m₁ = mags+2 from rfl,ht₁,hm₁]
    · simp [startArgs,addOffset,argsSize,Expr.size]
      omega
  have hResidualData : ListAt started.mem src (rs.flatMap residualRecord) := by
    intro i hi
    have hBefore : src+i < mags := by rw [residualRecords_length] at hi; omega
    exact (hStartFrame (src+i) (Or.inl (by dsimp [t₁]; omega)) (Or.inl (by dsimp [m₁]; omega))).trans
      ((hHeadFrame (src+i) (Or.inl (by omega)) (Or.inl hBefore)).trans (hData i hi))
  obtain ⟨residual,residualCost,hResidualRun,hResidualTape,hResidualMags,hResidualFrame,hResidualPos,hResidualCost⟩ :=
    writeAuxiliaryResidualRows_runs (w := w) (bits := bits) (mem := started.mem) (pos := started.pos)
      (tape := t₂) (mags := m₂) rs hResidualRow hArc hArcBlock hField hResidualData
      (by dsimp [m₂,m₁]; omega) (by dsimp [t₂,t₁,m₂,m₁]; omega) (by dsimp [t₂,t₁]; omega)
  let afterResidual := {residual with regs := Function.update afterStart.regs 5 0}
  have hR₀ : afterStart.regs 0 = tape := by simp [afterStart,afterHead,initial,startState]
  have hR₁ : afterStart.regs 1 = mags := by simp [afterStart,afterHead,initial,startState]
  have hR₃ : (.reg 3 : Expr).eval w afterStart = some n := by
    simp [Expr.eval,afterStart,afterHead,initial,startState]
  have hRT : (rowOffset 0 6 15 (.reg 3)).eval w afterStart = some t₂ :=
    rowOffset_eval hR₀ hR₃ hConstant ht₂
  have hRM : (rowOffset 1 2 5 (.reg 3)).eval w afterStart = some m₂ := rowOffset_eval hR₁ hR₃ hFive hm₂
  have hResidualCall : Runs w host bits (.call 5 residualProc residualArgs)
      afterStart .normal afterResidual (residualCost+18) := by
    refine runs_call_iff.mpr ⟨[t₂,m₂,src,n,m],_,.normal,residual,residualCost,
      ?_,hResidual,hResidualRun,rfl,rfl,?_⟩
    · simp only [residualArgs,evalArgs,hRT,hRM]
      simp [Expr.eval,afterStart,afterHead,initial,startState]
    · simp [residualArgs,rowOffset,addOffset,argsSize,Expr.size]
      omega
  obtain ⟨supplied,hSupplyRun,hSupplyTape,hSupplyMags,hSupplyFrame,hSupplyPos⟩ :=
    writeAuxiliarySupply_runs (w := w) (bits := bits) (mem := residual.mem) (pos := residual.pos)
      (tape := t₃) (mags := m₃) (n := n) hField (by dsimp [t₃,t₁,m]; omega)
      (by dsimp [t₃,t₁,m₃,m₁,m]; omega)
  let finish := {supplied with regs := Function.update afterResidual.regs 5 0}
  have hS₀ : afterResidual.regs 0 = tape := by simp [afterResidual,afterStart,afterHead,initial,startState]
  have hS₁ : afterResidual.regs 1 = mags := by simp [afterResidual,afterStart,afterHead,initial,startState]
  have hSCount : countRows.eval w afterResidual = some (n+m) := by
    simp [countRows,Expr.eval,BinOp.eval,afterResidual,afterStart,afterHead,initial,startState,hm]
  have hST : (rowOffset 0 6 15 countRows).eval w afterResidual = some t₃ :=
    rowOffset_eval hS₀ hSCount hConstant ht₃
  have hSM : (rowOffset 1 2 5 countRows).eval w afterResidual = some m₃ := rowOffset_eval hS₁ hSCount hFive hm₃
  have hSupplyCall : Runs w host bits (.call 5 supplyProc supplyArgs) afterResidual .normal finish (42*n+49) := by
    refine runs_call_iff.mpr ⟨[t₃,m₃,n,n],_,.normal,supplied,42*n+28,
      ?_,hSupply,hSupplyRun,rfl,rfl,?_⟩
    · simp only [supplyArgs,evalArgs,hST,hSM]
      simp [Expr.eval,afterResidual,afterStart,afterHead,initial,startState]
    · simp [supplyArgs,rowOffset,addOffset,countRows,argsSize,Expr.size]
      omega
  let headFields := ([.unsigned (n+1),.unsigned (n+m)] : List PackedField)
  let startFields := ((List.finRange n).map artificialRow).flatMap splitRowFields
  let residualFields := (rs.map auxiliaryResidualRow).flatMap splitRowFields
  let supplyFields := auxiliarySupplyFields n
  have hL₁ : headFields.length = 2 := rfl
  have hL₂ : startFields.length = 5*n := by
    simp only [startFields,rowFields_length,List.length_map,List.length_finRange]
  have hL₃ : residualFields.length = 5*m := by
    simp only [residualFields,rowFields_length,List.length_map,m]
  have hL₄ : supplyFields.length = n+1 := by simp [supplyFields,auxiliarySupplyFields]
  have hPackedHead : RequestTapeWrites mem headed.mem tape mags headFields := ⟨hHeadTape,hHeadMags,hHeadFrame⟩
  have hPackedStart : RequestTapeWrites headed.mem started.mem t₁ m₁ startFields := by
    refine ⟨?_,?_,?_⟩
    · simpa only [startFields,rowFields_words] using hStartTape
    · simpa only [startFields,rowFields_magnitudes] using hStartMags
    · rw [hL₂]
      intro i h₁ h₂
      exact hStartFrame i (by omega) h₂
  have hPackedResidual : RequestTapeWrites started.mem residual.mem t₂ m₂ residualFields := by
    refine ⟨?_,?_,?_⟩
    · simpa only [residualFields,rowFields_words] using hResidualTape
    · simpa only [residualFields,rowFields_magnitudes] using hResidualMags
    · rw [hL₃]
      intro i h₁ h₂
      exact hResidualFrame i (by change i < t₂ ∨ t₂+15*m ≤ i; omega) h₂
  have hPackedSupply : RequestTapeWrites residual.mem supplied.mem t₃ m₃ supplyFields := by
    exact ⟨hSupplyTape,hSupplyMags,by rw [hL₄]; exact hSupplyFrame⟩
  have hPairs := hPackedHead.append (rest := startFields)
    (by change RequestTapeWrites headed.mem started.mem t₁ m₁ startFields; exact hPackedStart)
    (by rw [hL₁,hL₂]; omega)
  have hJoined := hPairs.append (rest := residualFields)
    (by
      rw [List.length_append,hL₁,hL₂]
      have ht : tape+3*(2+5*n) = t₂ := by dsimp [t₂,t₁]; omega
      have hm : mags+(2+5*n) = m₂ := by dsimp [m₂,m₁]; omega
      rw [ht,hm]
      exact hPackedResidual)
    (by rw [List.length_append,hL₁,hL₂,hL₃]; dsimp [m]; omega)
  have hAll := hJoined.append (rest := supplyFields)
    (by
      rw [List.length_append,List.length_append,hL₁,hL₂,hL₃]
      have ht : tape+3*(2+5*n+5*m) = t₃ := by dsimp [t₃,t₁]; omega
      have hm : mags+(2+5*n+5*m) = m₃ := by dsimp [m₃,m₁]; omega
      rw [ht,hm]
      exact hPackedSupply)
    (by rw [List.length_append,List.length_append,hL₁,hL₂,hL₃,hL₄]; dsimp [m]; omega)
  have hSuffix : Runs w host bits (.seq (.call 5 residualProc residualArgs) (.call 5 supplyProc supplyArgs))
      afterStart .normal finish (residualCost+42*n+68) :=
    runs_seq_iff.mpr (Or.inr ⟨afterResidual,_,_,hResidualCall,hSupplyCall,by omega⟩)
  have hMiddle : Runs w host bits (.seq (.call 5 startsProc startArgs)
      (.seq (.call 5 residualProc residualArgs) (.call 5 supplyProc supplyArgs)))
      afterHead .normal finish (startCost+residualCost+42*n+79) :=
    runs_seq_iff.mpr (Or.inr ⟨afterStart,_,_,hStartCall,hSuffix,by omega⟩)
  refine ⟨finish,startCost+residualCost+42*n+160,?_,?_,?_,by omega⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨afterHead,_,_,hHead,hMiddle,by omega⟩)
  · rw [auxiliary_request_fields]
    exact hAll
  · exact hSupplyPos.trans (hResidualPos.trans (hStartPos.trans hHeadPos))

end GreedyShortcuts.ChainCoverFlow.WordCodec
