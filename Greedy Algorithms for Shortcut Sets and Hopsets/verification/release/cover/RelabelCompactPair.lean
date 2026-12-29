import CollectAndSortInput

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM MinCostFlow.DynSpanner.Program

private def loadEndpoints : Stmt :=
  .assign 5 (.load (.reg 2)) ;;
  .assign 6 (.bin .div (.reg 5) (.reg 3)) ;;
  .assign 7 (.bin .mod (.reg 5) (.reg 3))

private def findEndpoint (sortBase dst idx : ℕ) : Stmt :=
  .call dst (sortBase+sortIdxBinSearch) [.reg 0,.reg 1,.reg idx]

private def storeEndpoints : Stmt :=
  .store (.reg 4) (.reg 8) ;;
  .store (.bin .add (.reg 4) (.const 1)) (.reg 9)

/-- Read an actual packed key, decode both labels, and write their
positions in the strictly increasing vertex list. -/
def relabelCompactPair (sortBase : ℕ) : Stmt :=
  loadEndpoints ;; findEndpoint sortBase 8 6 ;; findEndpoint sortBase 9 7 ;; storeEndpoints

private theorem findEndpoint_runs {w sortBase dst idx a key : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State} (labels : List ℕ)
    (hSort : host.HasAt sortBase (sortProcs sortBase)) (hBits : 16 ≤ 2^w)
    (hFit : a+labels.length < 2^w) (hKey : key < 2^w)
    (hOrder : labels.Pairwise (· < ·)) (hLabels : ListAt st.mem a labels)
    (hWords : ∀ v ∈ labels, v < 2^w) (hMem : key ∈ labels)
    (hA : st.regs 0 = a) (hN : st.regs 1 = labels.length) (hAt : st.regs idx = key) :
    ∃ finish work, Runs w host bits (findEndpoint sortBase dst idx) st .normal finish work ∧
      finish.regs dst = labels.idxOf key ∧ finish.mem = st.mem ∧
      (∀ i, i ≠ dst → finish.regs i = st.regs i) ∧ work ≤ 45*(Nat.log 2 (labels.length+1)+1)+24 := by
  let C := binSearchOptContract w labels key
  have hFitArgs : ∀ v ∈ [a,labels.length,key], v < 2^w := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro v hv
    rcases hv with rfl | rfl | rfl <;> omega
  have hPre : C.pre [a,labels.length,key] st.mem := ⟨a,rfl,hBits,hFit,hKey,hOrder,hLabels,hWords⟩
  obtain ⟨finish,c,v,hRun,hPost,hReg,hOther,hCost⟩ :=
    runs_call_of_meetsContract (w := w) (r := dst) (st := st) (C := C)
      (args := [.reg 0,.reg 1,.reg idx])
      (binSearchOpt_meetsContract (bSort := sortBase) hSort)
      (by simp [evalArgs,Expr.eval,hA,hN,hAt]) hFitArgs hPre bits
  obtain ⟨_,_,hSame,_,hSome⟩ := hPost
  have hNonempty : 0 < labels.length := List.length_pos_of_mem hMem
  refine ⟨finish,c,hRun,hReg.trans ((hSome hNonempty).2.2 hMem),hSame,hOther,?_⟩
  have h : c ≤ argsSize [.reg 0,.reg 1,.reg idx]+(45*(Nat.log 2 (labels.length+1)+1)+20)+1 := hCost
  simp [argsSize,Expr.size] at h
  omega

theorem relabelCompactPair_runs {w radix sortBase a cursor dest pos u v : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} (labels : List ℕ)
    (hSort : host.HasAt sortBase (sortProcs sortBase)) (hBits : 16 ≤ 2^w)
    (hLabels : ListAt mem a labels) (hOrder : labels.Pairwise (· < ·))
    (hWords : ∀ x ∈ labels, x < 2^w) (hu : u ∈ labels) (hv : v ∈ labels)
    (hBound : v < radix)
    (hInput : mem cursor = compactEdgeKey radix (u,v))
    (hLabelAddr : a+labels.length < 2^w) (hDest : dest+2 ≤ 2^w) :
    ∃ finish work, Runs w host bits (relabelCompactPair sortBase)
      (startState [a,labels.length,cursor,radix,dest] mem pos) .normal finish work ∧
      ListAt finish.mem dest [labels.idxOf u,labels.idxOf v] ∧
      (∀ i, i < dest ∨ dest+2 ≤ i → finish.mem i = mem i) ∧
      work ≤ 90*(Nat.log 2 (labels.length+1)+1)+73 := by
  let st := startState [a,labels.length,cursor,radix,dest] mem pos
  let k := compactEdgeKey radix (u,v)
  let r := Function.update (Function.update (Function.update st.regs 5 k) 6 u) 7 v
  let loaded := {st with regs := r}
  have hDivides := compactEdgeKey_quot_rem (e := (u,v)) hBound
  have hDiv : k/radix = u := congrArg Prod.fst hDivides
  have hRem : k%radix = v := congrArg Prod.snd hDivides
  have hLoad : Runs w host bits loadEndpoints st .normal loaded 13 := by
    refine ⟨3,?_⟩
    simp [loadEndpoints,exec,Expr.eval,Expr.size,BinOp.eval,st,startState,loaded,r,hInput,
      hDiv,hRem,hWords u hu,hWords v hv,k]
  obtain ⟨mid,c₁,hRun₁,hU,hSame₁,hRegs₁,hCost₁⟩ := findEndpoint_runs (w := w)
    (bits := bits) (dst := 8) (idx := 6) (st := loaded) (a := a) (key := u) labels hSort hBits
      hLabelAddr (hWords u hu) hOrder hLabels hWords hu (by rfl) (by rfl) (by rfl)
  obtain ⟨after,c₂,hRun₂,hV,hSame₂,hRegs₂,hCost₂⟩ := findEndpoint_runs (w := w)
    (bits := bits) (dst := 9) (idx := 7) (st := mid) (a := a) (key := v) labels hSort hBits
      hLabelAddr (hWords v hv) hOrder (hSame₁.symm ▸ hLabels) hWords hv
      (hRegs₁ 0 (by decide)) (hRegs₁ 1 (by decide)) (hRegs₁ 7 (by decide))
  have hAfterDest : after.regs 4 = dest := (hRegs₂ 4 (by decide)).trans (hRegs₁ 4 (by decide))
  have hAfterU : after.regs 8 = labels.idxOf u := (hRegs₂ 8 (by decide)).trans hU
  let result := Function.update (Function.update after.mem dest (labels.idxOf u)) (dest+1) (labels.idxOf v)
  let finish := {after with mem := result}
  have hStore : Runs w host bits storeEndpoints after .normal finish 9 := by
    have hAt : dest+1 < 2^w := by omega
    have hOne : 1 < 2^w := by omega
    refine ⟨2,?_⟩
    simp [storeEndpoints,exec,Expr.eval,Expr.size,BinOp.eval,hAfterDest,hAfterU,hV,finish,result,hAt,hOne]
  have tail₂ : Runs w host bits (.seq (findEndpoint sortBase 9 7) storeEndpoints) mid .normal finish (c₂+10) :=
    runs_seq_iff.mpr (Or.inr ⟨after,c₂,9,hRun₂,hStore,by omega⟩)
  have tail₁ : Runs w host bits (.seq (findEndpoint sortBase 8 6)
      (.seq (findEndpoint sortBase 9 7) storeEndpoints)) loaded .normal finish (c₁+c₂+11) :=
    runs_seq_iff.mpr (Or.inr ⟨mid,c₁,c₂+10,hRun₁,tail₂,by omega⟩)
  refine ⟨finish,c₁+c₂+25,runs_seq_iff.mpr (Or.inr ⟨loaded,13,c₁+c₂+11,hLoad,tail₁,by omega⟩),?_,?_,by omega⟩
  · apply listAt_cons.mpr
    constructor
    · simp [finish,result]
    · exact listAt_singleton.mpr (by simp [finish,result])
  · intro i hi
    have hN₁ : i ≠ dest := by omega
    have hN₂ : i ≠ dest+1 := by omega
    have hSame : after.mem i = mem i := congrFun (hSame₂.trans hSame₁) i
    simpa [finish,result,Function.update_of_ne hN₁,Function.update_of_ne hN₂] using
      hSame

end GreedyShortcuts.ChainCoverFlow.SparseInput
