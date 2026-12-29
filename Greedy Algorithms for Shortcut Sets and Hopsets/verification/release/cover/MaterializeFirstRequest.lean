import RankedCompactPrepared
import AllocateFirstRequest

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput MinCostFlow.DynSpanner.Program MinCostFlow.Spanner

private def firstRequestArgs : List Expr :=
  [.reg 22,.reg 20,.reg 16,.reg 15,.reg 19,.reg 18,.reg 24]

/-- From a raw two-word original edge array, compute the compact order,
its inverse, both exact first-request tapes, and their ending address. -/
def materializeFirstRequest (translateBase rowProc zeroBase builderProc ellAt : ℕ) : Stmt :=
  materializeAndSortDag translateBase rowProc zeroBase ;;
  indexTopologicalOrder ;;
  allocateFirstRequest ellAt ;;
  .call 25 builderProc firstRequestArgs

private theorem requestFields_of_reindexing (p : Prepared) (ell n : ℕ) (hSize : p.labels.size = n)
    (rows : List (Fin n × Fin n)) (rank : Fin n → Fin n)
    (hRows : p.edges = rows.map (fun e =>
      (Fin.cast hSize.symm (rank e.1),Fin.cast hSize.symm (rank e.2)))) :
    requestFields (preparedSplitRequest p ell).externalInstance =
      firstSplitTapeFields rows rank (min ell n) := by
  subst n
  exact firstSplitTapeFields_request p ell rows rank hRows

private theorem order_length {n : ℕ} {order : List (Fin n)} (hNodup : order.Nodup)
    (hFull : ∀ v, v ∈ order) : order.length = n := by
  have hSet : order.toFinset = Finset.univ := by ext v; simp [hFull]
  rw [← List.toFinset_card_of_nodup hNodup,hSet,Finset.card_univ,Fintype.card_fin]

set_option maxHeartbeats 800000 in
/-- The initialized raw stage builds the exact checked request for a
matching DAG, preserving access to original labels through the emitted order. -/
theorem materializeFirstRequest_runs {w radix sortBase translateBase opsBase rowProc zeroBase
    builderProc headerProc arcProc localProc rankedProc supplyProc headerBlock arcBlock fieldProc
    ellAt ell src pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} (space : CompactSortSpace)
    (records : List (ℕ × ℕ)) (rank : ℕ → ℕ)
    (hRank : ∀ e ∈ records, e.1 ≠ e.2 → rank e.1 < rank e.2)
    (hSort : host.HasAt sortBase (sortProcs sortBase))
    (hTranslate : host.HasAt translateBase (gtProcs sortBase opsBase))
    (hRow : host.procs[rowProc]? = some (relabelCompactPair sortBase))
    (hZero : host.HasAt zeroBase zeroRangeProcs)
    (hBuilder : host.procs[builderProc]? = some (buildFirstSplitTapes headerProc arcProc localProc rankedProc supplyProc))
    (hHead : host.procs[headerProc]? = some (writeRequestHeader headerBlock))
    (hArc : host.procs[arcProc]? = some (writeRequestArc arcBlock))
    (hLocal : host.procs[localProc]? = some (writeAllSplitVertexArcs arcProc))
    (hRanked : host.procs[rankedProc]? = some (writeRankedSplitArcs arcProc))
    (hSupply : host.procs[supplyProc]? = some (writeSplitSupply fieldProc))
    (hHeadBlock : host.procs[headerBlock]? = some (writeRequestBlock fieldProc 2))
    (hArcBlock : host.procs[arcBlock]? = some (writeRequestBlock fieldProc 5))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hCap : 16 ≤ 2^w) (hRadix : radix^2 ≤ 2^w)
    (hRange : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix)
    (hSpace : space.Fits records.length w) (hSource : src+2*records.length ≤ space.keysSource)
    (hHeader : ellAt < space.keysSource) (hEll : mem ellAt = ell)
    (hRoom : space.labelsScratch+308*records.length+36 < 2^w)
    (hInput : ListAt mem src (endpointWords records)) :
    let args := [src,records.length,space.keysSource,space.labelsSource,radix,0,0,
      space.keysDest,space.labelsDest,space.keysScratch,space.labelsScratch]
    let limit := space.labelsScratch+308*records.length+36
    ∃ (after : State) (work : ℕ) (p : Prepared),
      Runs w host bits (materializeFirstRequest translateBase rowProc zeroBase builderProc ellAt)
        (startState args mem pos) .normal after work ∧ p.Matches records ∧
      (∀ j : Fin p.labels.size, p.label j = after.mem (space.labelsDest+after.mem (after.regs 14+j.val)) ∧
        after.regs 14+j.val < limit ∧ space.labelsDest+after.mem (after.regs 14+j.val) < limit) ∧
      let I := (preparedSplitRequest p ell).externalInstance
      ListAt after.mem (after.regs 20) (inputMagnitudes I) ∧
      ListAt after.mem (after.regs 22) (fieldsInput (requestFields I)) ∧
      after.regs 15 = p.labels.size ∧ after.regs 19 = p.edges.length ∧
      after.regs 21 = (requestFields I).length ∧ after.regs 24 = min ell p.labels.size ∧
      after.regs 20+(requestFields I).length = after.regs 22 ∧
      after.regs 22+3*(requestFields I).length = after.regs 23 ∧ after.regs 23 ≤ limit ∧
      (∀ i, i < space.keysSource ∨ limit ≤ i → after.mem i = mem i) ∧
      work ≤ 3383*records.length+840*records.length*(Nat.log 2 (2*records.length+1)+1)+930 := by
  let R := records.length
  let labels := sortedLabels records
  let rows := compactBoundedRows radix records hRange
  let kept := (keepStrict records).length
  let cursor := space.labelsScratch+2*kept
  let n := labels.length
  let m := rows.length
  let layout := topologicalLayoutFor cursor n m
  let table := layout.output+n
  let mags := table+n
  let F := firstRequestFieldCount n m
  let tape := mags+F
  let dest := tape+3*F
  let input := [src,R,space.keysSource,space.labelsSource,radix,0,0,
    space.keysDest,space.labelsDest,space.keysScratch,space.labelsScratch]
  have hValues : topologicalPairs rows = indexPairs labels (decodedKeys radix records) := compactBoundedRows_values hRange
  have hRowsLen : (indexPairs labels (decodedKeys radix records)).length = m := by
    rw [← hValues]
    exact List.length_map _
  have hk : kept ≤ R := keepStrict_length_le records
  have hm : m ≤ R := (compactBoundedRows_count hRange).trans_le (strictRecords_length_le records)
  have hn : n ≤ 2*R := (compactLabelCount_le records).trans (Nat.mul_le_mul_left 2 (strictRecords_length_le records))
  have hTopLimit : layout.output+n = cursor+4*n+4*m := topologicalLayoutFor_limit cursor n m
  have hHeadBase : layout.arrays.heads = cursor+2*m := rfl
  have hOrderBefore : cursor+2*m ≤ layout.output := by dsimp [layout,topologicalLayoutFor]; omega
  have hMagsBound : mags ≤ space.labelsScratch+16*R := by
    change layout.output+n+n ≤ space.labelsScratch+16*R
    rw [hTopLimit]
    dsimp only [cursor]
    omega
  have hEnd : dest ≤ space.labelsScratch+308*R+36 := by
    dsimp [dest,tape,F,firstRequestFieldCount]
    omega
  have hCompEnd : space.labelsScratch+14*R ≤ space.labelsScratch+308*R+36 := by omega
  change space.labelsScratch+308*R+36 < 2^w at hRoom
  have hDest : dest < 2^w := hEnd.trans_lt hRoom
  have hRankRoom : layout.output+2*n < 2^w := by dsimp [dest,tape,mags,table] at hDest; omega
  obtain ⟨sorted,sortWork,order,hSorted,hLabels,hSortedRows,hTapeOrder,hNodup,hFull,hForward,
    h14,h15,h16,h3,hSortFrame,hSortWork⟩ :=
    materializeAndSortDag_runs (w := w) (radix := radix) (bits := bits) (pos := pos)
      space records rank hRank hSort hTranslate hRow hZero hCap hRadix hRange hSpace hSource (by omega) hInput
  rw [hRowsLen] at hTapeOrder h14 h3
  have hOrderLen : order.length = n := order_length hNodup hFull
  let inverse := topologicalRankEquiv order hNodup hOrderLen hFull
  let p := preparedFromCompact labels inverse rows
  have hSize : p.labels.size = n := preparedFromCompact_size labels inverse rows
  have hPCount : p.edges.length = m := List.length_map _
  have hNoBack : order.Pairwise (fun u v => (v,u) ∉ rows) := by
    apply hForward.imp
    intro u v hun h
    apply hun
    rw [← hValues]
    exact List.mem_map.mpr ⟨(v,u),h,rfl⟩
  have hPre : p.Matches records :=
    preparedFromCompact_matches hRange inverse (fun _ _ h =>
      topologicalRankEquiv_lt order hNodup hOrderLen hFull rows hNoBack (compactBoundedRows_loopless hRange) h)
  have hFields : requestFields (preparedSplitRequest p ell).externalInstance =
      firstSplitTapeFields rows inverse (min ell n) :=
    requestFields_of_reindexing p ell n hSize rows inverse (preparedFromCompact_edges labels inverse rows)
  have hCount : (firstSplitTapeFields rows inverse (min ell n)).length = F :=
    firstSplitTapeFields_length rows inverse (min ell n)
  have hFieldCount : (requestFields (preparedSplitRequest p ell).externalInstance).length = F :=
    (congrArg List.length hFields).trans hCount
  have hSortedPairs : ListAt sorted.mem cursor (endpointWords (topologicalPairs rows)) := by
    rw [hValues]
    exact hSortedRows
  obtain ⟨indexed,hIndex,hRanks,hTable,hIndexOldFrame,hIndexKeep⟩ :=
    indexTopologicalOrder_runs (host := host) (bits := bits) order hNodup hOrderLen hFull hCap hRankRoom h14 h15 hTapeOrder
  change Runs w host bits indexTopologicalOrder sorted .normal indexed (26*n+16) at hIndex
  change indexed.regs 18 = table at hTable
  have hIndexFrame (i : ℕ) (hi : i < table ∨ mags ≤ i) : indexed.mem i = sorted.mem i := by
    apply hIndexOldFrame i
    change i < layout.output+n ∨ layout.output+2*n ≤ i
    dsimp only [mags,table] at hi
    omega
  have hIndex3 : indexed.regs 3 = cursor+2*m := by
    rw [hIndexKeep 3 (by decide) (by decide) (by decide) (by decide) (by decide),h3]
    exact hHeadBase
  have hIndex15 : indexed.regs 15 = n :=
    (hIndexKeep 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15
  have hIndex16 : indexed.regs 16 = cursor :=
    (hIndexKeep 16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h16
  have hBelowKeys : space.keysSource ≤ table := by
    obtain ⟨ha,hb,hc,hd,he,_⟩ := hSpace
    dsimp only [table,cursor] at *
    omega
  have hSavedEll : indexed.mem ellAt = ell := by
    rw [hIndexFrame ellAt (Or.inl (by omega)),hSortFrame ellAt (Or.inl hHeader),hEll]
  have hEarlier : cursor+2*m ≤ table := by dsimp only [table]; omega
  have hTableFit : table+n+4*F < 2^w := by dsimp only [dest,tape,mags] at hDest; omega
  obtain ⟨placed,placeWork,hAllocate,hPlaceMem,_,h19,h20,h21,h22,h23,h24,hPlaceKeep,hPlaceWork⟩ :=
    allocateFirstRequest_runs (w := w) (host := host) (bits := bits) (st := indexed) (table := table)
      hIndex3 hIndex15 hIndex16 hTable hSavedEll (by omega) hEarlier hTableFit
  change placed.regs 20 = mags at h20
  change placed.regs 21 = F at h21
  change placed.regs 22 = tape at h22
  change placed.regs 23 = dest at h23
  have hPlacedRows : ListAt placed.mem cursor (endpointWords (topologicalPairs rows)) := by
    intro i hi
    have hi' : i < 2*m := by simpa [topologicalPairs,m] using hi
    rw [hPlaceMem,hIndexFrame (cursor+i) (Or.inl (by omega))]
    exact hSortedPairs i hi
  have hPlacedRanks (v : Fin n) : placed.mem (table+v.val) = (inverse v).val := by
    rw [hPlaceMem]
    exact hRanks v
  have hBuilderEval : evalArgs w placed firstRequestArgs = some [tape,mags,cursor,n,m,table,min ell n] := by
    simp only [firstRequestArgs,evalArgs,Expr.eval,h22,h20,h19,h24,hPlaceKeep 16 (by decide),
      hPlaceKeep 15 (by decide),hPlaceKeep 18 (by decide),hIndex16,hIndex15,hTable]
  obtain ⟨packed,writeWork,hWrite,hPacked,hWritePos,hWriteWork⟩ :=
    buildFirstSplitTapes_runs (w := w) (bits := bits) (pos := placed.pos) (k := min ell n) (tape := tape) (mags := mags)
      rows inverse hHead hArc hLocal hRanked hSupply hHeadBlock hArcBlock hField hCap hPlacedRows hPlacedRanks
      hEarlier (by change table+n ≤ mags; exact le_rfl) (by change mags+F ≤ tape; exact le_rfl) hDest
  let after := {packed with regs := Function.update placed.regs 25 0}
  have hPack : Runs w host bits (.call 25 builderProc firstRequestArgs) placed .normal after (writeWork+8) :=
    runs_call_iff.mpr ⟨_,_,.normal,packed,writeWork,hBuilderEval,hBuilder,hWrite,rfl,rfl,by
      simp [firstRequestArgs,argsSize,Expr.size]
      omega⟩
  have hBuild : Runs w host bits (allocateFirstRequest ellAt ;; .call 25 builderProc firstRequestArgs)
      indexed .normal after (placeWork+writeWork+9) :=
    runs_seq_iff.mpr (Or.inr ⟨placed,placeWork,writeWork+8,hAllocate,hPack,by omega⟩)
  have hTail : Runs w host bits (indexTopologicalOrder ;; allocateFirstRequest ellAt ;; .call 25 builderProc firstRequestArgs)
      sorted .normal after (26*n+placeWork+writeWork+26) :=
    runs_seq_iff.mpr (Or.inr ⟨indexed,26*n+16,placeWork+writeWork+9,hIndex,hBuild,by omega⟩)
  have hAfter14 : after.regs 14 = layout.output := by
    simp only [after,Function.update_of_ne (show 14 ≠ 25 by decide),hPlaceKeep 14 (by decide),
      hIndexKeep 14 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h14
  have hAfterBelow (i : ℕ) (hi : i < mags) : after.mem i = placed.mem i := by
    apply hPacked.frame i
    · left; dsimp only [tape]; omega
    · exact Or.inl hi
  have hLabelsEnd : space.labelsDest+n ≤ cursor := by
    obtain ⟨_,_,_,a,b,_⟩ := hSpace
    dsimp only [cursor]
    omega
  have hTableLeMags : table ≤ mags := Nat.le_add_right _ _
  have hOriginal j (hj : j < n) : after.mem (space.labelsDest+j) = labels[j] := by
    have hLt : space.labelsDest+j < table := by omega
    rw [hAfterBelow (space.labelsDest+j) (hLt.trans_le hTableLeMags),hPlaceMem,
      hIndexFrame (space.labelsDest+j) (Or.inl hLt)]
    exact hLabels j hj
  have hOrder j (hj : j < order.length) : after.mem (layout.output+j) = order[j].val := by
    have hLt : layout.output+j < table := by dsimp only [table]; omega
    rw [hAfterBelow (layout.output+j) (hLt.trans_le hTableLeMags),hPlaceMem,
      hIndexFrame (layout.output+j) (Or.inl hLt)]
    exact (hTapeOrder j (by simpa only [List.length_map] using hj)).trans (List.getElem_map _)
  have hTableBound : table ≤ space.labelsScratch+308*R+36 := by omega
  have hLabelMap (j : Fin p.labels.size) : p.label j = after.mem (space.labelsDest+after.mem (after.regs 14+j.val)) ∧
      after.regs 14+j.val < space.labelsScratch+308*R+36 ∧
      space.labelsDest+after.mem (after.regs 14+j.val) < space.labelsScratch+308*R+36 := by
    let f := inverse.trans (finCongr hSize.symm)
    obtain ⟨u,rfl⟩ := f.surjective j
    have hIdx : (f u).val = order.idxOf u := rfl
    have hPos := List.idxOf_lt_length_of_mem (hFull u)
    rw [hAfter14,hIdx,hOrder (order.idxOf u) hPos,List.getElem_idxOf hPos]
    refine ⟨?_,?_,?_⟩
    · rw [hOriginal u.val u.isLt]
      exact (preparedFromCompact_label labels inverse rows u).trans
        (by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem u.isLt,Option.getD_some])
    · have hLt : layout.output+order.idxOf u < table := by dsimp only [table]; omega
      exact hLt.trans_le hTableBound
    · exact (show space.labelsDest+u.val < table by have := u.isLt; change u.val < n at this; omega).trans_le hTableBound
  have hFrame (i : ℕ) (hi : i < space.keysSource ∨ space.labelsScratch+308*R+36 ≤ i) :
      after.mem i = mem i := by
    have hWritten := hPacked.frame i
    rw [hCount] at hWritten
    have hMagsLeTape : mags ≤ tape := Nat.le_add_right _ _
    have hTapeLeDest : tape ≤ dest := Nat.le_add_right _ _
    rcases hi with hEarly | hLate
    · have hTableBefore := hEarly.trans_le hBelowKeys
      have hMagsBefore := hTableBefore.trans_le hTableLeMags
      exact (hWritten (Or.inl (hMagsBefore.trans_le hMagsLeTape)) (Or.inl hMagsBefore)).trans
        ((congrFun hPlaceMem i).trans ((hIndexFrame i (Or.inl hTableBefore)).trans (hSortFrame i (Or.inl hEarly))))
    · have hAfterOutput := hEnd.trans hLate
      have hAfterTape := hTapeLeDest.trans hAfterOutput
      have hAfterMags := hMagsLeTape.trans hAfterTape
      exact (hWritten (Or.inr hAfterOutput) (Or.inr hAfterTape)).trans
        ((congrFun hPlaceMem i).trans ((hIndexFrame i (Or.inr hAfterMags)).trans
          (hSortFrame i (Or.inr (hCompEnd.trans hLate)))))
  let I := (preparedSplitRequest p ell).externalInstance
  have hFinalTapes : RequestTapeWrites placed.mem packed.mem tape mags (requestFields I) :=
    Eq.mpr (congrArg (RequestTapeWrites placed.mem packed.mem tape mags) hFields) hPacked
  have hMagnitudes : ListAt packed.mem mags (inputMagnitudes I) :=
    Eq.mp (congrArg (ListAt packed.mem mags) (requestFields_magnitudes I)) hFinalTapes.magnitudes
  have hTape := hFinalTapes.words
  refine ⟨after,sortWork+(26*n+placeWork+writeWork+26)+1,p,?_,hPre,hLabelMap,?_,?_,?_,?_,?_,?_,?_,?_,?_,hFrame,?_⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨sorted,_,_,hSorted,hTail,rfl⟩)
  · simpa only [after,Function.update_of_ne (show 20 ≠ 25 by decide),h20] using hMagnitudes
  · simpa only [after,Function.update_of_ne (show 22 ≠ 25 by decide),h22] using hTape
  · simpa only [after,Function.update_of_ne (show 15 ≠ 25 by decide),hPlaceKeep 15 (by decide),hSize] using hIndex15
  · simpa only [after,Function.update_of_ne (show 19 ≠ 25 by decide),hPCount] using h19
  · simpa only [after,Function.update_of_ne (show 21 ≠ 25 by decide),hFieldCount] using h21
  · simpa only [after,Function.update_of_ne (show 24 ≠ 25 by decide),hSize] using h24
  · simp only [after,Function.update_of_ne (show 20 ≠ 25 by decide),Function.update_of_ne (show 22 ≠ 25 by decide),
      h20,h22,hFieldCount]
    rfl
  · simp only [after,Function.update_of_ne (show 22 ≠ 25 by decide),Function.update_of_ne (show 23 ≠ 25 by decide),
      h22,h23,hFieldCount]
    rfl
  · simpa only [after,Function.update_of_ne (show 23 ≠ 25 by decide),h23] using hEnd
  · change sortWork ≤ 429*R+840*R*(Nat.log 2 (2*R+1)+1)+411 at hSortWork
    change writeWork ≤ 1339*n+224*m+440 at hWriteWork
    change sortWork+(26*n+placeWork+writeWork+26)+1 ≤ 3383*R+840*R*(Nat.log 2 (2*R+1)+1)+930
    omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
