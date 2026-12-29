import WriteAllSplitVertexArcs
import WriteRankedSplitArcs
import WriteSplitSupply

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput MinCostFlow.Spanner

private def addOffset (r j : ℕ) : Expr := .bin .add (.reg r) (.const j)

private def scaleNodes (a b : ℕ) : Expr :=
  .bin .add (.bin .mul (.const a) (.reg 3)) (.const b)

private def splitRowsCount : Expr := .bin .add (scaleNodes 6 1) (.reg 4)

private def rowOffset (r base stride : ℕ) (count : Expr) : Expr :=
  .bin .add (addOffset r base) (.bin .mul (.const stride) count)

private def headerArgs : List Expr := [.reg 0,.reg 1,scaleNodes 4 2,splitRowsCount]
private def directArgs : List Expr := [addOffset 0 6,addOffset 1 2,.const 0,scaleNodes 4 1,.reg 6,.const 0,.const 0]
private def localArgs : List Expr := [addOffset 0 21,addOffset 1 7,.const 1,.reg 6,scaleNodes 4 1,.const 0,.reg 3]
private def rankedArgs : List Expr :=
  [rowOffset 0 6 15 (scaleNodes 6 1),rowOffset 1 2 5 (scaleNodes 6 1),.reg 2,.reg 4,.reg 5,.reg 6]
private def supplyArgs : List Expr :=
  [rowOffset 0 6 15 splitRowsCount,rowOffset 1 2 5 splitRowsCount,scaleNodes 4 0,.reg 6]

/-- Inputs are the field and magnitude pointers, compact edge tape,
vertex count, edge count, rank table, and clipped path count. -/
def buildFirstSplitTapes (headerProc arcProc localProc rankedProc supplyProc : ℕ) : Stmt :=
  .call 7 headerProc headerArgs ;;
  .call 7 arcProc directArgs ;;
  .call 7 localProc localArgs ;;
  .call 7 rankedProc rankedArgs ;;
  .call 7 supplyProc supplyArgs

private def splitLocalFields (n k : ℕ) : List PackedField :=
  (List.finRange n).flatMap (fun v => (splitLocalRows k v).flatMap splitRowFields)

private theorem splitLocalFields_length (n k : ℕ) : (splitLocalFields n k).length = 30*n := by
  have h (vertices : List (Fin n)) :
      (vertices.flatMap (fun v => (splitLocalRows k v).flatMap splitRowFields)).length = 30*vertices.length := by
    induction vertices with
    | nil => rfl
    | cons v vs ih =>
      have hLen : ((splitLocalRows k v).flatMap splitRowFields).length = 30 := rfl
      simp only [List.flatMap_cons,List.length_append,List.length_cons,hLen,ih]
      omega
  simpa only [splitLocalFields,List.length_finRange] using h (List.finRange n)

private theorem rankedSplitArcFields_length {n : ℕ} (k : ℕ) (rank : Fin n → Fin n)
    (rows : List (Fin n × Fin n)) : (rankedSplitArcFields k rank rows).length = 5*rows.length := by
  have h := rowFields_length (rows.map fun e => splitBetweenRow k (rank e.1,rank e.2))
  simpa only [rankedSplitArcFields,List.flatMap_map,List.length_map] using h

private theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range' 0 n := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map,List.getElem_finRange,List.getElem_range',Nat.zero_add,Fin.val_cast,Nat.one_mul]

private def splitHeaderFields (n m : ℕ) : List PackedField :=
  [.unsigned (4*n+2),.unsigned (6*n+1+m)]

/-- Literal fields in the request assembled from the checked rank table. -/
def firstSplitTapeFields {n : ℕ} (rows : List (Fin n × Fin n)) (rank : Fin n → Fin n) (k : ℕ) :
    List PackedField :=
  (((splitHeaderFields n rows.length ++ splitRowFields (splitDirectRow n k)) ++ splitLocalFields n k) ++
    rankedSplitArcFields k rank rows) ++ splitSupplyFields n k

theorem firstSplitTapeFields_length {n : ℕ} (rows : List (Fin n × Fin n)) (rank : Fin n → Fin n) (k : ℕ) :
    (firstSplitTapeFields rows rank k).length = 34*n+5*rows.length+9 := by
  have hHead : (splitHeaderFields n rows.length).length = 2 := rfl
  have hDirect : (splitRowFields (splitDirectRow n k)).length = 5 := rfl
  have hSupply : (splitSupplyFields n k).length = 4*n+2 := by simp [splitSupplyFields]
  simp only [firstSplitTapeFields,List.length_append,splitLocalFields_length,rankedSplitArcFields_length,
    hHead,hDirect,hSupply]
  omega

/-- The serialized field order is exactly the order of the solver instance
used by the cover proof. Compact original edge records retain their order. -/
theorem firstSplitTapeFields_request (p : Prepared) (ell : ℕ)
    (rows : List (Fin p.labels.size × Fin p.labels.size)) (rank : Fin p.labels.size → Fin p.labels.size)
    (hRows : p.edges = rows.map fun e => (rank e.1,rank e.2)) :
    requestFields (preparedSplitRequest p ell).externalInstance =
      firstSplitTapeFields rows rank (min ell p.labels.size) := by
  have hLen := preparedSplitRequest_length p ell
  have hCount : (preparedSplitRequest p ell).externalInstance.m = 6*p.labels.size+1+rows.length := by
    rw [Request.externalInstance_rows,hLen,hRows,List.length_map]
    omega
  have hFields : requestFields (preparedSplitRequest p ell).externalInstance =
      .unsigned (4*p.labels.size+2) :: .unsigned (6*p.labels.size+1+rows.length) ::
        ((preparedSplitRequest p ell).arcs.flatMap splitRowFields ++ splitSupplyFields p.labels.size (min ell p.labels.size)) := by
    rw [requestFields,splitSupplyFields_eq,hCount]
    rw [show (preparedSplitRequest p ell).externalInstance.edges =
        (preparedSplitRequest p ell).arcs.map Request.instanceEdge from rfl,List.flatMap_map]
    rfl
  rw [hFields,preparedSplitRequest_rows,hRows]
  simp only [List.flatMap_cons,List.flatMap_append,List.flatMap_map,List.map_map,List.flatMap_assoc,
    firstSplitTapeFields,splitHeaderFields,splitLocalFields,rankedSplitArcFields,
    List.cons_append,List.nil_append,List.append_assoc]
  rfl

private theorem addOffset_eval {w r j out : ℕ} {st : State}
    (hRead : st.regs r = out) (hFit : out+j < 2^w) :
    (addOffset r j).eval w st = some (out+j) := by
  have hOffset : j < 2^w := by omega
  simp [addOffset,Expr.eval,BinOp.eval,hRead,hOffset,hFit]

private theorem scaleNodes_eval {w a b n : ℕ} {st : State}
    (hRead : st.regs 3 = n) (hScale : a < 2^w) (hFit : a*n+b < 2^w) :
    (scaleNodes a b).eval w st = some (a*n+b) := by
  have hOff : b < 2^w := by omega
  have hMul : a*n < 2^w := by omega
  simp [scaleNodes,Expr.eval,BinOp.eval,hRead,hScale,hOff,hMul,hFit]

private theorem splitRowsCount_eval {w n m : ℕ} {st : State}
    (hN : st.regs 3 = n) (hM : st.regs 4 = m) (hSix : 6 < 2^w) (hFit : 6*n+1+m < 2^w) :
    splitRowsCount.eval w st = some (6*n+1+m) := by
  have hLocal := scaleNodes_eval (w := w) (a := 6) (b := 1) hN hSix (by omega)
  simp [splitRowsCount,Expr.eval,BinOp.eval,hLocal,hM,hFit]

private theorem rowOffset_eval {w r base stride count out : ℕ} {e : Expr} {st : State}
    (hReg : st.regs r = out) (hCount : e.eval w st = some count) (hStride : stride < 2^w)
    (hFit : out+base+stride*count < 2^w) :
    (rowOffset r base stride e).eval w st = some (out+base+stride*count) := by
  have hMul : stride*count < 2^w := by omega
  have hBase := addOffset_eval (w := w) (j := base) hReg (by omega)
  simp [rowOffset,Expr.eval,BinOp.eval,hBase,hCount,hStride,hMul,hFit]

private def afterCall (caller callee : State) : State :=
  {callee with regs := Function.update caller.regs 7 0}

private theorem firstCall_runs {w idx cost : ℕ} {host : Program} {bits : ℕ → Bool}
    {caller callee : State} {args : List Expr} {input : List ℕ} {body : Stmt}
    (hArgs : evalArgs w caller args = some input) (hProc : host.procs[idx]? = some body)
    (hRun : Runs w host bits body (startState input caller.mem caller.pos) .normal callee cost) :
    Runs w host bits (.call 7 idx args) caller .normal (afterCall caller callee) (cost+argsSize args+1) := by
  exact runs_call_iff.mpr ⟨input,body,.normal,callee,cost,hArgs,hProc,hRun,rfl,rfl,by omega⟩

private theorem afterCall_regs {i : ℕ} (h : i ≠ 7) (caller callee : State) :
    (afterCall caller callee).regs i = caller.regs i := Function.update_of_ne h _ _

/-- Write all first-request words and magnitudes in linear work. The rank
table and compact tape are live input buffers below both new tapes. -/
theorem buildFirstSplitTapes_runs {w n headerProc arcProc localProc rankedProc supplyProc
    headerBlock arcBlock fieldProc tape mags cursor table k pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ}
    (rows : List (Fin n × Fin n)) (rank : Fin n → Fin n)
    (hHeader : host.procs[headerProc]? = some (writeRequestHeader headerBlock))
    (hArc : host.procs[arcProc]? = some (writeRequestArc arcBlock))
    (hLocal : host.procs[localProc]? = some (writeAllSplitVertexArcs arcProc))
    (hRanked : host.procs[rankedProc]? = some (writeRankedSplitArcs arcProc))
    (hSupply : host.procs[supplyProc]? = some (writeSplitSupply fieldProc))
    (hHeaderBlock : host.procs[headerBlock]? = some (writeRequestBlock fieldProc 2))
    (hArcBlock : host.procs[arcBlock]? = some (writeRequestBlock fieldProc 5))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hCap : 16 ≤ 2^w) (hRead : ListAt mem cursor (endpointWords (topologicalPairs rows)))
    (hRanks : ∀ v : Fin n, mem (table+v.val) = (rank v).val)
    (hOrder : cursor+2*rows.length ≤ table) (hTable : table+n ≤ mags)
    (hBelow : mags+(34*n+5*rows.length+9) ≤ tape) (hFit : tape+3*(34*n+5*rows.length+9) < 2^w) :
    ∃ after work, Runs w host bits (buildFirstSplitTapes headerProc arcProc localProc rankedProc supplyProc)
        (startState [tape,mags,cursor,n,rows.length,table,k] mem pos) .normal after work ∧
      RequestTapeWrites mem after.mem tape mags (firstSplitTapeFields rows rank k) ∧
      after.pos = pos ∧ work ≤ 1339*n+224*rows.length+440 := by
  let m := rows.length
  let t₁ := tape+6
  let m₁ := mags+2
  let t₂ := tape+21
  let m₂ := mags+7
  let t₃ := tape+6+15*(6*n+1)
  let m₃ := mags+2+5*(6*n+1)
  let t₄ := tape+6+15*(6*n+1+m)
  let m₄ := mags+2+5*(6*n+1+m)
  let initial := startState [tape,mags,cursor,n,m,table,k] mem pos
  have hNodes : 4*n+2 < 2^w := by omega
  have hRows : 6*n+1+m < 2^w := by dsimp [m]; omega
  have hSix : 6 < 2^w := by omega
  have hFour : 4 < 2^w := by omega
  have hFifteen : 15 < 2^w := by omega
  have hFive : 5 < 2^w := by omega
  have hOne : 1 < 2^w := by omega
  have hZero : 0 < 2^w := by omega
  obtain ⟨header,hHeaderRun,hHeaderTape,hHeaderMags,hHeaderFrame,hHeaderPos⟩ :=
    writeRequestHeader_runs (w := w) (bits := bits) (mem := mem) (pos := pos)
      (tape := tape) (mags := mags) (n := 4*n+2) (m := 6*n+1+m) hHeaderBlock hField (by omega) (by omega)
  have hHeaderEval : evalArgs w initial headerArgs = some [tape,mags,4*n+2,6*n+1+m] := by
    have hN : initial.regs 3 = n := by simp [initial,startState]
    have hM : initial.regs 4 = m := by simp [initial,startState]
    have hn := scaleNodes_eval (w := w) (a := 4) (b := 2) hN hFour hNodes
    have hm := splitRowsCount_eval hN hM hSix hRows
    simp only [headerArgs,evalArgs,hn,hm]
    simp [Expr.eval,initial,startState]
  let headed := afterCall initial header
  have hHead := firstCall_runs hHeaderEval hHeader hHeaderRun
  obtain ⟨direct,hDirectRun,hDirectTape,hDirectMags,hDirectFrame,hDirectPos⟩ :=
    writeRequestArc_runs (w := w) (bits := bits) (mem := header.mem) (pos := header.pos)
      (tape := t₁) (mags := m₁) (splitDirectRow n k) hArcBlock hField
      (by dsimp [t₁]; omega) (by dsimp [t₁,m₁]; omega)
  have hDirectEval : evalArgs w headed directArgs = some [t₁,m₁,0,4*n+1,k,0,0] := by
    have hN : headed.regs 3 = n := by simp [headed,afterCall_regs,initial,startState]
    have ht := addOffset_eval (w := w) (r := 0) (j := 6) (st := headed)
      (out := tape) (by simp [headed,afterCall_regs,initial,startState]) (by omega)
    have hm := addOffset_eval (w := w) (r := 1) (j := 2) (st := headed)
      (out := mags) (by simp [headed,afterCall_regs,initial,startState]) (by omega)
    have hn := scaleNodes_eval (w := w) (a := 4) (b := 1) hN hFour (by omega)
    simp only [directArgs,evalArgs,ht,hm,hn]
    simp [Expr.eval,hZero,headed,afterCall_regs,initial,startState,t₁,m₁]
  let directed := afterCall headed direct
  have hDir := firstCall_runs hDirectEval hArc hDirectRun
  let startLocal := startState [t₂,m₂,1,k,4*n+1,0,n] direct.mem direct.pos
  obtain ⟨localState,localWork,hLocalRun,hLocalTape,hLocalMags,_,_,_,_,hLocalFrame,hLocalPos,hLocalWork⟩ :=
    writeAllSplitVertexArcs_runs (w := w) (bits := bits) (st := startLocal)
      (tape := t₂) (mags := m₂) (k := k) (start := 0)
      (List.finRange n) (by simp only [List.length_finRange,finRange_values]) (by simp)
      hArc hArcBlock hField hCap hNodes (by simp only [List.length_finRange]; dsimp [t₂]; omega)
      (by simp only [List.length_finRange]; dsimp [t₂,m₂]; omega)
      (by simp [startLocal,startState]) (by simp [startLocal,startState]) (by simp [startLocal,startState])
      (by simp [startLocal,startState]) (by simp [startLocal,startState]) (by simp [startLocal,startState])
  have hLocalEval : evalArgs w directed localArgs = some [t₂,m₂,1,k,4*n+1,0,n] := by
    have hN : directed.regs 3 = n := by simp [directed,headed,afterCall_regs,initial,startState]
    have ht := addOffset_eval (w := w) (r := 0) (j := 21) (st := directed) (out := tape)
      (by simp [directed,headed,afterCall_regs,initial,startState]) (by omega)
    have hm := addOffset_eval (w := w) (r := 1) (j := 7) (st := directed) (out := mags)
      (by simp [directed,headed,afterCall_regs,initial,startState]) (by omega)
    have hn := scaleNodes_eval (w := w) (a := 4) (b := 1) hN hFour (by omega)
    simp only [localArgs,evalArgs,ht,hm,hn]
    simp [Expr.eval,hZero,hOne,directed,headed,afterCall_regs,initial,startState,t₂,m₂]
  let localized := afterCall directed localState
  have hLoc := firstCall_runs hLocalEval hLocal hLocalRun
  have hPrefixFrame (i : ℕ) (hi : i < mags) : localState.mem i = mem i := by
    exact (hLocalFrame i (Or.inl (by dsimp [t₂]; omega)) (Or.inl (by dsimp [m₂]; omega))).trans
      ((hDirectFrame i (Or.inl (by dsimp [t₁]; omega)) (Or.inl (by dsimp [m₁]; omega))).trans
        (hHeaderFrame i (Or.inl (by omega)) (Or.inl hi)))
  have hLocalRead : ListAt localState.mem cursor (endpointWords (topologicalPairs rows)) := by
    intro i hi
    have hIdx : i < 2*rows.length := by simpa [topologicalPairs] using hi
    exact (hPrefixFrame (cursor+i) (by omega)).trans (hRead i hi)
  have hLocalRanks (v : Fin n) : localState.mem (table+v.val) = (rank v).val :=
    (hPrefixFrame _ (by have := v.isLt; omega)).trans (hRanks v)
  let startRanked := startState [t₃,m₃,cursor,m,table,k] localState.mem localState.pos
  obtain ⟨ranked,hRankedRun,hRankedTape,hRankedMags,_,_,_,_,hRankedFrame,_,hRankedPos⟩ :=
    writeRankedSplitArcs_runs (w := w) (bits := bits) (st := startRanked) (cursor := cursor)
      (table := table) (mags := m₃) (tape := t₃) (k := k) rows rank hArc hArcBlock hField hCap hNodes
      hOrder (by dsimp [m₃]; omega) (by dsimp [m₃,t₃]; omega) (by dsimp [t₃]; omega)
      (by simp [startRanked,startState]) (by simp [startRanked,startState]) (by simp [startRanked,startState])
      (by simp [startRanked,startState,m]) (by simp [startRanked,startState]) (by simp [startRanked,startState])
      hLocalRead hLocalRanks
  have hRankedEval : evalArgs w localized rankedArgs = some [t₃,m₃,cursor,m,table,k] := by
    have hN : localized.regs 3 = n := by simp [localized,directed,headed,afterCall_regs,initial,startState]
    have hn := scaleNodes_eval (w := w) (a := 6) (b := 1) hN hSix (by omega)
    have ht := rowOffset_eval (r := 0) (base := 6) (out := tape)
      (by simp [localized,directed,headed,afterCall_regs,initial,startState]) hn hFifteen (by omega)
    have hm := rowOffset_eval (r := 1) (base := 2) (out := mags)
      (by simp [localized,directed,headed,afterCall_regs,initial,startState]) hn hFive (by omega)
    simp only [rankedArgs,evalArgs,ht,hm]
    simp [Expr.eval,localized,directed,headed,afterCall_regs,initial,startState,t₃,m₃]
  let rankedState := afterCall localized ranked
  have hRank := firstCall_runs hRankedEval hRanked hRankedRun
  let startSupply := startState [t₄,m₄,4*n,k] ranked.mem ranked.pos
  obtain ⟨supply,hSupplyRun,hSupplyTape,hSupplyMags,_,_,hSupplyFrame,hSupplyPos⟩ :=
    writeSplitSupply_runs (w := w) (bits := bits) (st := startSupply) (n := n) (k := k)
      (tape := t₄) (mags := m₄) hField
      (by dsimp [t₄,m]; omega) (by dsimp [t₄,m₄,m]; omega)
      (by simp [startSupply,startState]) (by simp [startSupply,startState])
      (by simp [startSupply,startState]) (by simp [startSupply,startState])
  have hSupplyEval : evalArgs w rankedState supplyArgs = some [t₄,m₄,4*n,k] := by
    have hN : rankedState.regs 3 = n := by simp [rankedState,localized,directed,headed,afterCall_regs,initial,startState]
    have hM : rankedState.regs 4 = m := by simp [rankedState,localized,directed,headed,afterCall_regs,initial,startState]
    have hn := splitRowsCount_eval hN hM hSix hRows
    have ht := rowOffset_eval (r := 0) (base := 6) (out := tape)
      (by simp [rankedState,localized,directed,headed,afterCall_regs,initial,startState]) hn hFifteen (by omega)
    have hm := rowOffset_eval (r := 1) (base := 2) (out := mags)
      (by simp [rankedState,localized,directed,headed,afterCall_regs,initial,startState]) hn hFive (by omega)
    have hInternal := scaleNodes_eval (w := w) (a := 4) (b := 0) hN hFour (by omega)
    simp only [supplyArgs,evalArgs,ht,hm,hInternal,Nat.add_zero]
    simp [Expr.eval,rankedState,localized,directed,headed,afterCall_regs,initial,startState,t₄,m₄]
  let after := afterCall rankedState supply
  have hSup := firstCall_runs hSupplyEval hSupply hSupplyRun
  let a := splitHeaderFields n m
  let b := splitRowFields (splitDirectRow n k)
  let c := splitLocalFields n k
  let d := rankedSplitArcFields k rank rows
  let e := splitSupplyFields n k
  have ha : a.length = 2 := rfl
  have hb : b.length = 5 := rfl
  have hc : c.length = 30*n := splitLocalFields_length n k
  have hd : d.length = 5*m := rankedSplitArcFields_length k rank rows
  have he : e.length = 4*n+2 := by simp [e,splitSupplyFields]
  have pa : RequestTapeWrites mem header.mem tape mags a := ⟨hHeaderTape,hHeaderMags,hHeaderFrame⟩
  have pb : RequestTapeWrites header.mem direct.mem t₁ m₁ b := ⟨hDirectTape,hDirectMags,hDirectFrame⟩
  have pc : RequestTapeWrites direct.mem localState.mem t₂ m₂ c := by
    refine ⟨hLocalTape,hLocalMags,?_⟩
    rw [hc]
    simp only [List.length_finRange] at hLocalFrame
    intro i ht hm
    exact hLocalFrame i (by omega) hm
  have pd : RequestTapeWrites localState.mem ranked.mem t₃ m₃ d := by
    refine ⟨hRankedTape,hRankedMags,?_⟩
    rw [hd]
    intro i ht hm
    exact hRankedFrame i (by dsimp [m] at ht; omega) hm
  have pe : RequestTapeWrites ranked.mem supply.mem t₄ m₄ e := by
    refine ⟨hSupplyTape,hSupplyMags,?_⟩
    rw [he]
    intro i ht hm
    exact hSupplyFrame i ht (by omega)
  have pab := pa.append (by rw [ha]; exact pb) (by rw [ha,hb]; omega)
  have pabc := pab.append (by rw [List.length_append,ha,hb]; exact pc)
    (by rw [List.length_append,ha,hb,hc]; omega)
  have pabcd := pabc.append (rest := d) (by
      rw [List.length_append,List.length_append,ha,hb,hc]
      have ht : tape+3*(2+5+30*n) = t₃ := by dsimp [t₃]; omega
      have hm : mags+(2+5+30*n) = m₃ := by dsimp [m₃]; omega
      rw [ht,hm]
      exact pd)
    (by rw [List.length_append,List.length_append,ha,hb,hc,hd]; dsimp [m]; omega)
  have pall := pabcd.append (rest := e) (by
      rw [List.length_append,List.length_append,List.length_append,ha,hb,hc,hd]
      have ht : tape+3*(2+5+30*n+5*m) = t₄ := by dsimp [t₄]; omega
      have hm : mags+(2+5+30*n+5*m) = m₄ := by dsimp [m₄]; omega
      rw [ht,hm]
      exact pe)
    (by rw [List.length_append,List.length_append,List.length_append,ha,hb,hc,hd,he]; dsimp [m]; omega)
  change Runs w host bits (.call 7 headerProc headerArgs) initial .normal headed 86 at hHead
  change Runs w host bits (.call 7 arcProc directArgs) headed .normal directed 186 at hDir
  change Runs w host bits (.call 7 localProc localArgs) directed .normal localized (localWork+16) at hLoc
  change Runs w host bits (.call 7 rankedProc rankedArgs) localized .normal rankedState (224*m+29) at hRank
  change Runs w host bits (.call 7 supplyProc supplyArgs) rankedState .normal after (168*n+111) at hSup
  have hRest : Runs w host bits (.call 7 rankedProc rankedArgs ;; .call 7 supplyProc supplyArgs)
      localized .normal after (224*m+168*n+141) :=
    runs_seq_iff.mpr (Or.inr ⟨rankedState,_,_,hRank,hSup,by omega⟩)
  have hMiddle : Runs w host bits (.call 7 localProc localArgs ;; .call 7 rankedProc rankedArgs ;;
      .call 7 supplyProc supplyArgs) directed .normal after (localWork+224*m+168*n+158) :=
    runs_seq_iff.mpr (Or.inr ⟨localized,_,_,hLoc,hRest,by omega⟩)
  have hFront : Runs w host bits (.call 7 arcProc directArgs ;; .call 7 localProc localArgs ;;
      .call 7 rankedProc rankedArgs ;; .call 7 supplyProc supplyArgs) headed .normal after
      (localWork+224*m+168*n+345) :=
    runs_seq_iff.mpr (Or.inr ⟨directed,_,_,hDir,hMiddle,by omega⟩)
  refine ⟨after,localWork+224*m+168*n+432,?_,pall,?_,?_⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨headed,_,_,hHead,hFront,by omega⟩)
  · exact hSupplyPos.trans (hRankedPos.trans (hLocalPos.trans (hDirectPos.trans hHeaderPos)))
  · simp only [List.length_finRange] at hLocalWork
    dsimp [m]
    omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
