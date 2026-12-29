import FlowBucketsAt
import ReadPositiveSplitRow

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput Transport

structure CoverFlowTapes where
  fields : ℕ
  amounts : ℕ
  table : SplitRowTable

structure CoverFlowTapes.Fits (tapes : CoverFlowTapes) (n m limit : ℕ) : Prop where
  fields : tapes.fields+15*m ≤ limit
  amounts : tapes.amounts+m ≤ limit
  heads : tapes.table.heads+n ≤ limit
  links : tapes.table.links+m ≤ limit

structure CoverFlowTapes.Holds {n : ℕ} (tapes : CoverFlowTapes) (mem : ℕ → ℕ)
    (rows : List (SplitAmountRow n)) : Prop where
  fields : ListAt mem tapes.fields (splitRowTape (rows.map Prod.fst))
  amounts : ListAt mem tapes.amounts (rows.map Prod.snd)
  table : tapes.table.Holds mem 0 rows

theorem CoverFlowTapes.Holds.frame {n limit : ℕ} {tapes : CoverFlowTapes}
    {rows : List (SplitAmountRow n)} {mem mem' : ℕ → ℕ}
    (h : tapes.Holds mem rows) (hFit : tapes.Fits n rows.length limit)
    (hMem : ∀ a, a < limit → mem' a = mem a) : tapes.Holds mem' rows := by
  constructor
  · intro a ha
    have ha' : a < 15*rows.length := by simpa only [splitRowTape_length,List.length_map] using ha
    rw [hMem _ (by have := hFit.fields; omega)]
    exact h.fields a ha
  · intro a ha
    have ha' : a < rows.length := by simpa only [List.length_map] using ha
    rw [hMem _ (by have := hFit.amounts; omega)]
    exact h.amounts a ha
  · constructor
    · intro u
      rw [hMem _ (by have := hFit.heads; have := u.isLt; omega)]
      exact h.table.head u
    · intro before row after he hp
      have hLen : before.length < rows.length := by simp [he]
      rw [hMem _ (by have := hFit.links; omega)]
      exact h.table.link before row after he hp

def positiveSplitOutgoing {n : ℕ} (u : Fin n) (rows : List (SplitAmountRow n)) :
    List (Fin n × ℕ) :=
  rows.filterMap (fun row =>
    if row.2 ≠ 0 ∧ row.1.arc.tail = u then some (row.1.arc.head,row.2) else none)

private theorem positiveSplitOutgoing_skip {n : ℕ} (u : Fin n)
    (before rest : List (SplitAmountRow n))
    (hSkip : ∀ row ∈ before, row.2 = 0 ∨ row.1.arc.tail ≠ u) :
    positiveSplitOutgoing u (before++rest) = positiveSplitOutgoing u rest := by
  induction before with
  | nil => rfl
  | cons row before ih =>
    have hOff : ¬ (row.2 ≠ 0 ∧ row.1.arc.tail = u) := by
      rintro ⟨hpos,htail⟩
      exact (hSkip row List.mem_cons_self).elim hpos (fun h => h htail)
    simpa only [List.cons_append,positiveSplitOutgoing,List.filterMap_cons,ite_eq_right hOff]
      using ih (fun e he => hSkip e (List.mem_cons_of_mem _ he))

structure TokenTransferProcedures where
  transfer : ℕ
  slice : ℕ
  split : ℕ
  merge : ℕ
  move : ℕ
  insert : ℕ
  join : ℕ

structure TokenTransferProcedures.Provided (p : TokenTransferProcedures) (host : Program) : Prop where
  transfer : host.procs[p.transfer]? = some (transferTokenQuota p.slice p.merge)
  slice : host.procs[p.slice]? = some (sliceTokenDirectory p.split)
  split : host.procs[p.split]? = some splitTokenBlockProcedure
  merge : host.procs[p.merge]? = some (mergeTokenDirectories p.move)
  move : host.procs[p.move]? = some (moveTokenBlock p.insert)
  insert : host.procs[p.insert]? = some (insertTokenBlock p.insert p.join)
  join : host.procs[p.join]? = some joinTokenRoots

/-- The caller and the row loop use the same register positions. Three
temporary slots are reserved for the row decoder. -/
def scatterSplitArgs (tapes : CoverFlowTapes) (layout : CoverTransportLayout)
    (levels u pointer heap : ℕ) : List ℕ :=
  [pointer,tapes.fields,tapes.amounts,tapes.table.links,0,0,0,layout.buckets,levels,
    layout.bucket levels u,layout.taken,layout.residue,heap]

private def scatterTransferArgs : List Expr :=
  [.reg 9,.bin .add (.reg 7) (.bin .mul (.reg 8) (.reg 4)),.reg 10,.reg 11,.reg 8,.reg 12,.reg 5]

private def scatterPositiveRow (transferProc : ℕ) : Stmt :=
  readPositiveSplitRow ;; .call 12 transferProc scatterTransferArgs

private def scatterPositiveRows (transferProc : ℕ) : Stmt :=
  .loop (.reg 0) (scatterPositiveRow transferProc)

def scatterPositiveSplitProcedure (transferProc : ℕ) : Stmt :=
  scatterPositiveRows transferProc ;; .ret (.reg 12)

private structure ScatterSplitRegisters (tapes : CoverFlowTapes) (layout : CoverTransportLayout)
    (levels u pointer heap : ℕ) (st : State) : Prop where
  cursor : st.regs 0 = pointer
  fields : st.regs 1 = tapes.fields
  amounts : st.regs 2 = tapes.amounts
  links : st.regs 3 = tapes.table.links
  buckets : st.regs 7 = layout.buckets
  levels_eq : st.regs 8 = levels
  source : st.regs 9 = layout.bucket levels u
  taken : st.regs 10 = layout.taken
  residue : st.regs 11 = layout.residue
  heap_eq : st.regs 12 = heap

def scatterSplitRowWork (levels : ℕ) : ℕ := 72*levels^2+154*levels+90

set_option maxHeartbeats 1400000 in
private theorem scatterPositiveRows_runs {n k h w : ℕ} {R : Fin n → Fin n → Prop}
    {host : Program} {bits : ℕ → Bool} {layout : CoverTransportLayout} {tapes : CoverFlowTapes}
    {procs : TokenTransferProcedures} {u : Fin n} {rows : List (SplitAmountRow n)}
    (hProcs : procs.Provided host) (hTapes : tapes.Fits n rows.length layout.buckets)
    (hLayout : layout.Fits n (h+1)) (hCap : k < 2^(h+1)) (hWord : 2^(h+1) < 2^w)
    (hSixteen : 16 ≤ 2^w) (before todo : List (SplitAmountRow n)) {heap : ℕ}
    {st : State} {s : Transport.State n k h}
    (hRows : rows = before++todo)
    (hRegs : ScatterSplitRegisters tapes layout (h+1) u.val
      (positiveSplitHead u before.length todo) heap st)
    (hRead : tapes.Holds st.mem rows) (hSlots : FlowBucketsAt layout st.mem heap s)
    (hCorrect : s.Correct R)
    (hEdges : ∀ q ∈ positiveSplitOutgoing u todo, u≠q.1 ∧ R u q.1)
    (hQuota : weight (positiveSplitOutgoing u todo) ≤ (s.atVertex u).contents.card)
    (hBase : layout.trees ≤ heap) (hHeap : 0 < heap)
    (hReserve : heap+4*(h+1)^2*(positiveSplitOutgoing u todo).length < 2^w) :
    ∃ (after : State) (next work : ℕ) (t : Transport.State n k h),
      Runs w host bits (scatterPositiveRows procs.transfer) st .normal after work ∧
      FlowBucketsAt layout after.mem next t ∧ ScatterResult R u s t (positiveSplitOutgoing u todo) ∧
      after.regs 12 = next ∧ heap ≤ next ∧ next ≤ heap+4*(h+1)^2*(positiveSplitOutgoing u todo).length ∧
      (∀ a, a < layout.buckets → after.mem a = st.mem a) ∧
      (∀ a, layout.owners ≤ a → a < layout.taken → after.mem a = st.mem a) ∧
      (∀ a, next ≤ a → after.mem a = st.mem a) ∧
      after.pos = st.pos ∧ work ≤ scatterSplitRowWork (h+1)*(positiveSplitOutgoing u todo).length+2 := by
  generalize hLen : todo.length = len
  induction len using Nat.strong_induction_on generalizing before todo heap st s with
  | h len ih =>
    rcases positiveSplitHead_cases u before.length todo with
      ⟨hZero,hSkip⟩ | ⟨skipped,row,rest,hSplit,hPositive,hTail,hPtr,hSkip⟩
    · have hNil : positiveSplitOutgoing u todo = [] := by
        simpa only [List.append_nil,positiveSplitOutgoing,List.filterMap_nil]
          using positiveSplitOutgoing_skip u todo [] hSkip
      refine ⟨st,heap,2,s,?_,hSlots,?_,hRegs.heap_eq,le_rfl,by simp [hNil],
        fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,rfl,by simp [hNil]⟩
      · exact runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,hRegs.cursor,hZero],rfl,rfl,rfl⟩)
      · rw [hNil]
        exact ScatterResult.empty hCorrect
    · let scanned := before++skipped
      let q := (row.1.arc.head,row.2)
      let levels := h+1
      let charge := 4*levels^2
      have hAll : rows = scanned++row::rest := by simp [scanned,hRows,hSplit,List.append_assoc]
      have hScanLen : scanned.length = before.length+skipped.length := by simp [scanned]
      have hRemainLen : rest.length < len := by simp [hSplit] at hLen; omega
      have hTapeRows : scanned.length+1 ≤ rows.length := by simp [hAll]
      have hBucketBound : layout.buckets ≤ heap := by
        have hf := hLayout.1
        have ho := hLayout.2.1
        have ht := hLayout.2.2.1
        have hr := hLayout.2.2.2
        omega
      have hFirst : positiveSplitOutgoing u todo = q::positiveSplitOutgoing u rest := by
        rw [hSplit,positiveSplitOutgoing_skip u skipped (row::rest) hSkip]
        simp [positiveSplitOutgoing,q,hPositive,hTail]
      have hFirstEdge := hEdges q (hFirst ▸ List.mem_cons_self)
      have hQuotaAdd : q.2+weight (positiveSplitOutgoing u rest) ≤ (s.atVertex u).contents.card := by
        simpa only [hFirst,weight,List.map_cons,List.sum_cons] using hQuota
      have hReserve' : heap+charge*(positiveSplitOutgoing u rest).length+charge < 2^w := by
        rw [hFirst,List.length_cons,Nat.mul_succ] at hReserve
        rw [Nat.add_assoc]
        exact hReserve
      have hRoom : heap+4*(h+1)^2 < 2^w := by change heap+charge < 2^w; omega
      have hTape : ListAt st.mem tapes.fields (splitRowTape ((scanned++row::rest).map Prod.fst)) :=
        hAll ▸ hRead.fields
      have hAmount : ListAt st.mem tapes.amounts ((scanned++row::rest).map Prod.snd) :=
        hAll ▸ hRead.amounts
      obtain ⟨read,hReadRun,hCursor,hFields,hAmounts,hLinks,hHead,hValue,hReadMem,hReadPos,hKeep⟩ :=
        readLinkedPositiveSplitRow_runs (host := host) (bits := bits) (st := st) scanned row rest hPositive
          (hAll ▸ hRead.table) (by rw [hRegs.cursor,hPtr,hScanLen]) hRegs.fields hRegs.amounts hRegs.links
          hSixteen (by have := hTapes.fields; omega) (by have := hTapes.amounts; omega)
          (by have := hTapes.links; omega) hTape hAmount
      obtain ⟨callee,next,stepWork,mid,moved,hTransfer,hMid,hExact,hMoved,hMidCorrect,hGrow,hGrowth,
          hLow,hOwners,hHigh,hTransferPos,hTransferWork⟩ :=
        hSlots.transfer (q := q.2) (pos := st.pos) (bits := bits) (u := u) (v := q.1)
          hLayout hProcs.slice hProcs.split hProcs.merge hProcs.move hProcs.insert
          hProcs.join hCorrect hFirstEdge.1 hFirstEdge.2 hCap hWord (by omega) hBase hHeap hRoom
      let cont := {callee with regs := Function.update read.regs 12 next}
      have hBucketEnd := layout.bucket_end hLayout q.1
      change layout.bucket levels q.1.val+levels ≤ layout.owners at hBucketEnd
      have hDst : layout.bucket levels q.1.val < 2^w := by
        have := hLayout.2.1
        have := hLayout.2.2.1
        have := hLayout.2.2.2
        have : 0<levels := by omega
        omega
      have hProduct : levels*q.1.val < 2^w := by
        change layout.buckets+levels*q.1.val < 2^w at hDst
        omega
      have hActualArgs : evalArgs w read scatterTransferArgs =
          some [layout.bucket levels u.val,layout.bucket levels q.1.val,layout.taken,layout.residue,
            levels,heap,q.2] := by
        have he : read.regs 4 = q.1.val := hHead
        have hv : read.regs 5 = q.2 := hValue
        have hd : layout.buckets+levels*q.1.val < 2^w := hDst
        simp [scatterTransferArgs,evalArgs,Expr.eval,BinOp.eval,he,hv,
          hKeep 7 (by decide),hKeep 8 (by decide),hKeep 9 (by decide),hKeep 10 (by decide),
          hKeep 11 (by decide),hKeep 12 (by decide),hRegs.buckets,hRegs.levels_eq,hRegs.source,
          hRegs.taken,hRegs.residue,hRegs.heap_eq,CoverTransportLayout.bucket,levels,hProduct,hd]
      have hCall : Runs w host bits (.call 12 procs.transfer scatterTransferArgs) read .normal cont
          (stepWork+12) := by
        refine runs_call_iff.mpr ⟨_,_,.returned next,callee,stepWork,hActualArgs,hProcs.transfer,
          ?_,rfl,rfl,by simp [scatterTransferArgs,argsSize,Expr.size]; omega⟩
        simpa only [hReadMem,hReadPos] using hTransfer
      have hDoRow : Runs w host bits (scatterPositiveRow procs.transfer) st .normal cont (stepWork+39) :=
        runs_seq_iff.mpr (Or.inr ⟨read,26,stepWork+12,hReadRun,hCall,by omega⟩)
      let moreBefore := scanned++[row]
      have hNewRows : rows = moreBefore++rest := by simp [moreBefore,hAll,List.append_assoc]
      have hNewCursor : read.regs 0 = positiveSplitHead u moreBefore.length rest := by
        simpa only [hTail,moreBefore,List.length_append,List.length_singleton] using hCursor
      have hNewRegs : ScatterSplitRegisters tapes layout levels u.val
          (positiveSplitHead u moreBefore.length rest) next cont := by
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · simpa [cont] using hNewCursor
        · simpa [cont] using hFields
        · simpa [cont] using hAmounts
        · simpa [cont] using hLinks
        · simp [cont,hKeep 7 (by decide),hRegs.buckets]
        · simp [cont,hKeep 8 (by decide),hRegs.levels_eq,levels]
        · simp [cont,hKeep 9 (by decide),hRegs.source,levels]
        · simp [cont,hKeep 10 (by decide),hRegs.taken]
        · simp [cont,hKeep 11 (by decide),hRegs.residue]
        · simp [cont]
      have hNextQuota : weight (positiveSplitOutgoing u rest) ≤ (mid.atVertex u).contents.card := by
        have hm := congrArg Multiset.card hExact.source
        simp only [Multiset.card_add,hMoved] at hm
        omega
      have hNextReserve : next+4*(h+1)^2*(positiveSplitOutgoing u rest).length < 2^w := by
        change next+charge*(positiveSplitOutgoing u rest).length < 2^w
        change next ≤ heap+charge at hGrowth
        omega
      obtain ⟨after,finish,work,t,hRun,hAfter,hScatter,hAfterReg,hFinish,hBound,hBelow,hMarks,hUnused,hPos,hWork⟩ :=
        ih rest.length hRemainLen moreBefore rest (heap := next) (st := cont) (s := mid)
          hNewRows hNewRegs (hRead.frame hTapes hLow) hMid hMidCorrect
          (fun a ha => hEdges a (hFirst ▸ List.mem_cons_of_mem _ ha)) hNextQuota
          (hBase.trans hGrow) (hHeap.trans_le hGrow) hNextReserve rfl
      refine ⟨after,finish,stepWork+work+41,t,?_,hAfter,?_,hAfterReg,hGrow.trans hFinish,?_,
        fun a ha => (hBelow a ha).trans (hLow a ha),fun a ha hb => (hMarks a ha hb).trans (hOwners a ha hb),
        fun a ha => (hUnused a ha).trans (hHigh a (hFinish.trans ha)),hPos.trans hTransferPos,?_⟩
      · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨before.length+skipped.length+1,cont,stepWork+39,work,
          by simp [Expr.eval,hRegs.cursor,hPtr],by omega,hDoRow,hRun,by simp [Expr.size]; omega⟩))
      · rw [hFirst]
        exact ScatterResult.prepend hExact hMoved hScatter
      · rw [hFirst,List.length_cons,Nat.mul_succ]
        omega
      · rw [hFirst,List.length_cons,Nat.mul_succ]
        unfold scatterSplitRowWork at hWork ⊢
        omega

theorem scatterPositiveSplitProcedure_runs {n k h w heap pos : ℕ} {R : Fin n → Fin n → Prop}
    {host : Program} {bits : ℕ → Bool} {layout : CoverTransportLayout} {tapes : CoverFlowTapes}
    {procs : TokenTransferProcedures} {u : Fin n} {rows : List (SplitAmountRow n)}
    {mem : ℕ → ℕ} {s : Transport.State n k h}
    (hProcs : procs.Provided host) (hTapes : tapes.Fits n rows.length layout.buckets)
    (hLayout : layout.Fits n (h+1)) (hCap : k < 2^(h+1)) (hWord : 2^(h+1) < 2^w)
    (hSixteen : 16 ≤ 2^w) (hRead : tapes.Holds mem rows) (hSlots : FlowBucketsAt layout mem heap s)
    (hCorrect : s.Correct R) (hEdges : ∀ q ∈ positiveSplitOutgoing u rows, u≠q.1 ∧ R u q.1)
    (hQuota : weight (positiveSplitOutgoing u rows) ≤ (s.atVertex u).contents.card)
    (hBase : layout.trees ≤ heap) (hHeap : 0 < heap)
    (hReserve : heap+4*(h+1)^2*(positiveSplitOutgoing u rows).length < 2^w) :
    ∃ (after : State) (next work : ℕ) (t : Transport.State n k h),
      Runs w host bits (scatterPositiveSplitProcedure procs.transfer)
        (startState (scatterSplitArgs tapes layout (h+1) u.val (positiveSplitHead u 0 rows) heap) mem pos)
        (.returned next) after work ∧
      FlowBucketsAt layout after.mem next t ∧ ScatterResult R u s t (positiveSplitOutgoing u rows) ∧
      heap ≤ next ∧ next ≤ heap+4*(h+1)^2*(positiveSplitOutgoing u rows).length ∧
      (∀ a, a < layout.buckets → after.mem a = mem a) ∧
      (∀ a, layout.owners ≤ a → a < layout.taken → after.mem a = mem a) ∧
      (∀ a, next ≤ a → after.mem a = mem a) ∧ after.pos = pos ∧
      work ≤ scatterSplitRowWork (h+1)*(positiveSplitOutgoing u rows).length+5 := by
  obtain ⟨after,next,work,t,hRun,hAfter,hScatter,hReg,hGrow,hBound,hBelow,hMarks,hUnused,hPos,hWork⟩ :=
    scatterPositiveRows_runs (bits := bits) (u := u) (heap := heap) hProcs hTapes hLayout hCap hWord hSixteen
      [] rows (st := startState (scatterSplitArgs tapes layout (h+1) u.val (positiveSplitHead u 0 rows) heap) mem pos)
      rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ hRead hSlots hCorrect hEdges hQuota hBase hHeap hReserve
  have hRet : Runs w host bits (.ret (.reg 12)) after (.returned next) after 2 :=
    runs_ret_iff.mpr ⟨next,by simp [Expr.eval,hReg],rfl,rfl,rfl⟩
  exact ⟨after,next,work+3,t,runs_seq_iff.mpr (Or.inr ⟨after,work,2,hRun,hRet,by omega⟩),
    hAfter,hScatter,hGrow,hBound,hBelow,hMarks,hUnused,hPos,by omega⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
