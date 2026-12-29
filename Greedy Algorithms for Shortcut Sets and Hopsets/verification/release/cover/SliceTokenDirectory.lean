import SplitTokenBlock

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

theorem TokenSlotsAt.split_append {k addr h base past : ℕ} {mem : ℕ → ℕ}
    (before after : List (Option (TokenBlockRef k)))
    (hSlots : TokenSlotsAt mem base past addr h (before++after)) :
    TokenSlotsAt mem base past addr h before ∧
      TokenSlotsAt mem base past (addr+before.length) (h+before.length) after := by
  induction before generalizing addr h with
  | nil => exact ⟨trivial,hSlots⟩
  | cons head rest ih =>
    have hAddr : addr+(head::rest).length = addr+1+rest.length := by simp; omega
    have hHeight : h+(head::rest).length = h+1+rest.length := by simp; omega
    rw [hAddr,hHeight]
    cases head with
    | none =>
      obtain ⟨hRead,hTail⟩ := hSlots
      obtain ⟨hPrefix,hEnd⟩ := ih hTail
      exact ⟨⟨hRead,hPrefix⟩,hEnd⟩
    | some block =>
      obtain ⟨hRead,hTree,hTail⟩ := hSlots
      obtain ⟨hPrefix,hEnd⟩ := ih hTail
      exact ⟨⟨hRead,hTree,hPrefix⟩,hEnd⟩

/-- A called form of the proper split, with its normal memory result
and no scalar output. -/
def splitTokenBlockProcedure : Stmt := splitTokenBlock ;; .ret (.const 0)

private def sliceSlot (register : ℕ) : Expr := .bin .add (.reg register) (.reg 3)

private def inspectSliceSlot : Stmt :=
  .assign 3 (.bin .sub (.reg 3) (.const 1)) ;;
  .assign 5 (.load (sliceSlot 0))

private def wholeSliceSlot : Stmt :=
  .store (sliceSlot 1) (.reg 5) ;;
  .store (sliceSlot 0) (.const 0) ;;
  .assign 4 (.bin .sub (.reg 4) (.reg 6))

private def partialSliceSlot (splitProc : ℕ) : Stmt :=
  .call 7 splitProc [.reg 1,.reg 2,.reg 5,.reg 3,.reg 4] ;;
  .store (sliceSlot 0) (.const 0) ;;
  .assign 4 (.const 0)

private def sliceBranch (splitProc : ℕ) : Stmt :=
  .cond (.bin .lt (.reg 4) (.reg 6)) (partialSliceSlot splitProc) wholeSliceSlot

private def sliceBlockCase (splitProc : ℕ) : Stmt :=
  .cond (.reg 5) (.assign 6 (.bin .shiftLeft (.const 1) (.reg 3)) ;; sliceBranch splitProc) .nop

private def sliceDirectoryLoop (splitProc : ℕ) : Stmt :=
  .loop (.reg 4) (inspectSliceSlot ;; sliceBlockCase splitProc)

/-- Visit the source slots from high to low. Whole blocks move directly
to the take directory. At most one block needs a proper split. -/
def sliceTokenDirectory (splitProc : ℕ) : Stmt :=
  sliceDirectoryLoop splitProc ;; .ret (.const 0)

private structure SliceRegisters (st : State) (src taken residue d q : ℕ) : Prop where
  source : st.regs 0 = src
  take : st.regs 1 = taken
  remain : st.regs 2 = residue
  height : st.regs 3 = d
  quota : st.regs 4 = q

private theorem inspectSliceSlot_runs {w src taken residue d q : ℕ} {host : Program}
    {bits : ℕ → Bool} {st : State} (hRegs : SliceRegisters st src taken residue (d+1) q)
    (hFit : src+d < 2^w) (hWord : 1 < 2^w) :
    ∃ after, Runs w host bits inspectSliceSlot st .normal after 10 ∧
      SliceRegisters after src taken residue d q ∧ after.regs 5 = st.mem (src+d) ∧
      after.mem = st.mem ∧ after.pos = st.pos := by
  let lowered := Function.update st.regs 3 d
  let after := {st with regs := Function.update lowered 5 (st.mem (src+d))}
  have hd : d < 2^w := by omega
  refine ⟨after,⟨3,?_⟩,?_,by simp [after],rfl,rfl⟩
  · simp [inspectSliceSlot,sliceSlot,exec,Expr.eval,BinOp.eval,Expr.size,after,lowered,hRegs.source,
      hRegs.height,hFit,hWord,hd]
  · exact ⟨by simp [after,lowered,hRegs.source],by simp [after,lowered,hRegs.take],
      by simp [after,lowered,hRegs.remain],by simp [after,lowered],by simp [after,lowered,hRegs.quota]⟩

private def withSliceSize (st : State) (d : ℕ) : State :=
  {st with regs := Function.update st.regs 6 (2^d)}

private theorem withSliceSize_registers {st : State} {src taken residue d q : ℕ}
    (hRegs : SliceRegisters st src taken residue d q) :
    SliceRegisters (withSliceSize st d) src taken residue d q := by
  exact ⟨by simp [withSliceSize,hRegs.source],by simp [withSliceSize,hRegs.take],
    by simp [withSliceSize,hRegs.remain],by simp [withSliceSize,hRegs.height],by simp [withSliceSize,hRegs.quota]⟩

private theorem sliceNonemptySlot_runs {w src taken residue d q root c : ℕ}
    {host : Program} {bits : ℕ → Bool} {st after : State} (splitProc : ℕ)
    (hRegs : SliceRegisters st src taken residue d q) (hRead : st.regs 5 = root) (hRoot : root ≠ 0)
    (hWord : 1 < 2^w) (hSize : 2^d < 2^w)
    (hStep : Runs w host bits (if q < 2^d then partialSliceSlot splitProc else wholeSliceSlot)
      (withSliceSize st d) .normal after c) :
    Runs w host bits (sliceBlockCase splitProc) st .normal after (c+11) := by
  let mid := withSliceSize st d
  have hLoad : Runs w host bits (.assign 6 (.bin .shiftLeft (.const 1) (.reg 3))) st .normal mid 4 :=
    runs_assign_iff.mpr ⟨2^d,by simp [Expr.eval,BinOp.eval,Nat.shiftLeft_eq,hRegs.height,hWord,hSize],rfl,rfl,rfl⟩
  have hZero : 0 < 2^w := by omega
  have hChoice : Runs w host bits (sliceBranch splitProc) mid .normal after (c+4) := by
    by_cases h : q < 2^d
    · refine runs_cond_iff.mpr ⟨1,c,?_,?_,by simp [Expr.size]; omega⟩
      · simp [Expr.eval,BinOp.eval,mid,withSliceSize,hRegs.quota,hWord,h]
      · simpa [h] using hStep
    · refine runs_cond_iff.mpr ⟨0,c,?_,?_,by simp [Expr.size]; omega⟩
      · simp [Expr.eval,BinOp.eval,mid,withSliceSize,hRegs.quota,hZero,h]
      · simpa [h] using hStep
  have hAfterSize : Runs w host bits (.assign 6 (.bin .shiftLeft (.const 1) (.reg 3)) ;; sliceBranch splitProc)
      st .normal after (c+9) := runs_seq_iff.mpr (Or.inr ⟨mid,4,c+4,hLoad,hChoice,by omega⟩)
  refine runs_cond_iff.mpr ⟨root,c+9,by simp [Expr.eval,hRead],?_,by simp [Expr.size]; omega⟩
  simpa only [ite_eq_right hRoot] using hAfterSize

private theorem wholeSliceSlot_runs {w src taken residue d q root : ℕ} {host : Program} {bits : ℕ → Bool}
    {st : State} (hRegs : SliceRegisters st src taken residue d q)
    (hRoot : st.regs 5 = root) (hSize : st.regs 6 = 2^d)
    (hSource : src+d < 2^w) (hTake : taken+d < 2^w) (hQuota : q < 2^w) :
    ∃ after, Runs w host bits wholeSliceSlot st .normal after 16 ∧
      SliceRegisters after src taken residue d (q-2^d) ∧
      after.mem = Function.update (Function.update st.mem (taken+d) root) (src+d) 0 ∧ after.pos = st.pos := by
  let stored := Function.update (Function.update st.mem (taken+d) root) (src+d) 0
  let after := {st with mem := stored, regs := Function.update st.regs 4 (q-2^d)}
  have hFit : q-2^d < 2^w := by omega
  refine ⟨after,⟨4,?_⟩,?_,rfl,rfl⟩
  · simp [wholeSliceSlot,sliceSlot,exec,Expr.eval,BinOp.eval,Expr.size,after,stored,hRegs.source,
      hRegs.take,hRegs.height,hRegs.quota,hRoot,hSize,hSource,hTake,hFit]
  · exact ⟨by simp [after,hRegs.source],by simp [after,hRegs.take],by simp [after,hRegs.remain],
      by simp [after,hRegs.height],by simp [after]⟩

private theorem wholeDirectoryLevel_runs {w k src taken residue d q base past splitProc : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State} (head : Option (TokenBlockRef k))
    (hRegs : SliceRegisters st src taken residue (d+1) q)
    (hSrc : TokenSlotsAt st.mem base past (src+d) d [head]) (hZero : st.mem (taken+d) = 0)
    (hMass : (tokenSlotContents [head]).card ≤ q)
    (hS : src+d < taken+d) (hT : taken+d < base) (hB : base ≤ past) (hP : past ≤ 2^w)
    (hWord : 1 < 2^w) (hSize : 2^d < 2^w) (hQ : q < 2^w) :
    ∃ after work, Runs w host bits (inspectSliceSlot ;; sliceBlockCase splitProc) st .normal after work ∧
      SliceRegisters after src taken residue d (q-(tokenSlotContents [head]).card) ∧
      after.mem (src+d) = 0 ∧ TokenSlotsAt after.mem base past (taken+d) d [head] ∧
      (∀ a, a ≠ src+d → a ≠ taken+d → after.mem a = st.mem a) ∧
      after.pos = st.pos ∧ work ≤ 38 := by
  obtain ⟨mid,hInspect,hMid,hRead,hMem,hPos⟩ := inspectSliceSlot_runs (host := host) (bits := bits)
    hRegs (by omega) hWord
  cases head with
  | none =>
    have hRoot : mid.regs 5 = 0 := hRead.trans hSrc.1
    have hSkip : Runs w host bits (sliceBlockCase splitProc) mid .normal mid 3 :=
      runs_cond_iff.mpr ⟨0,1,by simp [Expr.eval,hRoot],⟨1,rfl⟩,rfl⟩
    refine ⟨mid,14,runs_seq_iff.mpr (Or.inr ⟨mid,10,3,hInspect,hSkip,rfl⟩),
      by simpa [tokenSlotContents] using hMid,?_,?_,fun a _ _ => congrFun hMem a,hPos,by decide⟩
    · rw [hMem]
      exact hSrc.1
    · rw [hMem]
      exact ⟨hZero,trivial⟩
  | some block =>
    obtain ⟨hOld,hTree,_⟩ := hSrc
    have hRoot := hRead.trans hOld
    have hEnough : 2^d ≤ q := by
      simpa only [tokenSlotContents,add_zero,Multiset.coe_card,hTree.length] using hMass
    have hFit : src+d < 2^w := by omega
    have hTake : taken+d < 2^w := by omega
    obtain ⟨after,hMove,hArgs,hAfterMem,hAfterPos⟩ := wholeSliceSlot_runs (root := block.root)
      (host := host) (bits := bits) (st := withSliceSize mid d) (withSliceSize_registers hMid)
      (by simp [withSliceSize,hRoot]) (by simp [withSliceSize]) hFit hTake hQ
    have hBranch := sliceNonemptySlot_runs splitProc hMid hRoot hTree.nonzero.ne' hWord hSize
      (by simpa only [ite_eq_right (Nat.not_lt_of_ge hEnough)] using hMove)
    have hStored : after.mem =
        Function.update (Function.update st.mem (taken+d) block.root) (src+d) 0 := by
      rw [hAfterMem,show (withSliceSize mid d).mem = st.mem from hMem]
    have hFrame (a : ℕ) (ha : a ≠ src+d) (hb : a ≠ taken+d) : after.mem a = st.mem a := by
      rw [hStored,Function.update_of_ne ha,Function.update_of_ne hb]
    refine ⟨after,38,runs_seq_iff.mpr (Or.inr ⟨mid,10,27,hInspect,hBranch,rfl⟩),
      by simpa only [tokenSlotContents,add_zero,Multiset.coe_card,hTree.length] using hArgs,
      by simp [hStored],?_,hFrame,hAfterPos.trans hPos,le_rfl⟩
    refine ⟨?_,hTree.frame le_rfl (fun a ha _ => hFrame a (by omega) (by omega)),trivial⟩
    rw [hStored,Function.update_of_ne (show taken+d ≠ src+d by omega),Function.update_self]

set_option maxHeartbeats 600000 in
private theorem partialDirectoryLevel_runs {w k src taken residue d q base past root splitProc : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State} {tokens : List (Fin k)}
    (hPlace : host.procs[splitProc]? = some splitTokenBlockProcedure)
    (hRegs : SliceRegisters st src taken residue (d+1) q)
    (hRead : st.mem (src+d) = root) (hBlock : TokenBlockAt k st.mem base past d root tokens)
    (hS : src+d < taken) (hT : taken+d ≤ residue) (hR : residue+d ≤ base)
    (hB : base ≤ past) (hP : past ≤ 2^w) (hWord : 1 < 2^w) (hSize : 2^d < 2^w)
    (hQ : 0 < q) (hProper : q < 2^d)
    (hZeroL : ∀ a, taken ≤ a → a < taken+d → st.mem a = 0)
    (hZeroR : ∀ a, residue ≤ a → a < residue+d → st.mem a = 0) :
    ∃ (after : State) (work : ℕ) (take left : List (Option (TokenBlockRef k))),
      Runs w host bits (inspectSliceSlot ;; sliceBlockCase splitProc) st .normal after work ∧
      SliceRegisters after src taken residue d 0 ∧ after.mem (src+d) = 0 ∧
      TokenSlotsAt after.mem base past taken 0 take ∧ take.length = d ∧
      TokenSlotsAt after.mem base past residue 0 left ∧ left.length = d ∧
      (tokenSlotContents take).card = q ∧
      tokenSlotContents take+tokenSlotContents left = (tokens : Multiset (Fin k)) ∧
      (∀ a, a ≠ src+d → (a < taken ∨ taken+d ≤ a) → (a < residue ∨ residue+d ≤ a) →
        after.mem a = st.mem a) ∧ after.pos = st.pos ∧ work ≤ 38*d+42 := by
  have hFit : src+d < 2^w := by omega
  obtain ⟨inspected,hInspect,hInspected,hPointer,hMemory,hInspectPos⟩ :=
    inspectSliceSlot_runs (host := host) (bits := bits) hRegs hFit hWord
  let mid := withSliceSize inspected d
  have hMid : SliceRegisters mid src taken residue d q := withSliceSize_registers hInspected
  have hOldMem : mid.mem = st.mem := hMemory
  have hRoot : mid.regs 5 = root := by simp [mid,withSliceSize,hPointer,hRead]
  obtain ⟨parts,c,take,left,hSplit,hTake,hTakeLen,hLeft,hLeftLen,hCount,hBag,hFrame,hPos,hCost⟩ :=
    splitTokenBlock_runs (host := host) (bits := bits) (pos := mid.pos) (q := q)
      (hOldMem.symm ▸ hBlock) hT hR hP hSize hQ hProper
      (fun a ha hb => (congrFun hOldMem a).trans (hZeroL a ha hb))
      (fun a ha hb => (congrFun hOldMem a).trans (hZeroR a ha hb))
  have hZero : 0 < 2^w := by omega
  have hRet : Runs w host bits (.ret (.const 0)) parts (.returned 0) parts 2 :=
    runs_ret_iff.mpr ⟨0,by simp [Expr.eval,hZero],rfl,rfl,rfl⟩
  have hCallBody : Runs w host bits splitTokenBlockProcedure
      (startState [taken,residue,root,d,q] mid.mem mid.pos) (.returned 0) parts (c+3) :=
    runs_seq_iff.mpr (Or.inr ⟨parts,c,2,hSplit,hRet,by omega⟩)
  let called := {parts with regs := Function.update mid.regs 7 0}
  have hInvoke : Runs w host bits (.call 7 splitProc [.reg 1,.reg 2,.reg 5,.reg 3,.reg 4])
      mid .normal called (c+9) := by
    refine runs_call_iff.mpr ⟨[taken,residue,root,d,q],_,.returned 0,parts,c+3,?_,hPlace,hCallBody,rfl,rfl,?_⟩
    · simp [evalArgs,Expr.eval,hMid.take,hMid.remain,hRoot,hMid.height,hMid.quota]
    · simp [argsSize,Expr.size]
      omega
  let cleared := {called with mem := Function.update called.mem (src+d) 0}
  have hClear : Runs w host bits (.store (sliceSlot 0) (.const 0)) called .normal cleared 5 :=
    runs_store_iff.mpr ⟨src+d,0,by simp [sliceSlot,Expr.eval,BinOp.eval,called,hMid.source,hMid.height,hFit],
      by simp [Expr.eval,hZero],rfl,rfl,rfl⟩
  let after := {cleared with regs := Function.update cleared.regs 4 0}
  have hStop : Runs w host bits (.assign 4 (.const 0)) cleared .normal after 2 :=
    runs_assign_iff.mpr ⟨0,by simp [Expr.eval,hZero],rfl,rfl,rfl⟩
  have hSuffix : Runs w host bits (.store (sliceSlot 0) (.const 0) ;; .assign 4 (.const 0))
      called .normal after 8 := runs_seq_iff.mpr (Or.inr ⟨cleared,5,2,hClear,hStop,rfl⟩)
  have hPartial : Runs w host bits (partialSliceSlot splitProc) mid .normal after (c+18) :=
    runs_seq_iff.mpr (Or.inr ⟨called,c+9,8,hInvoke,hSuffix,by omega⟩)
  have hBranch := sliceNonemptySlot_runs splitProc hInspected (hPointer.trans hRead) hBlock.nonzero.ne'
    hWord hSize (by simpa only [ite_eq_left hProper] using hPartial)
  have hKeep (a : ℕ) (ha : a ≠ src+d) : after.mem a = parts.mem a := Function.update_of_ne ha _ _
  have hTree (a : ℕ) (ha : base ≤ a) (_ : a < past) : after.mem a = parts.mem a := hKeep a (by omega)
  refine ⟨after,c+40,take,left,?_,?_,by simp [after,cleared],?_,hTakeLen,?_,hLeftLen,hCount,hBag,?_,?_,by omega⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨inspected,10,c+29,hInspect,hBranch,by omega⟩)
  · exact ⟨by simp [after,cleared,called,hMid.source],by simp [after,cleared,called,hMid.take],
      by simp [after,cleared,called,hMid.remain],by simp [after,cleared,called,hMid.height],by simp [after]⟩
  · exact hTake.frame le_rfl (fun a ha _ => hKeep a (by omega)) hTree
  · exact hLeft.frame le_rfl (fun a ha _ => hKeep a (by omega)) hTree
  · intro a ha hL hR'
    exact (hKeep a ha).trans ((hFrame a hL hR').trans (congrFun hOldMem a))
  · exact hPos.trans hInspectPos

private theorem extendSliceDirectory {k addr d base past : ℕ} {mem : ℕ → ℕ}
    {low : List (Option (TokenBlockRef k))} {high : Option (TokenBlockRef k)}
    (hLow : TokenSlotsAt mem base past addr 0 low) (hLength : low.length = d)
    (hHigh : TokenSlotsAt mem base past (addr+d) d [high]) :
    TokenSlotsAt mem base past addr 0 (low++[high]) := by
  apply hLow.append
  rw [hLength,Nat.zero_add]
  exact hHigh

private theorem sliceEmptyContents (k d : ℕ) :
    tokenSlotContents (k := k) (List.replicate d none) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simpa only [List.replicate_succ,tokenSlotContents] using ih

private def OutsideSlice (a src taken residue d : ℕ) : Prop :=
  (a < src ∨ src+d ≤ a) ∧ (a < taken ∨ taken+d ≤ a) ∧ (a < residue ∨ residue+d ≤ a)

private structure SliceResult (w : ℕ) (host : Program) (bits : ℕ → Bool)
    (splitProc k src taken residue base past q : ℕ) (st : State)
    (slots : List (Option (TokenBlockRef k))) where
  after : State
  work : ℕ
  rest : List (Option (TokenBlockRef k))
  take : List (Option (TokenBlockRef k))
  left : List (Option (TokenBlockRef k))
  run : Runs w host bits (sliceDirectoryLoop splitProc) st .normal after work
  restAt : TokenSlotsAt after.mem base past src 0 rest
  takeAt : TokenSlotsAt after.mem base past taken 0 take
  leftAt : TokenSlotsAt after.mem base past residue 0 left
  restLength : rest.length = slots.length
  takeLength : take.length = slots.length
  leftLength : left.length = slots.length
  amount : (tokenSlotContents take).card = q
  conserve : tokenSlotContents take+(tokenSlotContents rest+tokenSlotContents left) = tokenSlotContents slots
  frame : ∀ a, OutsideSlice a src taken residue slots.length → after.mem a = st.mem a
  pos : after.pos = st.pos
  cost : work ≤ 64*slots.length+8

private def sliceZeroResult {w k base past src taken residue splitProc : ℕ} {host : Program}
    {bits : ℕ → Bool} {st : State} (slots : List (Option (TokenBlockRef k)))
    (hRegs : SliceRegisters st src taken residue slots.length 0)
    (hSource : TokenSlotsAt st.mem base past src 0 slots)
    (hZeroL : ∀ a, taken ≤ a → a < taken+slots.length → st.mem a = 0)
    (hZeroR : ∀ a, residue ≤ a → a < residue+slots.length → st.mem a = 0) :
    SliceResult w host bits splitProc k src taken residue base past 0 st slots :=
  { after := st
    work := 2
    rest := slots
    take := List.replicate slots.length none
    left := List.replicate slots.length none
    run := runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,hRegs.quota],rfl,rfl,rfl⟩)
    restAt := hSource
    takeAt := TokenSlotsAt.zeros hZeroL
    leftAt := TokenSlotsAt.zeros hZeroR
    restLength := rfl
    takeLength := List.length_replicate
    leftLength := List.length_replicate
    amount := by simp [sliceEmptyContents]
    conserve := by simp [sliceEmptyContents]
    frame := fun _ _ => rfl
    pos := rfl
    cost := by omega }

set_option maxHeartbeats 1400000 in
private theorem sliceDirectoryLoop_runs {w k base past src taken residue splitProc q : ℕ} {host : Program}
    {bits : ℕ → Bool} {st : State} (slots : List (Option (TokenBlockRef k)))
    (hPlace : host.procs[splitProc]? = some splitTokenBlockProcedure)
    (hRegs : SliceRegisters st src taken residue slots.length q)
    (hSource : TokenSlotsAt st.mem base past src 0 slots)
    (hL : src+slots.length ≤ taken) (hR : taken+slots.length ≤ residue)
    (hTop : residue+slots.length ≤ base) (hBase : base ≤ past) (hPast : past ≤ 2^w)
    (hCap : 2^slots.length < 2^w) (hQuota : q ≤ (tokenSlotContents slots).card) (hQFit : q < 2^w)
    (hZeroL : ∀ a, taken ≤ a → a < taken+slots.length → st.mem a = 0)
    (hZeroR : ∀ a, residue ≤ a → a < residue+slots.length → st.mem a = 0) :
    Nonempty (SliceResult w host bits splitProc k src taken residue base past q st slots) := by
  induction slots using List.reverseRecOn generalizing st q with
  | nil =>
    have hq : q = 0 := by simpa [tokenSlotContents] using hQuota
    subst q
    exact ⟨sliceZeroResult [] hRegs hSource hZeroL hZeroR⟩
  | append_singleton low high ih =>
    by_cases hz : q = 0
    · subst q
      exact ⟨sliceZeroResult _ hRegs hSource hZeroL hZeroR⟩
    let d := low.length
    have hLen : (low++[high]).length = d+1 := by simp [d]
    rw [hLen] at hRegs hL hR hTop hCap hZeroL hZeroR
    obtain ⟨hLow,hHigh⟩ := hSource.split_append low [high]
    have hSize : 2^d < 2^w :=
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)).trans hCap
    have hWord : 1 < 2^w := (Nat.one_le_two_pow (n := d)).trans_lt hSize
    have hTopL : st.mem (taken+d) = 0 := hZeroL _ (by omega) (by omega)
    have hTopR : st.mem (residue+d) = 0 := hZeroR _ (by omega) (by omega)
    have hMass : (tokenSlotContents low).card+(tokenSlotContents [high]).card =
        (tokenSlotContents (low++[high])).card := by rw [tokenSlotContents_append,Multiset.card_add]
    have hJoin {mid after : State} {c work : ℕ}
        (hStep : Runs w host bits (inspectSliceSlot ;; sliceBlockCase splitProc) st .normal mid c)
        (hRun : Runs w host bits (sliceDirectoryLoop splitProc) mid .normal after work) :
        Runs w host bits (sliceDirectoryLoop splitProc) st .normal after (c+work+2) :=
      runs_loop_iff.mpr (Or.inr (Or.inr ⟨q,mid,c,work,by simp [Expr.eval,hRegs.quota],hz,hStep,hRun,
        by simp [Expr.size]; omega⟩))
    by_cases hWhole : (tokenSlotContents [high]).card ≤ q
    · obtain ⟨mid,c,hStep,hMid,hClear,hTakenHigh,hStepFrame,hPos,hCost⟩ :=
        wholeDirectoryLevel_runs (w := w) (splitProc := splitProc) (bits := bits) high hRegs
          (by simpa only [d,Nat.zero_add] using hHigh) hTopL hWhole (by omega) (by omega) hBase hPast
          hWord hSize hQFit
      have hFrame (a : ℕ) (ha : base ≤ a) (_ : a < past) : mid.mem a = st.mem a :=
        hStepFrame a (by omega) (by omega)
      have hSrcLow : TokenSlotsAt mid.mem base past src 0 low :=
        hLow.frame le_rfl (fun a ha hb => hStepFrame a (by omega) (by omega)) hFrame
      have hEmptyL (a : ℕ) (ha : taken ≤ a) (hb : a < taken+d) : mid.mem a = 0 :=
        (hStepFrame a (by omega) (by omega)).trans (hZeroL a ha (by omega))
      have hEmptyR (a : ℕ) (ha : residue ≤ a) (hb : a < residue+d) : mid.mem a = 0 :=
        (hStepFrame a (by omega) (by omega)).trans (hZeroR a ha (by omega))
      obtain ⟨done⟩ := ih hMid hSrcLow (by omega) (by omega) (by omega) hSize
        (by omega) (by omega) hEmptyL hEmptyR
      have hKeepTree (a : ℕ) (ha : base ≤ a) (_ : a < past) : done.after.mem a = mid.mem a :=
        done.frame a ⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega)⟩
      have hKeptHigh : TokenSlotsAt done.after.mem base past (taken+d) d [high] := by
        apply hTakenHigh.frame le_rfl _ hKeepTree
        intro a ha hb
        have hAddr : a = taken+d := by simp at hb; omega
        subst a
        exact done.frame _ ⟨Or.inr (by omega),Or.inr le_rfl,Or.inl (by omega)⟩
      have hSourceZero : done.after.mem (src+d) = 0 :=
        (done.frame _ ⟨Or.inr le_rfl,Or.inl (by omega),Or.inl (by omega)⟩).trans hClear
      have hResidueZero : done.after.mem (residue+d) = 0 :=
        (done.frame _ ⟨Or.inr (by omega),Or.inr (by omega),Or.inr le_rfl⟩).trans
          ((hStepFrame _ (by omega) (by omega)).trans hTopR)
      refine ⟨{
        after := done.after
        work := c+done.work+2
        rest := done.rest++[none]
        take := done.take++[high]
        left := done.left++[none]
        run := hJoin hStep done.run
        restAt := extendSliceDirectory done.restAt done.restLength ⟨hSourceZero,trivial⟩
        takeAt := extendSliceDirectory done.takeAt done.takeLength hKeptHigh
        leftAt := extendSliceDirectory done.leftAt done.leftLength ⟨hResidueZero,trivial⟩
        restLength := by simp [done.restLength]
        takeLength := by simp [done.takeLength]
        leftLength := by simp [done.leftLength]
        amount := ?_
        conserve := ?_
        frame := ?_
        pos := done.pos.trans hPos
        cost := ?_ }⟩
      · rw [tokenSlotContents_append,Multiset.card_add,done.amount]
        omega
      · simp only [tokenSlotContents_append,tokenSlotContents,add_zero]
        calc
          _ = (tokenSlotContents done.take+(tokenSlotContents done.rest+tokenSlotContents done.left))+
              tokenSlotContents [high] := by ac_rfl
          _ = _ := by rw [done.conserve]
      · intro a ha
        obtain ⟨hA,hB,hC⟩ := ha
        rw [hLen] at hA hB hC
        exact (done.frame a ⟨by omega,by omega,by omega⟩).trans
          (hStepFrame a (by omega) (by omega))
      · have hRestCost := done.cost
        rw [hLen]
        omega
    · cases high with
      | none => simp [tokenSlotContents] at hWhole
      | some block =>
        have hHighAt : TokenSlotsAt st.mem base past (src+d) d [some block] := by
          simpa only [d,Nat.zero_add] using hHigh
        obtain ⟨hRoot,hTree,_⟩ := hHighAt
        have hProper : q < 2^d := by
          simpa only [not_le,tokenSlotContents,add_zero,Multiset.coe_card,hTree.length] using hWhole
        obtain ⟨after,c,take,left,hStep,hAfter,hClear,hTaken,hTakeLen,hLeft,hLeftLen,hCount,hBag,
          hFrame,hPos,hCost⟩ := partialDirectoryLevel_runs (w := w) (bits := bits) hPlace hRegs hRoot hTree
            (by omega) (by omega) (by omega) hBase hPast hWord hSize (by omega) hProper
            (fun a ha hb => hZeroL a ha (by omega)) (fun a ha hb => hZeroR a ha (by omega))
        have hDone : Runs w host bits (sliceDirectoryLoop splitProc) after .normal after 2 :=
          runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,hAfter.quota],rfl,rfl,rfl⟩)
        have hLowRest : TokenSlotsAt after.mem base past src 0 low :=
          hLow.frame le_rfl (fun a ha hb => hFrame a (by omega) (Or.inl (by omega)) (Or.inl (by omega)))
            (fun a ha _ => hFrame a (by omega) (Or.inr (by omega)) (Or.inr (by omega)))
        have hTakeZero : after.mem (taken+d) = 0 :=
          (hFrame _ (by omega) (Or.inr le_rfl) (Or.inl (by omega))).trans hTopL
        have hLeftZero : after.mem (residue+d) = 0 :=
          (hFrame _ (by omega) (Or.inr (by omega)) (Or.inr le_rfl)).trans hTopR
        refine ⟨{
          after := after
          work := c+4
          rest := low++[none]
          take := take++[none]
          left := left++[none]
          run := hJoin hStep hDone
          restAt := extendSliceDirectory hLowRest rfl ⟨hClear,trivial⟩
          takeAt := extendSliceDirectory hTaken hTakeLen ⟨hTakeZero,trivial⟩
          leftAt := extendSliceDirectory hLeft hLeftLen ⟨hLeftZero,trivial⟩
          restLength := by simp
          takeLength := by simp [hTakeLen,d]
          leftLength := by simp [hLeftLen,d]
          amount := by simpa only [tokenSlotContents_append,tokenSlotContents,add_zero] using hCount
          conserve := ?_
          frame := ?_
          pos := hPos
          cost := by rw [hLen]; omega }⟩
        · simp only [tokenSlotContents_append,tokenSlotContents,add_zero]
          rw [← hBag]
          ac_rfl
        · intro a ha
          obtain ⟨hA,hB,hC⟩ := ha
          rw [hLen] at hA hB hC
          exact hFrame a (by omega) (by omega) (by omega)

/-- Remove exactly the requested tokens from a directory into a new
directory. The untouched blocks and one optional residue directory hold
all remaining tokens. No tree nodes are allocated. -/
theorem sliceTokenDirectory_runs {w k base past src taken residue splitProc q pos : ℕ} {host : Program}
    {bits : ℕ → Bool} {mem : ℕ → ℕ} (slots : List (Option (TokenBlockRef k)))
    (hPlace : host.procs[splitProc]? = some splitTokenBlockProcedure)
    (hSource : TokenSlotsAt mem base past src 0 slots)
    (hL : src+slots.length ≤ taken) (hR : taken+slots.length ≤ residue)
    (hTop : residue+slots.length ≤ base) (hBase : base ≤ past) (hPast : past ≤ 2^w)
    (hCap : 2^slots.length < 2^w) (hQuota : q ≤ (tokenSlotContents slots).card) (hQFit : q < 2^w)
    (hZeroL : ∀ a, taken ≤ a → a < taken+slots.length → mem a = 0)
    (hZeroR : ∀ a, residue ≤ a → a < residue+slots.length → mem a = 0) :
    ∃ (after : State) (work : ℕ) (rest take left : List (Option (TokenBlockRef k))),
      Runs w host bits (sliceTokenDirectory splitProc)
        (startState [src,taken,residue,slots.length,q] mem pos) (.returned 0) after work ∧
      TokenSlotsAt after.mem base past src 0 rest ∧ TokenSlotsAt after.mem base past taken 0 take ∧
      TokenSlotsAt after.mem base past residue 0 left ∧
      rest.length = slots.length ∧ take.length = slots.length ∧ left.length = slots.length ∧
      (tokenSlotContents take).card = q ∧
      tokenSlotContents take+(tokenSlotContents rest+tokenSlotContents left) = tokenSlotContents slots ∧
      (∀ a, (a < src ∨ src+slots.length ≤ a) → (a < taken ∨ taken+slots.length ≤ a) →
        (a < residue ∨ residue+slots.length ≤ a) → after.mem a = mem a) ∧ after.pos = pos ∧
      work ≤ 64*slots.length+11 := by
  obtain ⟨done⟩ := sliceDirectoryLoop_runs (host := host) (bits := bits)
    (st := startState [src,taken,residue,slots.length,q] mem pos) slots hPlace ⟨rfl,rfl,rfl,rfl,rfl⟩
    hSource hL hR hTop hBase hPast hCap hQuota hQFit hZeroL hZeroR
  have hZero : 0 < 2^w := Nat.two_pow_pos _
  have hRet : Runs w host bits (.ret (.const 0)) done.after (.returned 0) done.after 2 :=
    runs_ret_iff.mpr ⟨0,by simp [Expr.eval,hZero],rfl,rfl,rfl⟩
  have hRun : Runs w host bits (sliceTokenDirectory splitProc)
      (startState [src,taken,residue,slots.length,q] mem pos) (.returned 0) done.after (done.work+3) :=
    runs_seq_iff.mpr (Or.inr ⟨done.after,done.work,2,done.run,hRet,by omega⟩)
  exact ⟨done.after,done.work+3,done.rest,done.take,done.left,hRun,done.restAt,done.takeAt,done.leftAt,
    done.restLength,done.takeLength,done.leftLength,done.amount,done.conserve,
    fun a hs ht hr => done.frame a ⟨hs,ht,hr⟩,done.pos,by have := done.cost; omega⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
