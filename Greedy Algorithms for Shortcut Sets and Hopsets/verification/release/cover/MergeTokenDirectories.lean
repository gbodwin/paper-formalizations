import MoveTokenBlock

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

private def slotMembers {k : ℕ} : Option (TokenBlockRef k) → Multiset (Fin k)
  | none => 0
  | some block => block.members

private theorem tokenSlotContents_cons {k : ℕ} (head : Option (TokenBlockRef k))
    (tail : List (Option (TokenBlockRef k))) :
    tokenSlotContents (head::tail) = slotMembers head + tokenSlotContents tail := by
  cases head <;> simp [tokenSlotContents,slotMembers]

private def mergeDirectoryHead (moveProc : ℕ) : Stmt :=
  .cond (.load (.reg 0)) (.call 2 moveProc [.reg 0,.reg 1,.reg 2]) .nop

private def advanceDirectories : Stmt :=
  .assign 0 (.bin .add (.reg 0) (.const 1)) ;;
  .assign 1 (.bin .add (.reg 1) (.const 1)) ;;
  .assign 3 (.bin .sub (.reg 3) (.const 1))

private def mergeDirectoryLoop (moveProc : ℕ) : Stmt :=
  .loop (.reg 3) (mergeDirectoryHead moveProc ;; advanceDirectories)

/-- Drain a token directory into another one, preserving the total bag.
Each occupied source slot is processed by one carry. -/
def mergeTokenDirectories (moveProc : ℕ) : Stmt :=
  mergeDirectoryLoop moveProc ;; .ret (.reg 2)

private structure DirectoryRegisters (st : State) (src dest past levels : ℕ) : Prop where
  src : st.regs 0 = src
  dest : st.regs 1 = dest
  heap : st.regs 2 = past
  levels : st.regs 3 = levels

private theorem mergeDirectoryHead_runs {w k src dest h base past levels moveProc insertProc joinProc : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State} (head : Option (TokenBlockRef k))
    (destSlots : List (Option (TokenBlockRef k)))
    (hMove : host.procs[moveProc]? = some (moveTokenBlock insertProc))
    (hInsert : host.procs[insertProc]? = some (insertTokenBlock insertProc joinProc))
    (hJoin : host.procs[joinProc]? = some joinTokenRoots)
    (hRegs : DirectoryRegisters st src dest past levels)
    (hSrc : TokenSlotsAt st.mem base past src h [head])
    (hDest : TokenSlotsAt st.mem base past dest h destSlots)
    (hCapacity : (slotMembers head).card+(tokenSlotContents destSlots).card < 2^(h+destSlots.length))
    (hApart : src < dest ∨ dest+destSlots.length ≤ src)
    (hSourceFits : src < base) (hDestFits : dest+destSlots.length ≤ base)
    (hBase : base ≤ past) (hPast : 0 < past) (hFit : past+2*destSlots.length < 2^w) :
    ∃ (after : State) (next work : ℕ) (out : List (Option (TokenBlockRef k))),
      Runs w host bits (mergeDirectoryHead moveProc) st .normal after work ∧
      after.mem src = 0 ∧ TokenSlotsAt after.mem base next dest h out ∧ out.length = destSlots.length ∧
      tokenSlotContents out = slotMembers head+tokenSlotContents destSlots ∧
      DirectoryRegisters after src dest next levels ∧ past ≤ next ∧ next ≤ past+2*destSlots.length ∧
      (∀ a, a ≠ src → (a < dest ∨ dest+destSlots.length ≤ a) → (a < past ∨ next ≤ a) →
        after.mem a = st.mem a) ∧ after.pos = st.pos ∧ work ≤ 36*destSlots.length+28 := by
  cases head with
  | none =>
    have hz : st.mem src = 0 := hSrc.1
    have hRun : Runs w host bits (mergeDirectoryHead moveProc) st .normal st 4 :=
      runs_cond_iff.mpr ⟨0,1,by simp [Expr.eval,hRegs.src,hz],⟨1,rfl⟩,rfl⟩
    exact ⟨st,past,4,destSlots,hRun,hz,hDest,rfl,by simp [slotMembers],hRegs,le_rfl,
      Nat.le_add_right _ _,fun _ _ _ _ => rfl,rfl,by omega⟩
  | some block =>
    obtain ⟨hRead,hBlock,_⟩ := hSrc
    have hSpace : (tokenSlotContents destSlots).card+2^h < 2^(h+destSlots.length) := by
      simpa [slotMembers,hBlock.length,Nat.add_comm] using hCapacity
    obtain ⟨moved,next,work,out,hRun,hClear,hNew,hLen,hBag,hNext,hAllocated,hFrame,hPos,hWork⟩ :=
      moveTokenBlock_runs (host := host) (bits := bits) (pos := st.pos) destSlots
        hInsert hJoin hRead hBlock hDest hSpace hApart hSourceFits hDestFits hBase hPast hFit
    let after := {moved with regs := Function.update st.regs 2 next}
    have hInvoke : Runs w host bits (.call 2 moveProc [.reg 0,.reg 1,.reg 2]) st
        .normal after (work+4) := by
      refine runs_call_iff.mpr ⟨[src,dest,past],_,.returned next,moved,work,?_,hMove,hRun,rfl,rfl,?_⟩
      · simp [evalArgs,Expr.eval,hRegs.src,hRegs.dest,hRegs.heap]
      · simp [argsSize,Expr.size]
        omega
    have hNonzero := hBlock.nonzero.ne'
    have hBranch : Runs w host bits (mergeDirectoryHead moveProc) st .normal after (work+7) := by
      refine runs_cond_iff.mpr ⟨block.root,work+4,by simp [Expr.eval,hRegs.src,hRead],?_,?_⟩
      · simpa only [ite_eq_right hNonzero] using hInvoke
      · simp [Expr.size]
        omega
    refine ⟨after,next,work+7,out,hBranch,hClear,hNew,hLen,hBag,?_,hNext,hAllocated,hFrame,hPos,by omega⟩
    exact ⟨by simp [after,hRegs.src],by simp [after,hRegs.dest],by simp [after],by simp [after,hRegs.levels]⟩

private theorem advanceDirectories_runs {w src dest past levels : ℕ} {host : Program}
    {bits : ℕ → Bool} {st : State} (hRegs : DirectoryRegisters st src dest past (levels+1))
    (hSrc : src+1 < 2^w) (hDest : dest+1 < 2^w) (hLevels : levels < 2^w) :
    ∃ after, Runs w host bits advanceDirectories st .normal after 14 ∧
      DirectoryRegisters after (src+1) (dest+1) past levels ∧ after.mem = st.mem ∧ after.pos = st.pos := by
  let updated := Function.update (Function.update st.regs 0 (src+1)) 1 (dest+1)
  let after := {st with regs := Function.update updated 3 levels}
  have hOne : 1 < 2^w := by omega
  refine ⟨after,⟨4,?_⟩,?_,rfl,rfl⟩
  · simp [advanceDirectories,exec,Expr.eval,BinOp.eval,Expr.size,after,updated,hRegs.src,hRegs.dest,
      hRegs.levels,hSrc,hDest,hLevels,hOne]
  · exact ⟨by simp [after,updated],by simp [after,updated],by simp [after,updated,hRegs.heap],
      by simp [after]⟩

private theorem TokenSlotsAt.head_tail {k addr h base past : ℕ} {mem : ℕ → ℕ}
    {head : Option (TokenBlockRef k)} {tail : List (Option (TokenBlockRef k))}
    (hSlots : TokenSlotsAt mem base past addr h (head::tail)) :
    TokenSlotsAt mem base past addr h [head] ∧ TokenSlotsAt mem base past (addr+1) (h+1) tail := by
  cases head with
  | none => exact ⟨⟨hSlots.1,trivial⟩,hSlots.2⟩
  | some block => exact ⟨⟨hSlots.1,hSlots.2.1,trivial⟩,hSlots.2.2⟩

set_option maxHeartbeats 1200000 in
private theorem mergeDirectoryLoop_runs {w k h base past src dest moveProc insertProc joinProc : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State}
    (sourceSlots destSlots : List (Option (TokenBlockRef k)))
    (hMove : host.procs[moveProc]? = some (moveTokenBlock insertProc))
    (hInsert : host.procs[insertProc]? = some (insertTokenBlock insertProc joinProc))
    (hJoin : host.procs[joinProc]? = some joinTokenRoots)
    (hRegs : DirectoryRegisters st src dest past sourceSlots.length)
    (hSrc : TokenSlotsAt st.mem base past src h sourceSlots)
    (hDest : TokenSlotsAt st.mem base past dest h destSlots)
    (hLength : destSlots.length = sourceSlots.length)
    (hCapacity : (tokenSlotContents sourceSlots).card+(tokenSlotContents destSlots).card <
      2^(h+sourceSlots.length))
    (hApart : src+sourceSlots.length ≤ dest ∨ dest+sourceSlots.length ≤ src)
    (hSrcFit : src+sourceSlots.length ≤ base) (hDestFit : dest+sourceSlots.length ≤ base)
    (hBase : base ≤ past) (hPast : 0 < past) (hFit : past+2*sourceSlots.length^2 < 2^w) :
    ∃ (after : State) (next work : ℕ) (out : List (Option (TokenBlockRef k))),
      Runs w host bits (mergeDirectoryLoop moveProc) st .normal after work ∧
      TokenSlotsAt (k := k) after.mem base next src h (List.replicate sourceSlots.length none) ∧
      TokenSlotsAt after.mem base next dest h out ∧ out.length = sourceSlots.length ∧
      tokenSlotContents out = tokenSlotContents sourceSlots+tokenSlotContents destSlots ∧
      after.regs 2 = next ∧ past ≤ next ∧ next ≤ past+2*sourceSlots.length^2 ∧
      (∀ a, (a < src ∨ src+sourceSlots.length ≤ a) → (a < dest ∨ dest+sourceSlots.length ≤ a) →
        (a < past ∨ next ≤ a) → after.mem a = st.mem a) ∧
      after.pos = st.pos ∧ work ≤ 36*sourceSlots.length^2+45*sourceSlots.length+2 := by
  induction sourceSlots generalizing h past src dest st destSlots with
  | nil =>
    refine ⟨st,past,2,destSlots,?_,trivial,hDest,hLength,by simp [tokenSlotContents],hRegs.heap,le_rfl,
      Nat.le_add_right _ _,fun _ _ _ _ => rfl,rfl,by simp⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simpa [Expr.eval] using hRegs.levels,rfl,rfl,rfl⟩)
  | cons head rest ih =>
    let L := rest.length
    have hLen : (head::rest).length = L+1 := rfl
    rw [hLen] at hApart hSrcFit hDestFit hFit
    have hCnt : destSlots.length = L+1 := hLength.trans hLen
    have hCapHead : (slotMembers head).card+(tokenSlotContents destSlots).card < 2^(h+destSlots.length) := by
      rw [tokenSlotContents_cons,Multiset.card_add] at hCapacity
      rw [hLength]
      omega
    have hSlotSquare : L+1 ≤ (L+1)^2 := by nlinarith only [Nat.zero_le L]
    have hFrontFit : past+2*destSlots.length < 2^w := by rw [hCnt]; omega
    obtain ⟨hHead,hTail⟩ := hSrc.head_tail
    obtain ⟨mid,heap,c,moved,hFront,hClear,hMoved,hMovedLen,hMovedBag,hMidRegs,hExtend,hHeapBound,
      hFrontFrame,hMidPos,hFrontWork⟩ :=
      mergeDirectoryHead_runs (bits := bits) head destSlots hMove hInsert hJoin hRegs hHead hDest
        hCapHead (by omega) (by omega) (by omega) hBase hPast hFrontFit
    have hHeap : heap+2*L^2 ≤ past+2*(L+1)^2 := by
      rw [hCnt] at hHeapBound
      nlinarith only [hHeapBound,Nat.zero_le L]
    have hRecFit : heap+2*L^2 < 2^w := hHeap.trans_lt hFit
    have hReadTail : TokenSlotsAt mid.mem base heap (src+1) (h+1) rest := by
      apply hTail.frame hExtend
      · intro a ha hb
        exact hFrontFrame a (by omega) (by omega) (Or.inl (by omega))
      · intro a ha hb
        exact hFrontFrame a (by omega) (Or.inr (by omega)) (Or.inl hb)
    cases moved with
    | nil => simp [hCnt] at hMovedLen
    | cons movedHead movedTail =>
      obtain ⟨hMovedHead,hMovedTail⟩ := hMoved.head_tail
      have hMovedTailLen : movedTail.length = rest.length := by
        rw [hCnt,List.length_cons] at hMovedLen
        omega
      have hRemCap : (tokenSlotContents rest).card+(tokenSlotContents movedTail).card <
          2^((h+1)+rest.length) := by
        rw [show h+1+rest.length = h+(head::rest).length by simp; omega]
        have hMass := congrArg Multiset.card hMovedBag
        simp only [tokenSlotContents_cons,Multiset.card_add] at hMass hCapacity
        omega
      obtain ⟨advanced,hAdvance,hAdvancedRegs,hMem,hAdvancedPos⟩ :=
        advanceDirectories_runs (w := w) (host := host) (bits := bits) (levels := L) (hLen ▸ hMidRegs)
          (by omega) (by omega) (by omega)
      have hSrcTail : TokenSlotsAt advanced.mem base heap (src+1) (h+1) rest :=
        hMem.symm ▸ hReadTail
      have hDestTail : TokenSlotsAt advanced.mem base heap (dest+1) (h+1) movedTail :=
        hMem.symm ▸ hMovedTail
      obtain ⟨after,next,work,out,hRun,hEmpty,hOut,hOutLen,hBag,hFinalReg,hFinalHeap,hFinalHeapBound,
        hRecFrame,hFinalPos,hRecCost⟩ :=
        ih movedTail hAdvancedRegs hSrcTail hDestTail hMovedTailLen hRemCap
          (by omega) (by omega) (by omega) (by omega) (by omega) hRecFit
      have hStep : Runs w host bits (mergeDirectoryHead moveProc ;; advanceDirectories) st
          .normal advanced (c+15) :=
        runs_seq_iff.mpr (Or.inr ⟨mid,c,14,hFront,hAdvance,by omega⟩)
      have hWhole : Runs w host bits (mergeDirectoryLoop moveProc) st .normal after (c+15+work+2) :=
        runs_loop_iff.mpr (Or.inr (Or.inr ⟨L+1,advanced,c+15,work,
          by simp [Expr.eval,hRegs.levels,hLen],by omega,hStep,hRun,by simp [Expr.size]; omega⟩))
      have hOldTree (a : ℕ) (ha : base ≤ a) (hb : a < heap) : after.mem a = mid.mem a :=
        (hRecFrame a (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl hb)).trans (congrFun hMem a)
      have hOutHead : TokenSlotsAt after.mem base next dest h [movedHead] := by
        apply hMovedHead.frame hFinalHeap
        · intro a ha hb
          have he : a = dest := by simp at hb; omega
          subst a
          exact (hRecFrame dest (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans (congrFun hMem dest)
        · exact hOldTree
      have hSrcZero : after.mem src = 0 :=
        (hRecFrame src (Or.inl (by omega)) (by omega) (Or.inl (by omega))).trans
          ((congrFun hMem src).trans hClear)
      refine ⟨after,next,c+15+work+2,movedHead::out,hWhole,?_,?_,by simp [hOutLen],
        ?_,hFinalReg,hExtend.trans hFinalHeap,?_,?_,hFinalPos.trans (hAdvancedPos.trans hMidPos),?_⟩
      · rw [List.length_cons,List.replicate_succ]
        exact ⟨hSrcZero,hEmpty⟩
      · cases movedHead with
        | none => exact ⟨hOutHead.1,hOut⟩
        | some block => exact ⟨hOutHead.1,hOutHead.2.1,hOut⟩
      · have hFull : slotMembers movedHead+tokenSlotContents movedTail =
            slotMembers head+tokenSlotContents destSlots := by
          simpa only [tokenSlotContents_cons] using hMovedBag
        simp only [tokenSlotContents_cons,hBag]
        calc
          _ = tokenSlotContents rest+(slotMembers movedHead+tokenSlotContents movedTail) := by ac_rfl
          _ = _ := by rw [hFull]; ac_rfl
      · exact hFinalHeapBound.trans (by simpa only [hLen] using hHeap)
      · intro a ha hb hc
        have hRange : a < heap ∨ next ≤ a := by omega
        exact (hRecFrame a (by omega) (by omega) hRange).trans
          ((congrFun hMem a).trans (hFrontFrame a (by omega) (by omega) (by omega)))
      · rw [hCnt] at hFrontWork
        rw [hLen]
        change work ≤ 36*L^2+45*L+2 at hRecCost
        nlinarith only [hFrontWork,hRecCost,Nat.zero_le L]

theorem mergeTokenDirectories_runs {w k h base past src dest pos moveProc insertProc joinProc : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ}
    (sourceSlots destSlots : List (Option (TokenBlockRef k)))
    (hMove : host.procs[moveProc]? = some (moveTokenBlock insertProc))
    (hInsert : host.procs[insertProc]? = some (insertTokenBlock insertProc joinProc))
    (hJoin : host.procs[joinProc]? = some joinTokenRoots)
    (hSrc : TokenSlotsAt mem base past src h sourceSlots)
    (hDest : TokenSlotsAt mem base past dest h destSlots)
    (hLength : destSlots.length = sourceSlots.length)
    (hCapacity : (tokenSlotContents sourceSlots).card+(tokenSlotContents destSlots).card <
      2^(h+sourceSlots.length))
    (hApart : src+sourceSlots.length ≤ dest ∨ dest+sourceSlots.length ≤ src)
    (hSrcFit : src+sourceSlots.length ≤ base) (hDestFit : dest+sourceSlots.length ≤ base)
    (hBase : base ≤ past) (hPast : 0 < past) (hFit : past+2*sourceSlots.length^2 < 2^w) :
    ∃ (after : State) (next work : ℕ) (out : List (Option (TokenBlockRef k))),
      Runs w host bits (mergeTokenDirectories moveProc)
        (startState [src,dest,past,sourceSlots.length] mem pos) (.returned next) after work ∧
      TokenSlotsAt (k := k) after.mem base next src h (List.replicate sourceSlots.length none) ∧
      TokenSlotsAt after.mem base next dest h out ∧ out.length = sourceSlots.length ∧
      tokenSlotContents out = tokenSlotContents sourceSlots+tokenSlotContents destSlots ∧
      past ≤ next ∧ next ≤ past+2*sourceSlots.length^2 ∧
      (∀ a, (a < src ∨ src+sourceSlots.length ≤ a) → (a < dest ∨ dest+sourceSlots.length ≤ a) →
        (a < past ∨ next ≤ a) → after.mem a = mem a) ∧
      after.pos = pos ∧ work ≤ 36*sourceSlots.length^2+45*sourceSlots.length+5 := by
  obtain ⟨after,next,work,out,hRun,hEmpty,hOut,hOutLen,hBag,hReg,hNext,hHeap,hFrame,hPos,hWork⟩ :=
    mergeDirectoryLoop_runs (bits := bits) (st := startState [src,dest,past,sourceSlots.length] mem pos)
      sourceSlots destSlots hMove hInsert hJoin ⟨rfl,rfl,rfl,rfl⟩
      hSrc hDest hLength hCapacity hApart hSrcFit hDestFit hBase hPast hFit
  have hRet : Runs w host bits (.ret (.reg 2)) after (.returned next) after 2 :=
    runs_ret_iff.mpr ⟨next,by simp [Expr.eval,hReg],rfl,rfl,rfl⟩
  refine ⟨after,next,work+3,out,runs_seq_iff.mpr (Or.inr ⟨after,work,2,hRun,hRet,by omega⟩),
    hEmpty,hOut,hOutLen,hBag,hNext,hHeap,hFrame,hPos,by omega⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
