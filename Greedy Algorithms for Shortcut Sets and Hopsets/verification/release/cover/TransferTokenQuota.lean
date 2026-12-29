import SliceTokenDirectory
import MergeTokenDirectories

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

private def sliceTransferArgs : List Expr := [.reg 0,.reg 2,.reg 3,.reg 4,.reg 6]
private def mergeTransferArgs (src dest : ℕ) : List Expr := [.reg src,.reg dest,.reg 5,.reg 4]

/-- Move exactly one positive row's token quota. The two scratch
directories are empty again when the move returns. -/
def transferTokenQuota (sliceProc mergeProc : ℕ) : Stmt :=
  .call 7 sliceProc sliceTransferArgs ;;
  .call 5 mergeProc (mergeTransferArgs 2 1) ;;
  .call 5 mergeProc (mergeTransferArgs 3 0) ;;
  .ret (.reg 5)

set_option maxHeartbeats 1200000 in
theorem transferTokenQuota_runs {w k src dest taken residue base past q pos : ℕ}
    {sliceProc splitProc mergeProc moveProc insertProc joinProc : ℕ} {host : Program} {bits : ℕ → Bool}
    {mem : ℕ → ℕ} (sourceSlots destSlots : List (Option (TokenBlockRef k)))
    (hSlice : host.procs[sliceProc]? = some (sliceTokenDirectory splitProc))
    (hSplit : host.procs[splitProc]? = some splitTokenBlockProcedure)
    (hMerge : host.procs[mergeProc]? = some (mergeTokenDirectories moveProc))
    (hMove : host.procs[moveProc]? = some (moveTokenBlock insertProc))
    (hInsert : host.procs[insertProc]? = some (insertTokenBlock insertProc joinProc))
    (hJoin : host.procs[joinProc]? = some joinTokenRoots)
    (hSrc : TokenSlotsAt mem base past src 0 sourceSlots)
    (hDest : TokenSlotsAt mem base past dest 0 destSlots)
    (hLen : destSlots.length = sourceSlots.length)
    (hApart : src+sourceSlots.length ≤ dest ∨ dest+sourceSlots.length ≤ src)
    (hS : src+sourceSlots.length ≤ taken) (hD : dest+sourceSlots.length ≤ taken)
    (hT : taken+sourceSlots.length ≤ residue) (hR : residue+sourceSlots.length ≤ base)
    (hBase : base ≤ past) (hPast : 0 < past) (hFit : past+4*sourceSlots.length^2 < 2^w)
    (hWord : 2^sourceSlots.length < 2^w)
    (hQuota : q ≤ (tokenSlotContents sourceSlots).card)
    (hCapacity : (tokenSlotContents sourceSlots).card+(tokenSlotContents destSlots).card < 2^sourceSlots.length)
    (hEmptyT : ∀ a, taken ≤ a → a < taken+sourceSlots.length → mem a = 0)
    (hEmptyR : ∀ a, residue ≤ a → a < residue+sourceSlots.length → mem a = 0) :
    ∃ (after : State) (next work : ℕ) (sourceOut destOut : List (Option (TokenBlockRef k)))
        (moved : Multiset (Fin k)),
      Runs w host bits (transferTokenQuota sliceProc mergeProc)
        (startState [src,dest,taken,residue,sourceSlots.length,past,q] mem pos)
        (.returned next) after work ∧
      TokenSlotsAt after.mem base next src 0 sourceOut ∧ sourceOut.length = sourceSlots.length ∧
      TokenSlotsAt after.mem base next dest 0 destOut ∧ destOut.length = sourceSlots.length ∧
      TokenSlotsAt (k := k) after.mem base next taken 0 (List.replicate sourceSlots.length none) ∧
      TokenSlotsAt (k := k) after.mem base next residue 0 (List.replicate sourceSlots.length none) ∧
      moved.card = q ∧ moved+tokenSlotContents sourceOut = tokenSlotContents sourceSlots ∧
      tokenSlotContents destOut = moved+tokenSlotContents destSlots ∧
      past ≤ next ∧ next ≤ past+4*sourceSlots.length^2 ∧
      (∀ a, (a < src ∨ src+sourceSlots.length ≤ a) → (a < dest ∨ dest+sourceSlots.length ≤ a) →
        (a < taken ∨ taken+sourceSlots.length ≤ a) → (a < residue ∨ residue+sourceSlots.length ≤ a) →
        (a < past ∨ next ≤ a) → after.mem a = mem a) ∧
      after.pos = pos ∧ work ≤ 72*sourceSlots.length^2+154*sourceSlots.length+42 := by
  let L := sourceSlots.length
  let start := startState [src,dest,taken,residue,L,past,q] mem pos
  have hQ : q < 2^w := by omega
  obtain ⟨sliced,cSlice,rest,take,left,hSliceRun,hRest,hTake,hLeft,hRestLen,hTakeLen,hLeftLen,
    hAmount,hPartition,hSliceFrame,hSlicePos,hSliceWork⟩ :=
    sliceTokenDirectory_runs (host := host) (bits := bits) (pos := pos) sourceSlots
      hSplit hSrc hS hT hR hBase (by omega) hWord hQuota hQ hEmptyT hEmptyR
  have hSliceTree (a : ℕ) (ha : base ≤ a) (_ : a < past) : sliced.mem a = mem a :=
    hSliceFrame a (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
  have hDestAfterSlice : TokenSlotsAt sliced.mem base past dest 0 destSlots :=
    hDest.frame le_rfl (fun a ha hb => hSliceFrame a (by omega) (Or.inl (by omega)) (Or.inl (by omega))) hSliceTree
  have hMass := congrArg Multiset.card hPartition
  simp only [Multiset.card_add] at hMass
  have hTakeCapacity : (tokenSlotContents take).card+(tokenSlotContents destSlots).card <
      2^(0+take.length) := by rw [Nat.zero_add,hTakeLen]; omega
  have hFirstFit : past+2*take.length^2 < 2^w := by rw [hTakeLen]; omega
  obtain ⟨first,heap,cFirst,doneDest,hFirstRun,hTakeEmpty,hDoneDest,hDestLen,hDestBag,
    hExtend₁,hBound₁,hFrame₁,hPos₁,hWork₁⟩ :=
    mergeTokenDirectories_runs (host := host) (bits := bits) (pos := sliced.pos) take destSlots
      hMove hInsert hJoin hTake hDestAfterSlice (hLen.trans hTakeLen.symm) hTakeCapacity
      (by rw [hTakeLen]; omega) (by rw [hTakeLen]; omega) (by rw [hTakeLen]; omega) hBase hPast hFirstFit
  have hTree₁ (a : ℕ) (ha : base ≤ a) (hb : a < past) : first.mem a = sliced.mem a :=
    hFrame₁ a (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl hb)
  have hRest₁ : TokenSlotsAt first.mem base heap src 0 rest :=
    hRest.frame hExtend₁ (fun a ha hb => hFrame₁ a (Or.inl (by omega)) (by omega) (Or.inl (by omega))) hTree₁
  have hLeft₁ : TokenSlotsAt first.mem base heap residue 0 left :=
    hLeft.frame hExtend₁ (fun a ha hb => hFrame₁ a (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))) hTree₁
  have hLeftCapacity : (tokenSlotContents left).card+(tokenSlotContents rest).card <
      2^(0+left.length) := by rw [Nat.zero_add,hLeftLen]; omega
  have hSecondFit : heap+2*left.length^2 < 2^w := by rw [hTakeLen] at hBound₁; rw [hLeftLen]; omega
  obtain ⟨done,next,cSecond,doneSrc,hSecondRun,hLeftEmpty,hDoneSrc,hSrcLen,hSrcBag,
    hExtend₂,hBound₂,hFrame₂,hPos₂,hWork₂⟩ :=
    mergeTokenDirectories_runs (host := host) (bits := bits) (pos := first.pos) left rest
      hMove hInsert hJoin hLeft₁ hRest₁ (hRestLen.trans hLeftLen.symm) hLeftCapacity
      (by rw [hLeftLen]; omega) (by rw [hLeftLen]; omega) (by rw [hLeftLen]; omega) (by omega) (by omega) hSecondFit
  have hTree₂ (a : ℕ) (ha : base ≤ a) (hb : a < heap) : done.mem a = first.mem a :=
    hFrame₂ a (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl hb)
  have hDestFinal : TokenSlotsAt done.mem base next dest 0 doneDest :=
    hDoneDest.frame hExtend₂ (fun a ha hb => hFrame₂ a (Or.inl (by omega)) (by omega) (Or.inl (by omega))) hTree₂
  have hTakeFinal : TokenSlotsAt (k := k) done.mem base next taken 0 (List.replicate L none) := by
    rw [hTakeLen] at hTakeEmpty
    apply hTakeEmpty.frame hExtend₂ _ hTree₂
    intro a ha hb
    rw [List.length_replicate] at hb
    exact hFrame₂ a (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
  let afterSlice := {sliced with regs := Function.update start.regs 7 0}
  let afterFirst := {first with regs := Function.update afterSlice.regs 5 heap}
  let after := {done with regs := Function.update afterFirst.regs 5 next}
  have hBegin : Runs w host bits (.call 7 sliceProc sliceTransferArgs) start .normal afterSlice (cSlice+6) := by
    refine runs_call_iff.mpr ⟨[src,taken,residue,L,q],_,.returned 0,sliced,cSlice,?_,hSlice,hSliceRun,rfl,rfl,?_⟩
    · simp [sliceTransferArgs,evalArgs,Expr.eval,start,startState]
    · simp [sliceTransferArgs,argsSize,Expr.size]
      omega
  have hFirst : Runs w host bits (.call 5 mergeProc (mergeTransferArgs 2 1)) afterSlice .normal afterFirst
      (cFirst+5) := by
    refine runs_call_iff.mpr ⟨[taken,dest,past,take.length],_,.returned heap,first,cFirst,?_,hMerge,hFirstRun,rfl,rfl,?_⟩
    · simp [mergeTransferArgs,evalArgs,Expr.eval,afterSlice,start,startState,L,hTakeLen]
    · simp [mergeTransferArgs,argsSize,Expr.size]
      omega
  have hSecond : Runs w host bits (.call 5 mergeProc (mergeTransferArgs 3 0)) afterFirst .normal after
      (cSecond+5) := by
    refine runs_call_iff.mpr ⟨[residue,src,heap,left.length],_,.returned next,done,cSecond,?_,hMerge,hSecondRun,rfl,rfl,?_⟩
    · simp [mergeTransferArgs,evalArgs,Expr.eval,afterFirst,afterSlice,start,startState,L,hLeftLen]
    · simp [mergeTransferArgs,argsSize,Expr.size]
      omega
  have hRet : Runs w host bits (.ret (.reg 5)) after (.returned next) after 2 :=
    runs_ret_iff.mpr ⟨next,by simp [Expr.eval,after],rfl,rfl,rfl⟩
  have hSuffix : Runs w host bits (.call 5 mergeProc (mergeTransferArgs 3 0) ;; .ret (.reg 5)) afterFirst
      (.returned next) after (cSecond+8) :=
    runs_seq_iff.mpr (Or.inr ⟨after,cSecond+5,2,hSecond,hRet,by omega⟩)
  have hMiddle : Runs w host bits (.call 5 mergeProc (mergeTransferArgs 2 1) ;;
      .call 5 mergeProc (mergeTransferArgs 3 0) ;; .ret (.reg 5)) afterSlice
      (.returned next) after (cFirst+cSecond+14) :=
    runs_seq_iff.mpr (Or.inr ⟨afterFirst,cFirst+5,cSecond+8,hFirst,hSuffix,by omega⟩)
  refine ⟨after,next,cSlice+cFirst+cSecond+21,doneSrc,doneDest,tokenSlotContents take,?_,
    hDoneSrc,hSrcLen.trans hLeftLen,hDestFinal,hDestLen.trans hTakeLen,hTakeFinal,?_,hAmount,?_,hDestBag,
    hExtend₁.trans hExtend₂,?_,?_,hPos₂.trans (hPos₁.trans hSlicePos),?_⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨afterSlice,cSlice+6,cFirst+cSecond+14,hBegin,hMiddle,by omega⟩)
  · rw [← hLeftLen]
    exact hLeftEmpty
  · rw [hSrcBag,add_comm (tokenSlotContents left)]
    exact hPartition
  · rw [hTakeLen] at hBound₁
    rw [hLeftLen] at hBound₂
    omega
  · intro a hs hd ht hr hh
    have hHeap₁ : a < past ∨ heap ≤ a := by omega
    have hHeap₂ : a < heap ∨ next ≤ a := by omega
    exact (hFrame₂ a (by omega) (by omega) hHeap₂).trans
      ((hFrame₁ a (by omega) (by omega) hHeap₁).trans (hSliceFrame a hs ht hr))
  · rw [hTakeLen] at hWork₁
    rw [hLeftLen] at hWork₂
    omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
