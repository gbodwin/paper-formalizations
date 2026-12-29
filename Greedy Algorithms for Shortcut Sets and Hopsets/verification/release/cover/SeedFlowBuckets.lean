import ClaimFlowVertex
import SeedTokenDirectory

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM Transport

private theorem tokenSlotContents_zeros (k len : ℕ) :
    tokenSlotContents (List.replicate len (none : Option (TokenBlockRef k))) = 0 := by
  induction len with
  | zero => rfl
  | succ len ih => simpa only [List.replicate_succ,tokenSlotContents] using ih

def seedFlowArgs (layout : CoverTransportLayout) (levels source k : ℕ) : List ℕ :=
  [layout.bucket levels source,k,layout.trees]

/-- A zeroed transport arena becomes the exact initial bucket and owner
tables. Only the source's directory and the new tree allocations are written. -/
theorem seedFlowBuckets_runs {w n k h pos insertProc joinProc : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} {layout : CoverTransportLayout}
    (source : Fin n) (hInsert : host.procs[insertProc]? = some (insertTokenBlock insertProc joinProc))
    (hJoin : host.procs[joinProc]? = some joinTokenRoots) (hLayout : layout.Fits n (h+1))
    (hZero : ∀ a, layout.buckets ≤ a → mem a = 0) (hCap : k < 2^(h+1)) (hWord : 2^(h+1) < 2^w)
    (hTrees : 0 < layout.trees) (hFit : layout.trees+2*(h+1)*k < 2^w) :
    let s := State.initial (k := k) (h := h) source
    ∃ (after : WordRAM.State) (heap work : ℕ),
      Runs w host bits (seedTokenDirectory insertProc) (startState (seedFlowArgs layout (h+1) source.val k) mem pos)
        (.returned heap) after work ∧
      FlowBucketsAt layout after.mem heap s ∧ FlowOwnersAt layout after.mem s ∧
      layout.trees ≤ heap ∧ heap ≤ layout.trees+2*(h+1)*k ∧
      (∀ a, a < layout.buckets → after.mem a = mem a) ∧
      (∀ a, heap ≤ a → after.mem a = 0) ∧ after.pos = pos ∧ work ≤ (36*(h+1)+20)*k+5 := by
  let s := State.initial (k := k) (h := h) source
  let src := layout.bucket (h+1) source.val
  have hSrc : layout.buckets ≤ src := Nat.le_add_right _ _
  have hEnd : src+(h+1) ≤ layout.owners := layout.bucket_end hLayout source
  have hOwners : layout.owners+n ≤ layout.taken := hLayout.2.1
  have hTake : layout.taken+(h+1) ≤ layout.residue := hLayout.2.2.1
  have hLeft : layout.residue+(h+1) ≤ layout.trees := hLayout.2.2.2
  let zero := List.replicate (h+1) (none : Option (TokenBlockRef k))
  have hSlots : TokenSlotsAt mem layout.trees layout.trees src 0 zero :=
    TokenSlotsAt.zeros (fun a ha _ => hZero a (hSrc.trans ha))
  have hLen : zero.length = h+1 := List.length_replicate
  obtain ⟨after,heap,work,out,hRun,hOut,hLength,hBag,hGrow,hBound,hFrame,hPos,hWork⟩ :=
    seedTokenDirectory_runs (src := src) (past := layout.trees) (host := host) (bits := bits) (pos := pos)
      zero hInsert hJoin hSlots (tokenSlotContents_zeros _ _) (hCap.trans hWord) (by simpa only [hLen] using hCap)
      (by rw [hLen]; omega) le_rfl hTrees (by simpa only [hLen] using hFit)
  rw [hLen] at hLength hBound hFrame hWork
  refine ⟨after,heap,work,hRun,?_,?_,hGrow,hBound,?_,?_,hPos,hWork⟩
  · refine ⟨?_,?_,?_⟩
    · intro v
      by_cases hv : v=source
      · subst v
        exact ⟨out,hLength,hOut,by simpa [s,hCap] using hBag⟩
      · let dst := layout.bucket (h+1) v.val
        have hDst : layout.buckets ≤ dst := Nat.le_add_right _ _
        have hDstEnd : dst+(h+1) ≤ layout.owners := layout.bucket_end hLayout v
        have hSep : dst+(h+1) ≤ src ∨ src+(h+1) ≤ dst := layout.bucket_separate hv
        have hAt : TokenSlotsAt after.mem layout.trees heap dst 0 zero := by
          apply TokenSlotsAt.zeros
          intro a ha hb
          exact (hFrame a (by omega) (Or.inl (by omega))).trans (hZero a (hDst.trans ha))
        exact ⟨zero,hLen,hAt,by simp [hv,zero,tokenSlotContents_zeros]⟩
    · intro a ha hb
      exact (hFrame a (Or.inr (by omega)) (Or.inl (by omega))).trans (hZero a (by omega))
    · intro a ha hb
      exact (hFrame a (Or.inr (by omega)) (Or.inl (by omega))).trans (hZero a (by omega))
  · have hz (v : Fin n) : after.mem (layout.owners+v.val) = 0 := by
      have hv := v.isLt
      exact (hFrame _ (Or.inr (by omega)) (Or.inl (by omega))).trans (hZero _ (by omega))
    exact ⟨fun v => by simp only [hz,Nat.zero_le],fun v i => by simp [hz]⟩
  · intro a ha
    exact hFrame a (Or.inl (by omega)) (Or.inl (by omega))
  · intro a ha
    exact (hFrame a (Or.inr (by omega)) (Or.inr ha)).trans (hZero a (by omega))

end GreedyShortcuts.ChainCoverFlow.SparseInput
