import TokenDirectoryAbstract
import TransferTokenQuota
import GreedyShortcuts.ChainCoverFlowRelational

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM Buckets

structure CoverTransportLayout where
  buckets : ℕ
  owners : ℕ
  taken : ℕ
  residue : ℕ
  trees : ℕ

def CoverTransportLayout.bucket (layout : CoverTransportLayout) (levels v : ℕ) : ℕ :=
  layout.buckets+levels*v

def CoverTransportLayout.Fits (layout : CoverTransportLayout) (n levels : ℕ) : Prop :=
  layout.buckets+levels*n ≤ layout.owners ∧ layout.owners+n ≤ layout.taken ∧
    layout.taken+levels ≤ layout.residue ∧ layout.residue+levels ≤ layout.trees

theorem CoverTransportLayout.bucket_end {n levels : ℕ} {layout : CoverTransportLayout}
    (hFit : layout.Fits n levels) (v : Fin n) :
    layout.bucket levels v.val+levels ≤ layout.owners := by
  calc
    _ = layout.buckets+levels*(v.val+1) := by simp [CoverTransportLayout.bucket,Nat.mul_succ,Nat.add_assoc]
    _ ≤ layout.buckets+levels*n := Nat.add_le_add_left (Nat.mul_le_mul_left _ v.isLt) _
    _ ≤ _ := hFit.1

theorem CoverTransportLayout.bucket_separate (layout : CoverTransportLayout)
    {n levels : ℕ} {u v : Fin n} (hne : u≠v) :
    layout.bucket levels u.val+levels ≤ layout.bucket levels v.val ∨
      layout.bucket levels v.val+levels ≤ layout.bucket levels u.val := by
  have hNat : u.val ≠ v.val := fun h => hne (Fin.ext h)
  have hSep {a b : ℕ} (hab : a<b) : layout.bucket levels a+levels ≤ layout.bucket levels b := by
    unfold CoverTransportLayout.bucket
    rw [Nat.add_assoc,← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hab) _
  rcases lt_or_gt_of_ne hNat with h | h
  · exact Or.inl (hSep h)
  · exact Or.inr (hSep h)

/-- A ghost sweep state matches the live machine directories by their
bags. The workspace includes two scratch directories ready for the next row. -/
structure FlowBucketsAt {n k h : ℕ} (layout : CoverTransportLayout) (mem : ℕ → ℕ)
    (heap : ℕ) (s : Transport.State n k h) : Prop where
  bucket : ∀ v : Fin n, ∃ slots : List (Option (TokenBlockRef k)),
    slots.length = h+1 ∧ TokenSlotsAt mem layout.trees heap (layout.bucket (h+1) v.val) 0 slots ∧
      tokenSlotContents slots = (s.atVertex v).contents
  taken : ∀ a, layout.taken ≤ a → a < layout.taken+(h+1) → mem a = 0
  residue : ∀ a, layout.residue ≤ a → a < layout.residue+(h+1) → mem a = 0

private theorem emptyTokenSlots_read {k src d base past level : ℕ} {mem : ℕ → ℕ}
    (hSlots : TokenSlotsAt (k := k) mem base past src level (List.replicate d none)) :
    ∀ a, src ≤ a → a < src+d → mem a = 0 := by
  induction d generalizing src level with
  | zero => omega
  | succ d ih =>
    obtain ⟨hHead,hTail⟩ := hSlots
    intro a ha hb
    by_cases he : a=src
    · simpa only [he] using hHead
    · exact ih hTail a (by omega) (by omega)

private theorem TokenSlotsAt.abstract_of_length {k base past addr levels : ℕ} {mem : ℕ → ℕ}
    {slots : List (Option (TokenBlockRef k))} (hSlots : TokenSlotsAt mem base past addr 0 slots)
    (hLen : slots.length=levels) :
    ∃ model : Slots (Fin k) levels, model.contents = tokenSlotContents slots := by
  subst levels
  exact hSlots.abstract

private def updateBuckets {n k h : ℕ} (s : Transport.State n k h) (u v : Fin n)
    (a b : Slots (Fin k) (h+1)) : Transport.State n k h :=
  {s with buckets := (s.buckets.set u.val a).set v.val b}

private theorem updateBuckets_at {n k h : ℕ} (s : Transport.State n k h) (u v w : Fin n)
    (a b : Slots (Fin k) (h+1)) :
    (updateBuckets s u v a b).atVertex w =
      if w=v then b else if w=u then a else s.atVertex w := by
  change ((s.buckets.set u.val a).set v.val b)[w.val] = _
  by_cases hv : w=v
  · subst w
    simp
  · have hval : w.val ≠ v.val := fun e => hv (Fin.ext e)
    by_cases hu : w=u
    · subst w
      simp only [ite_eq_right hv,eq_self,ite_true,Vector.getElem_set_ne _ _ hval.symm,Vector.getElem_set_self]
    · have huval : w.val ≠ u.val := fun e => hu (Fin.ext e)
      simp only [ite_eq_right hv,ite_eq_right hu,Vector.getElem_set_ne _ _ hval.symm,
        Vector.getElem_set_ne _ _ huval.symm]
      rfl

set_option maxHeartbeats 750000 in
/-- Interpret one native quota transfer as an exact step of the same
mathematical flow sweep, without restricting which identifiers it moves. -/
theorem FlowBucketsAt.transfer {w n k h heap q pos : ℕ} {layout : CoverTransportLayout}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} {s : Transport.State n k h}
    {R : Fin n → Fin n → Prop} {u v : Fin n}
    {sliceProc splitProc mergeProc moveProc insertProc joinProc : ℕ}
    (hLayout : FlowBucketsAt layout mem heap s) (hFit : layout.Fits n (h+1))
    (hSlice : host.procs[sliceProc]? = some (sliceTokenDirectory splitProc))
    (hSplit : host.procs[splitProc]? = some splitTokenBlockProcedure)
    (hMerge : host.procs[mergeProc]? = some (mergeTokenDirectories moveProc))
    (hMove : host.procs[moveProc]? = some (moveTokenBlock insertProc))
    (hInsert : host.procs[insertProc]? = some (insertTokenBlock insertProc joinProc))
    (hJoin : host.procs[joinProc]? = some joinTokenRoots)
    (hCorrect : s.Correct R) (hUV : u≠v) (hEdge : R u v)
    (hCap : k < 2^(h+1)) (hWord : 2^(h+1) < 2^w)
    (hQuota : q ≤ (s.atVertex u).contents.card)
    (hBase : layout.trees ≤ heap) (hHeap : 0 < heap) (hRoom : heap+4*(h+1)^2 < 2^w) :
    ∃ (after : State) (next work : ℕ) (t : Transport.State n k h) (moved : Multiset (Fin k)),
      Runs w host bits (transferTokenQuota sliceProc mergeProc)
        (startState [layout.bucket (h+1) u.val,layout.bucket (h+1) v.val,layout.taken,layout.residue,
          h+1,heap,q] mem pos) (.returned next) after work ∧
      FlowBucketsAt layout after.mem next t ∧ Transport.State.ExactTransfer s t u v moved ∧
      moved.card = q ∧ t.Correct R ∧ heap ≤ next ∧ next ≤ heap+4*(h+1)^2 ∧
      (∀ a, a < layout.buckets → after.mem a = mem a) ∧
      (∀ a, layout.owners ≤ a → a < layout.taken → after.mem a = mem a) ∧
      (∀ a, next ≤ a → after.mem a = mem a) ∧
      after.pos = pos ∧ work ≤ 72*(h+1)^2+154*(h+1)+42 := by
  let levels := h+1
  let src := layout.bucket levels u.val
  let dst := layout.bucket levels v.val
  obtain ⟨a,hA,hSrc,hSrcBag⟩ := hLayout.bucket u
  obtain ⟨b,hB,hDst,hDstBag⟩ := hLayout.bucket v
  have hEndS : src+levels ≤ layout.owners := layout.bucket_end hFit u
  have hEndD : dst+levels ≤ layout.owners := layout.bucket_end hFit v
  have hOwners : layout.owners+n ≤ layout.taken := hFit.2.1
  have hTake : layout.taken+levels ≤ layout.residue := hFit.2.2.1
  have hLeft : layout.residue+levels ≤ layout.trees := hFit.2.2.2
  have hCapacity : (tokenSlotContents a).card+(tokenSlotContents b).card < 2^a.length := by
    rw [hA,hSrcBag,hDstBag]
    exact (hCorrect.pair_mass_le hUV).trans_lt hCap
  obtain ⟨after,next,work,outA,outB,moved,hRun,hAAt,hALen,hBAt,hBLen,hEmptyT,hEmptyR,hCount,
    hSource,hTarget,hGrow,hBound,hMem,hPos,hWork⟩ :=
    transferTokenQuota_runs (src := src) (dest := dst) (taken := layout.taken)
      (residue := layout.residue) (host := host) (bits := bits) (pos := pos) a b
      hSlice hSplit hMerge hMove hInsert hJoin hSrc hDst (hB.trans hA.symm)
      (by rw [hA]; exact layout.bucket_separate hUV)
      (by rw [hA]; omega) (by rw [hA]; omega) (by simpa only [hA] using hTake)
      (by simpa only [hA] using hLeft) hBase hHeap (by simpa only [hA] using hRoom)
      (by simpa only [hA] using hWord) (by simpa only [hSrcBag] using hQuota)
      hCapacity (by simpa only [hA] using hLayout.taken) (by simpa only [hA] using hLayout.residue)
  obtain ⟨mA,hmA⟩ := hAAt.abstract_of_length (hALen.trans hA)
  obtain ⟨mB,hmB⟩ := hBAt.abstract_of_length (hBLen.trans hA)
  let t := updateBuckets s u v mA mB
  have hNewSrc : (t.atVertex u).contents = tokenSlotContents outA := by
    simpa only [t,updateBuckets_at,ite_eq_right hUV,eq_self,ite_true] using hmA
  have hNewDst : (t.atVertex v).contents = tokenSlotContents outB := by
    simpa only [t,updateBuckets_at,eq_self,ite_true] using hmB
  have hOthers (x : Fin n) (hxu : x≠u) (hxv : x≠v) : t.atVertex x = s.atVertex x := by
    simp [t,updateBuckets_at,hxu,hxv]
  have hExact : Transport.State.ExactTransfer s t u v moved :=
    ⟨by rw [hNewSrc,hSource,hSrcBag],by rw [hNewDst,hTarget,hDstBag],
      fun x hxu hxv => congrArg Slots.contents (hOthers x hxu hxv),fun _ => rfl⟩
  rw [hA] at hMem hBound hEmptyT hEmptyR hWork hRun
  have hHigher (a : ℕ) (ha : layout.trees ≤ a) (hb : a < heap) : after.mem a = mem a :=
    hMem a (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl hb)
  have hOut : FlowBucketsAt layout after.mem next t := by
    refine ⟨?_,emptyTokenSlots_read hEmptyT,emptyTokenSlots_read hEmptyR⟩
    intro x
    by_cases hxu : x=u
    · subst x
      exact ⟨outA,hALen.trans hA,hAAt,hNewSrc.symm⟩
    · by_cases hxv : x=v
      · subst x
        exact ⟨outB,hBLen.trans hA,hBAt,hNewDst.symm⟩
      · obtain ⟨slots,hLen,hSlots,hBag⟩ := hLayout.bucket x
        have hOtherEnd : layout.bucket levels x.val+levels ≤ layout.owners := layout.bucket_end hFit x
        have hSep₁ := layout.bucket_separate (levels := levels) hxu
        have hSep₂ := layout.bucket_separate (levels := levels) hxv
        refine ⟨slots,hLen,hSlots.frame hGrow ?_ hHigher,?_⟩
        · intro j hj hk
          rw [hLen] at hk
          change layout.bucket levels x.val ≤ j at hj
          change j < layout.bucket levels x.val+levels at hk
          exact hMem j (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        · rw [hOthers x hxu hxv]
          exact hBag
  refine ⟨after,next,work,t,moved,hRun,hOut,hExact,hCount,hCorrect.exactTransfer hUV hEdge hExact,
    hGrow,hBound,?_,?_,?_,hPos,hWork⟩
  · intro x hx
    have hs : layout.buckets ≤ src := Nat.le_add_right _ _
    have hd : layout.buckets ≤ dst := Nat.le_add_right _ _
    exact hMem x (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  · intro x hx hxt
    exact hMem x (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl hxt) (Or.inl (by omega)) (Or.inl (by omega))
  · intro x hx
    exact hMem x (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr hx)

end GreedyShortcuts.ChainCoverFlow.SparseInput
