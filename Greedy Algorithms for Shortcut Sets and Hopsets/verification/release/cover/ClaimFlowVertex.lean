import FlowBucketsAt
import PickDirectoryToken

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

/-- The owner table encodes precisely the vertices in the sweep histories.
Zero identifies an unclaimed vertex, and positive words identify a path. -/
structure FlowOwnersAt {n k h : ℕ} (layout : CoverTransportLayout) (mem : ℕ → ℕ)
    (s : Transport.State n k h) : Prop where
  range : ∀ v : Fin n, mem (layout.owners+v.val) ≤ k
  history : ∀ (v : Fin n) (i : Fin k), mem (layout.owners+v.val) = i.val+1 ↔ v∈s.history i

theorem FlowOwnersAt.frame {n k h : ℕ} {layout : CoverTransportLayout} {mem mem' : ℕ → ℕ}
    {s t : Transport.State n k h} (h : FlowOwnersAt layout mem s)
    (hMem : ∀ v : Fin n, mem' (layout.owners+v.val) = mem (layout.owners+v.val))
    (hHistory : ∀ i, t.history i = s.history i) : FlowOwnersAt layout mem' t := by
  exact ⟨fun v => (hMem v).symm ▸ h.range v,fun v i => by rw [hMem,hHistory]; exact h.history v i⟩

def claimFlowVertex (directoryProc : ℕ) : Stmt :=
  .call 3 directoryProc [.reg 0,.reg 1,.const 0] ;;
  .store (.reg 2) (.reg 3) ;;
  .ret (.const 0)

def claimFlowArgs (layout : CoverTransportLayout) (levels u : ℕ) : List ℕ :=
  [layout.bucket levels u,levels,layout.owners+u]

private def withOwner {n k h : ℕ} (s : Transport.State n k h) (u : Fin n)
    (i : Fin k) : Transport.State n k h :=
  {s with histories := s.histories.set i.val (u::s.history i)}

private theorem withOwner_history {n k h : ℕ} (s : Transport.State n k h) (u : Fin n)
    (i j : Fin k) :
    (withOwner s u i).history j = if j=i then u::s.history i else s.history j := by
  change (s.histories.set i.val _)[j.val] = _
  by_cases he : j=i
  · subst j
    simp
  · have hne : i.val ≠ j.val := fun eq => he (Fin.ext eq.symm)
    rw [Vector.getElem_set_ne _ _ hne,ite_eq_right he]
    rfl

set_option maxHeartbeats 750000 in
theorem claimFlowVertex_runs {n k h w heap pos directoryProc pickProc : ℕ} {R : Fin n → Fin n → Prop}
    {host : Program} {bits : ℕ → Bool} {layout : CoverTransportLayout}
    {u : Fin n} {mem : ℕ → ℕ} {s : Transport.State n k h}
    (hDirectory : host.procs[directoryProc]? = some (pickDirectoryToken pickProc))
    (hPick : host.procs[pickProc]? = some pickTokenRoot)
    (hLayout : layout.Fits n (h+1)) (hCap : k < 2^(h+1)) (hWord : 2^(h+1) < 2^w)
    (hSlots : FlowBucketsAt layout mem heap s) (hOwn : FlowOwnersAt layout mem s)
    (hCorrect : s.Correct R) (hFresh : ∀ i, u∉s.history i)
    (hBase : layout.trees ≤ heap) (hFit : heap < 2^w) :
    ∃ (after : State) (work : ℕ) (t : Transport.State n k h),
      Runs w host bits (claimFlowVertex directoryProc) (startState (claimFlowArgs layout (h+1) u.val) mem pos)
        (.returned 0) after work ∧
      FlowBucketsAt layout after.mem heap t ∧ FlowOwnersAt layout after.mem t ∧
      Transport.State.ClaimResult R u s t ∧
      (∀ a, a ≠ layout.owners+u.val → after.mem a = mem a) ∧
      after.pos = pos ∧ work ≤ 34*(h+1)+30 := by
  let st := startState (claimFlowArgs layout (h+1) u.val) mem pos
  let owner := layout.owners+u.val
  have hOwners : layout.owners+n ≤ layout.taken := hLayout.2.1
  have hTake : layout.taken+(h+1) ≤ layout.residue := hLayout.2.2.1
  have hLeft : layout.residue+(h+1) ≤ layout.trees := hLayout.2.2.2
  have huv := u.isLt
  have hOwner : owner < 2^w := by dsimp only [owner]; omega
  have hLevel : h+1 < 2^w := Nat.lt_two_pow_self.trans hWord
  have hOne : 1 < 2^w := by have hTwo : 2^h*2 = 2^(h+1) := (pow_succ _ _).symm; omega
  obtain ⟨slots,hLen,hBucket,hBag⟩ := hSlots.bucket u
  obtain ⟨picked,work,chosen,hRun,hChosen,hReadMem,hReadPos,hWork⟩ :=
    pickDirectoryToken_runs (bits := bits) (pos := pos) slots hPick hBucket
      (by rw [hLen]; have := layout.bucket_end hLayout u; omega)
      (by rwa [hLen]) (hCap.trans hWord) hOne
  let t := match chosen with | none => s | some i => withOwner s u i
  have hClaim : Transport.State.ClaimResult R u s t := by
    cases hc : chosen with
    | none =>
      have hz : tokenSlotContents slots = 0 := by simpa only [hc] using hChosen
      simpa only [t,hc] using Transport.State.noClaim hCorrect u (hBag.symm.trans hz) hFresh
    | some i =>
      apply Transport.State.claimToken hCorrect (token := i) (v := u)
      · rw [← hBag]
        simpa only [hc] using hChosen
      · exact hFresh
      · intro v
        simp only [t,hc]
        rfl
      · simpa only [t,hc] using withOwner_history s u i
  let word := tokenOwnerWord chosen
  have hRange : word ≤ k := by
    cases chosen with
    | none => exact Nat.zero_le _
    | some i => exact i.isLt
  let called := {picked with regs := Function.update st.regs 3 word}
  let after := {called with mem := Function.update called.mem owner word}
  have hMem : after.mem = Function.update mem owner word := by simp [after,called,hReadMem]
  have hKeep (a : ℕ) (ha : a ≠ owner) : after.mem a = mem a := by rw [hMem,Function.update_of_ne ha]
  have hApply : Runs w host bits (.call 3 directoryProc [.reg 0,.reg 1,.const 0]) st .normal called
      (work+4) := by
    refine runs_call_iff.mpr ⟨[layout.bucket (h+1) u.val,h+1,0],_,.returned word,picked,work,?_,
      hDirectory,?_,rfl,rfl,by simp [argsSize,Expr.size]; omega⟩
    · simp [st,startState,claimFlowArgs,evalArgs,Expr.eval]
    · rw [hLen] at hRun
      exact hRun
  have hStore : Runs w host bits (.store (.reg 2) (.reg 3)) called .normal after 3 :=
    ⟨1,by simp [exec,Expr.eval,Expr.size,after,called,st,claimFlowArgs,startState,owner]⟩
  have hRet : Runs w host bits (.ret (.const 0)) after (.returned 0) after 2 :=
    runs_ret_iff.mpr ⟨0,by simp [Expr.eval],rfl,rfl,rfl⟩
  have hSave : Runs w host bits (.store (.reg 2) (.reg 3) ;; .ret (.const 0)) called
      (.returned 0) after 6 := runs_seq_iff.mpr (Or.inr ⟨after,3,2,hStore,hRet,rfl⟩)
  refine ⟨after,work+11,t,runs_seq_iff.mpr (Or.inr ⟨called,work+4,6,hApply,hSave,by omega⟩),
    ?_,?_,hClaim,hKeep,hReadPos,by omega⟩
  · refine ⟨?_,fun a ha hb => (hKeep a (by dsimp only [owner]; omega)).trans (hSlots.taken a ha hb),
      fun a ha hb => (hKeep a (by dsimp only [owner]; omega)).trans (hSlots.residue a ha hb)⟩
    intro v
    obtain ⟨vs,hV,hAt,hValue⟩ := hSlots.bucket v
    have he := layout.bucket_end hLayout v
    refine ⟨vs,hV,hAt.frame le_rfl ?_ ?_,hValue.trans (hClaim.buckets v).symm⟩
    · intro a ha hb
      rw [hV] at hb
      exact hKeep a (by dsimp only [owner]; omega)
    · intro a ha _
      exact hKeep a (by dsimp only [owner]; omega)
  · constructor
    · intro v
      by_cases he : v=u
      · subst v
        simpa [hMem,owner] using hRange
      · have hn : layout.owners+v.val ≠ owner := by
          intro heq
          exact he (Fin.ext (by dsimp only [owner] at heq; omega))
        rw [hKeep _ hn]
        exact hOwn.range v
    · intro v i
      by_cases he : v=u
      · subst v
        rw [hMem]
        change Function.update mem owner word owner = i.val+1 ↔ u∈t.history i
        rw [Function.update_self]
        cases hc : chosen with
        | none => simp [word,t,hc,tokenOwnerWord,hFresh]
        | some j =>
          by_cases hi : i=j
          · subst j
            simp [word,t,hc,tokenOwnerWord,withOwner_history]
          · have hn : j.val ≠ i.val := fun eq => hi (Fin.ext eq.symm)
            simp [word,t,hc,tokenOwnerWord,withOwner_history,hi,hn,hFresh]
      · have hn : layout.owners+v.val ≠ owner := by
          intro heq
          exact he (Fin.ext (by dsimp only [owner] at heq; omega))
        rw [hKeep _ hn,hClaim.others i v he]
        exact hOwn.history v i

end GreedyShortcuts.ChainCoverFlow.SparseInput
