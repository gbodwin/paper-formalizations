import ScatterPositiveSplitRows
import SeedFlowBuckets

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM Transport
open scoped BigOperators

structure CoverSweepProcedures where
  claim : ℕ
  directory : ℕ
  pick : ℕ
  scatter : ℕ
  quota : TokenTransferProcedures

structure CoverSweepProcedures.Provided (p : CoverSweepProcedures) (host : Program) : Prop where
  claim : host.procs[p.claim]? = some (claimFlowVertex p.directory)
  directory : host.procs[p.directory]? = some (pickDirectoryToken p.pick)
  pick : host.procs[p.pick]? = some pickTokenRoot
  scatter : host.procs[p.scatter]? = some (scatterPositiveSplitProcedure p.quota.transfer)
  quota : p.quota.Provided host

private def sweepBucketAddress : Expr := .bin .add (.reg 3) (.bin .mul (.reg 2) (.reg 0))

private def sweepClaimArgs : List Expr := [.reg 12,.reg 2,.bin .add (.reg 4) (.reg 0)]

private def sweepScatterArgs : List Expr :=
  [.load (.bin .add (.reg 10) (.reg 0)),.reg 8,.reg 9,.reg 11,.const 0,.const 0,.const 0,
    .reg 3,.reg 2,.reg 12,.reg 5,.reg 6,.reg 7]

private def sweepFlowGuard : Expr := .bin .lt (.reg 0) (.reg 1)

private def sweepFlowVertex (p : CoverSweepProcedures) : Stmt :=
  .assign 12 sweepBucketAddress ;;
  .call 13 p.claim sweepClaimArgs ;;
  .call 7 p.scatter sweepScatterArgs ;;
  .assign 0 (.bin .add (.reg 0) (.const 1))

/-- Claim each supported split vertex, then transfer its outgoing amounts.
The loop visits split indices in their packed topological order. -/
def sweepFlowOwners (p : CoverSweepProcedures) : Stmt := .loop sweepFlowGuard (sweepFlowVertex p)

def sweepFlowArgs (tapes : CoverFlowTapes) (layout : CoverTransportLayout)
    (n levels heap : ℕ) : List ℕ :=
  [0,n,levels,layout.buckets,layout.owners,layout.taken,layout.residue,heap,
    tapes.fields,tapes.amounts,tapes.table.heads,tapes.table.links]

private structure SweepFlowRegisters (tapes : CoverFlowTapes) (layout : CoverTransportLayout)
    (n levels u heap : ℕ) (st : WordRAM.State) : Prop where
  vertex : st.regs 0 = u
  size : st.regs 1 = n
  levels_eq : st.regs 2 = levels
  buckets : st.regs 3 = layout.buckets
  owners : st.regs 4 = layout.owners
  taken : st.regs 5 = layout.taken
  residue : st.regs 6 = layout.residue
  heap_eq : st.regs 7 = heap
  fields : st.regs 8 = tapes.fields
  amounts : st.regs 9 = tapes.amounts
  heads : st.regs 10 = tapes.table.heads
  links : st.regs 11 = tapes.table.links

def sweepSplitVertexWork (levels : ℕ) : ℕ := 34*levels+84

private def remainingSplitRows {n k : ℕ} (P : Plan n k) (start : ℕ) : ℕ :=
  ∑ u : Fin n, if start ≤ u.val then P.outgoing[u.val].length else 0

private theorem remainingSplitRows_done {n k : ℕ} (P : Plan n k) :
    remainingSplitRows P n = 0 := by
  unfold remainingSplitRows
  exact Finset.sum_eq_zero (fun v _ => ite_eq_right (Nat.not_le_of_lt v.isLt))

private theorem remainingSplitRows_step {n k : ℕ} (P : Plan n k) (u : Fin n) :
    remainingSplitRows P u.val = remainingSplitRows P (u.val+1)+P.outgoing[u.val].length := by
  classical
  unfold remainingSplitRows
  calc
    _ = ∑ v : Fin n, ((if u.val+1 ≤ v.val then P.outgoing[v.val].length else 0) +
        (if v=u then P.outgoing[u.val].length else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v=u
      · subst v
        simp
      · have hne : v.val ≠ u.val := fun he => hv (Fin.ext he)
        have hle : u.val ≤ v.val ↔ u.val+1 ≤ v.val := by omega
        simp [hle,hv]
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem positiveSplitOutgoing_sum_le {n : ℕ} (rows : List (SplitAmountRow n)) :
    (∑ u : Fin n, (positiveSplitOutgoing u rows).length) ≤ rows.length := by
  classical
  induction rows with
  | nil => simp [positiveSplitOutgoing]
  | cons row rest ih =>
    have hLen (u : Fin n) : (positiveSplitOutgoing u (row::rest)).length =
        (positiveSplitOutgoing u rest).length + (if row.2 ≠ 0 ∧ u=row.1.arc.tail then 1 else 0) := by
      by_cases h : row.2 ≠ 0 ∧ u=row.1.arc.tail
      · have h' : row.2 ≠ 0 ∧ row.1.arc.tail=u := ⟨h.1,h.2.symm⟩
        simp only [positiveSplitOutgoing,List.filterMap_cons,ite_eq_left h',ite_eq_left h,List.length_cons]
      · have h' : ¬ (row.2 ≠ 0 ∧ row.1.arc.tail=u) := fun a => h ⟨a.1,a.2.symm⟩
        simp only [positiveSplitOutgoing,List.filterMap_cons,ite_eq_right h',ite_eq_right h,add_zero]
    simp only [hLen,Finset.sum_add_distrib,List.length_cons]
    by_cases h : row.2=0
    · have hz : (∑ u : Fin n, if row.2≠0 ∧ u=row.1.arc.tail then 1 else 0) = 0 := by simp [h]
      rw [hz,add_zero]
      exact ih.trans (Nat.le_succ _)
    · simpa [h] using Nat.add_le_add_right ih 1

set_option maxHeartbeats 1700000 in
private theorem sweepFlowVertex_runs {n k h w heap : ℕ} {P : Plan n k} {u : Fin n}
    {host : Program} {bits : ℕ → Bool} {st : WordRAM.State} {layout : CoverTransportLayout}
    {tapes : CoverFlowTapes} {procs : CoverSweepProcedures} {s : Transport.State n k h}
    (rows : List (SplitAmountRow n)) (hProcs : procs.Provided host) (hLayout : layout.Fits n (h+1))
    (hTapes : tapes.Fits n rows.length layout.buckets) (hTape : tapes.Holds st.mem rows)
    (hReg : SweepFlowRegisters tapes layout n (h+1) u.val heap st)
    (hSlots : FlowBucketsAt layout st.mem heap s) (hOwners : FlowOwnersAt layout st.mem s)
    (hInv : P.Invariant u.val s) (hOutgoing : P.outgoing[u.val] = positiveSplitOutgoing u rows)
    (hCap : k < 2^(h+1)) (hWord : 2^(h+1) < 2^w) (hSixteen : 16 ≤ 2^w)
    (hBase : layout.trees ≤ heap) (hHeap : 0 < heap)
    (hReserve : heap+4*(h+1)^2*(P.outgoing[u.val]).length < 2^w) :
    ∃ (after : WordRAM.State) (next work : ℕ) (t : Transport.State n k h),
      Runs w host bits (sweepFlowVertex procs) st .normal after work ∧
      SweepFlowRegisters tapes layout n (h+1) (u.val+1) next after ∧
      FlowBucketsAt layout after.mem next t ∧ FlowOwnersAt layout after.mem t ∧ P.Invariant (u.val+1) t ∧
      heap ≤ next ∧ next ≤ heap+4*(h+1)^2*(P.outgoing[u.val]).length ∧
      (∀ a, a < layout.buckets → after.mem a = st.mem a) ∧
      (∀ a, next ≤ a → after.mem a = st.mem a) ∧ after.pos = st.pos ∧
      work ≤ scatterSplitRowWork (h+1)*(P.outgoing[u.val]).length+sweepSplitVertexWork (h+1)-4 := by
  let L := h+1
  have hBucketEnd := layout.bucket_end hLayout u
  have hOwnEnd := hLayout.2.1
  have hTakeEnd := hLayout.2.2.1
  have hResidueEnd := hLayout.2.2.2
  have hBuckets := hLayout.1
  have hU := u.isLt
  have hHeapFit : heap < 2^w := by omega
  have hBucket : layout.buckets+L*u.val < 2^w := by
    change layout.buckets+L*u.val+L ≤ layout.owners at hBucketEnd
    omega
  have hMul : L*u.val < 2^w := by omega
  have hOwner : layout.owners+u.val < 2^w := by omega
  have hHeads : tapes.table.heads+u.val < 2^w := by have := hTapes.heads; omega
  have hU1 : u.val+1 < 2^w := by omega
  have hOne : 1 < 2^w := by omega
  let prepared := {st with regs := Function.update st.regs 12 (layout.bucket L u.val)}
  have hPrepare : Runs w host bits (.assign 12 sweepBucketAddress) st .normal prepared 6 :=
    runs_assign_iff.mpr ⟨_,by simp [sweepBucketAddress,CoverTransportLayout.bucket,Expr.eval,BinOp.eval,
      hReg.buckets,hReg.levels_eq,hReg.vertex,L,hMul,hBucket],rfl,rfl,rfl⟩
  obtain ⟨hFresh,hQuota,_⟩ := hInv.current P
  obtain ⟨claimed,claimWork,mid,hClaimRun,hClaimSlots,hClaimOwners,hClaim,hClaimFrame,hClaimPos,hClaimWork⟩ :=
    claimFlowVertex_runs (u := u) (bits := bits) (pos := st.pos) hProcs.directory hProcs.pick
      hLayout hCap hWord hSlots hOwners hInv.correct hFresh hBase hHeapFit
  let called := {claimed with regs := Function.update prepared.regs 13 0}
  have hClaimCall : Runs w host bits (.call 13 procs.claim sweepClaimArgs) prepared .normal called
      (claimWork+6) := by
    refine runs_call_iff.mpr ⟨_,_,.returned 0,claimed,claimWork,?_,hProcs.claim,hClaimRun,rfl,rfl,?_⟩
    · simp [sweepClaimArgs,claimFlowArgs,evalArgs,Expr.eval,BinOp.eval,prepared,hReg.levels_eq,
        hReg.owners,hReg.vertex,hOwner,L]
    · simp [sweepClaimArgs,argsSize,Expr.size]
      omega
  have hClaimLow (a : ℕ) (ha : a < layout.buckets) : claimed.mem a = st.mem a :=
    hClaimFrame a (by omega)
  have hClaimHigh (a : ℕ) (ha : heap ≤ a) : claimed.mem a = st.mem a :=
    hClaimFrame a (by omega)
  have hRead := hTape.frame hTapes hClaimLow
  have hEdges (q : Fin n × ℕ) (hq : q ∈ positiveSplitOutgoing u rows) : u≠q.1 ∧ P.edge u q.1 :=
    ⟨ne_of_lt (P.forward u q (hOutgoing.symm ▸ hq)),q.2,by cases q; exact hOutgoing.symm ▸ hq⟩
  have hMidQuota : weight (positiveSplitOutgoing u rows) ≤ (mid.atVertex u).contents.card := by
    rw [hClaim.buckets,← hOutgoing]
    exact hQuota
  obtain ⟨scattered,next,scatterWork,t,hScatterRun,hFinalSlots,hScatter,hNext,hNextBound,hScatterLow,
    hScatterOwners,hScatterHigh,hScatterPos,hScatterWork⟩ :=
    scatterPositiveSplitProcedure_runs (bits := bits) (pos := claimed.pos) (u := u)
      hProcs.quota hTapes hLayout hCap hWord hSixteen hRead hClaimSlots hClaim.correct hEdges hMidQuota
      hBase hHeap (by rw [← hOutgoing]; exact hReserve)
  let sent := {scattered with regs := Function.update called.regs 7 next}
  have hScatterCall : Runs w host bits (.call 7 procs.scatter sweepScatterArgs) called .normal sent
      (scatterWork+17) := by
    refine runs_call_iff.mpr ⟨_,_,.returned next,scattered,scatterWork,?_,hProcs.scatter,hScatterRun,rfl,rfl,?_⟩
    · simp [sweepScatterArgs,scatterSplitArgs,evalArgs,Expr.eval,BinOp.eval,called,prepared,
        hReg.vertex,hReg.levels_eq,hReg.buckets,hReg.taken,hReg.residue,hReg.heap_eq,hReg.fields,
        hReg.amounts,hReg.heads,hReg.links,hHeads,hRead.table.head u,L,show 0 < 2^w by omega]
    · simp [sweepScatterArgs,argsSize,Expr.size]
      omega
  let after := {sent with regs := Function.update sent.regs 0 (u.val+1)}
  have hAdvance : Runs w host bits (.assign 0 (.bin .add (.reg 0) (.const 1))) sent .normal after 4 :=
    runs_assign_iff.mpr ⟨_,by simp [Expr.eval,BinOp.eval,sent,called,prepared,hReg.vertex,hOne,hU1],rfl,rfl,rfl⟩
  have hSend : Runs w host bits (.call 7 procs.scatter sweepScatterArgs ;;
      .assign 0 (.bin .add (.reg 0) (.const 1))) called .normal after (scatterWork+22) :=
    runs_seq_iff.mpr (Or.inr ⟨sent,scatterWork+17,4,hScatterCall,hAdvance,by omega⟩)
  have hRegister : Runs w host bits (.call 13 procs.claim sweepClaimArgs ;;
      .call 7 procs.scatter sweepScatterArgs ;; .assign 0 (.bin .add (.reg 0) (.const 1)))
      prepared .normal after (claimWork+scatterWork+29) :=
    runs_seq_iff.mpr (Or.inr ⟨called,claimWork+6,scatterWork+22,hClaimCall,hSend,by omega⟩)
  have hRun : Runs w host bits (sweepFlowVertex procs) st .normal after (claimWork+scatterWork+36) :=
    runs_seq_iff.mpr (Or.inr ⟨prepared,6,claimWork+scatterWork+29,hPrepare,hRegister,by omega⟩)
  rw [← hOutgoing] at hScatter hNextBound hScatterWork
  refine ⟨after,next,claimWork+scatterWork+36,t,hRun,?_,hFinalSlots,?_,hInv.advance P hClaim hScatter,
    hNext,hNextBound,fun a ha => (hScatterLow a ha).trans (hClaimLow a ha),
    fun a ha => (hScatterHigh a ha).trans (hClaimHigh a (hNext.trans ha)),
    hScatterPos.trans hClaimPos,?_⟩
  · refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩ <;>
      simp [after,sent,called,prepared,hReg.size,hReg.levels_eq,hReg.buckets,hReg.owners,
        hReg.taken,hReg.residue,hReg.fields,hReg.amounts,hReg.heads,hReg.links]
  · exact hClaimOwners.frame (fun v => hScatterOwners _ (by omega) (by have := v.isLt; omega))
      hScatter.histories
  · unfold sweepSplitVertexWork
    omega

set_option maxHeartbeats 1200000 in
private theorem sweepFlowOwners_loop {n k h w : ℕ} {P : Plan n k} {host : Program} {bits : ℕ → Bool}
    {layout : CoverTransportLayout} {tapes : CoverFlowTapes} {procs : CoverSweepProcedures}
    (rows : List (SplitAmountRow n)) (hProcs : procs.Provided host) (hLayout : layout.Fits n (h+1))
    (hTapes : tapes.Fits n rows.length layout.buckets) (hCap : k < 2^(h+1))
    (hWord : 2^(h+1) < 2^w) (hSixteen : 16 ≤ 2^w)
    (hOutgoing : ∀ u : Fin n, P.outgoing[u.val] = positiveSplitOutgoing u rows)
    (steps : ℕ) {start heap : ℕ} {st : WordRAM.State} {s : Transport.State n k h} (hSteps : start+steps=n)
    (hTape : tapes.Holds st.mem rows) (hReg : SweepFlowRegisters tapes layout n (h+1) start heap st)
    (hSlots : FlowBucketsAt layout st.mem heap s) (hOwn : FlowOwnersAt layout st.mem s)
    (hInv : P.Invariant start s) (hBase : layout.trees ≤ heap) (hHeap : 0 < heap)
    (hReserve : heap+4*(h+1)^2*remainingSplitRows P start < 2^w) :
    ∃ (after : WordRAM.State) (next work : ℕ) (t : Transport.State n k h),
      Runs w host bits (sweepFlowOwners procs) st .normal after work ∧
      after.regs 7 = next ∧ FlowBucketsAt layout after.mem next t ∧
      FlowOwnersAt layout after.mem t ∧ P.Invariant n t ∧
      heap ≤ next ∧ next ≤ heap+4*(h+1)^2*remainingSplitRows P start ∧
      (∀ a, a < layout.buckets → after.mem a = st.mem a) ∧
      (∀ a, next ≤ a → after.mem a = st.mem a) ∧ after.pos = st.pos ∧
      work ≤ scatterSplitRowWork (h+1)*remainingSplitRows P start+sweepSplitVertexWork (h+1)*steps+4 := by
  induction steps generalizing start heap st s with
  | zero =>
    have he : start=n := by omega
    subst start
    refine ⟨st,heap,4,s,?_,hReg.heap_eq,hSlots,hOwn,hInv,le_rfl,by omega,fun _ _ => rfl,fun _ _ => rfl,rfl,by omega⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simp [sweepFlowGuard,Expr.eval,BinOp.eval,hReg.vertex,hReg.size],
      rfl,rfl,rfl⟩)
  | succ steps ih =>
    let u : Fin n := ⟨start,by omega⟩
    have hWidth : w≠0 := by rintro rfl; simp at hSixteen
    have hRows := remainingSplitRows_step P u
    change remainingSplitRows P start = remainingSplitRows P (start+1)+P.outgoing[u.val].length at hRows
    have hRoom : heap+4*(h+1)^2*P.outgoing[u.val].length < 2^w := by
      rw [hRows,Nat.mul_add] at hReserve
      omega
    obtain ⟨mid,next,c,t,hVisit,hMidReg,hMidSlots,hMidOwn,hMidInv,hNext,hBound,hBelow,hHigh,hPos,hWork⟩ :=
      sweepFlowVertex_runs (u := u) rows hProcs hLayout hTapes hTape hReg hSlots hOwn hInv
        (hOutgoing u) hCap hWord hSixteen hBase hHeap hRoom
    have hNextRoom : next+4*(h+1)^2*remainingSplitRows P (start+1) < 2^w := by
      rw [hRows,Nat.mul_add] at hReserve
      omega
    obtain ⟨after,finish,work,final,hRun,hHeapReg,hFinalSlots,hFinalOwn,hFinalInv,hGrow,hFinish,hKeep,hUnused,
      hEndPos,hCost⟩ :=
      ih (start := start+1) (by omega) (hTape.frame hTapes hBelow) hMidReg hMidSlots hMidOwn hMidInv
        (hBase.trans hNext) (hHeap.trans_le hNext) hNextRoom
    refine ⟨after,finish,c+work+4,final,?_,hHeapReg,hFinalSlots,hFinalOwn,hFinalInv,hNext.trans hGrow,?_,
      fun a ha => (hKeep a ha).trans (hBelow a ha),fun a ha => (hUnused a ha).trans (hHigh a (hGrow.trans ha)),
      hEndPos.trans hPos,?_⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨1,mid,c,work,
        by simp [sweepFlowGuard,Expr.eval,BinOp.eval,hReg.vertex,hReg.size,hWidth,show start<n by omega],
        by decide,hVisit,hRun,by simp [sweepFlowGuard,Expr.size]; omega⟩))
    · rw [hRows,Nat.mul_add]
      omega
    · rw [hRows,Nat.mul_add,Nat.mul_succ]
      unfold sweepSplitVertexWork at *
      omega

/-- Sweep one complete split-flow plan with a charge per vertex and per
positive row. The final owner table represents the verified path histories. -/
theorem sweepFlowOwners_runs {n k h w heap pos : ℕ} {P : Plan n k} {host : Program} {bits : ℕ → Bool}
    {layout : CoverTransportLayout} {tapes : CoverFlowTapes} {procs : CoverSweepProcedures}
    {mem : ℕ → ℕ} {s : Transport.State n k h} (rows : List (SplitAmountRow n))
    (hProcs : procs.Provided host) (hLayout : layout.Fits n (h+1))
    (hTapes : tapes.Fits n rows.length layout.buckets) (hCap : k < 2^(h+1))
    (hWord : 2^(h+1) < 2^w) (hSixteen : 16 ≤ 2^w)
    (hOutgoing : ∀ u : Fin n, P.outgoing[u.val] = positiveSplitOutgoing u rows)
    (hTape : tapes.Holds mem rows) (hSlots : FlowBucketsAt layout mem heap s)
    (hOwn : FlowOwnersAt layout mem s) (hInv : P.Invariant 0 s)
    (hBase : layout.trees ≤ heap) (hHeap : 0 < heap)
    (hReserve : heap+4*(h+1)^2*rows.length < 2^w) :
    ∃ (after : WordRAM.State) (next work : ℕ) (t : Transport.State n k h),
      Runs w host bits (sweepFlowOwners procs) (startState (sweepFlowArgs tapes layout n (h+1) heap) mem pos)
        .normal after work ∧ after.regs 7 = next ∧
      FlowOwnersAt layout after.mem t ∧ P.Invariant n t ∧
      heap ≤ next ∧ next ≤ heap+4*(h+1)^2*rows.length ∧
      (∀ a, a < layout.buckets → after.mem a = mem a) ∧
      (∀ a, next ≤ a → after.mem a = mem a) ∧ after.pos = pos ∧
      work ≤ scatterSplitRowWork (h+1)*rows.length+sweepSplitVertexWork (h+1)*n+4 := by
  have hCount : remainingSplitRows P 0 ≤ rows.length := by
    simpa only [remainingSplitRows,Nat.zero_le,ite_true,hOutgoing] using positiveSplitOutgoing_sum_le rows
  have hCharge := Nat.mul_le_mul_left (4*(h+1)^2) hCount
  obtain ⟨after,next,work,t,hRun,hReg,_,hFinalOwn,hFinalInv,hNext,hBound,hLow,hHigh,hPos,hWork⟩ :=
    sweepFlowOwners_loop (bits := bits) rows hProcs hLayout hTapes hCap hWord hSixteen hOutgoing n
      (start := 0) (heap := heap) (st := startState (sweepFlowArgs tapes layout n (h+1) heap) mem pos) (by simp)
      hTape ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ hSlots hOwn hInv hBase hHeap (by omega)
  have hWorkCharge := Nat.mul_le_mul_left (scatterSplitRowWork (h+1)) hCount
  exact ⟨after,next,work,t,hRun,hReg,hFinalOwn,hFinalInv,hNext,by omega,hLow,hHigh,hPos,by omega⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
