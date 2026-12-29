import MaterializeAndSortDag

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM MinCostFlow.Spanner

private def recordTopologicalRank : Stmt :=
  .assign 4 (.load (.reg 0)) ;;
  .store (.bin .add (.reg 18) (.reg 4)) (.reg 1) ;;
  .assign 0 (.bin .add (.reg 0) (.const 1)) ;;
  .assign 1 (.bin .add (.reg 1) (.const 1)) ;;
  .assign 2 (.bin .sub (.reg 2) (.const 1))

private def scanTopologicalRanks : Stmt := .loop (.reg 2) recordTopologicalRank

private theorem recordTopologicalRank_runs {w n cursor index remaining table : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : WordRAM.State} (v : Fin n)
    (hCap : 16 ≤ 2^w) (hCursor : cursor+1 ≤ table) (hTable : table+n < 2^w)
    (hCount : remaining < 2^w) (hIndex : index+1 < 2^w)
    (h0 : st.regs 0 = cursor) (h1 : st.regs 1 = index) (h2 : st.regs 2 = remaining+1)
    (h18 : st.regs 18 = table) (hRead : st.mem cursor = v.val) :
    ∃ after, Runs w host bits recordTopologicalRank st .normal after 24 ∧
      after.mem = Function.update st.mem (table+v.val) index ∧
      after.regs 0 = cursor+1 ∧ after.regs 1 = index+1 ∧ after.regs 2 = remaining ∧
      (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → after.regs i = st.regs i) := by
  have hOne : 1 < 2^w := by omega
  have hCursorFit : cursor+1 < 2^w := by omega
  have hAddr : table+v.val < 2^w := by have := v.isLt; omega
  let loaded := Function.update st.regs 4 v.val
  let advanced := Function.update (Function.update loaded 0 (cursor+1)) 1 (index+1)
  let written := Function.update st.mem (table+v.val) index
  let after := {st with regs := Function.update advanced 2 remaining, mem := written}
  refine ⟨after,?_,rfl,by simp [after,advanced],by simp [after,advanced],by simp [after],?_⟩
  · refine ⟨5,?_⟩
    simp [recordTopologicalRank,exec,Expr.eval,Expr.size,BinOp.eval,after,written,advanced,loaded,
      hOne,hCursorFit,hIndex,hCount,hAddr,h0,h1,h2,h18,hRead]
  · intro i hi0 hi1 hi2 hi4
    simp [after,advanced,loaded,hi0,hi1,hi2,hi4]

private theorem scanTopologicalRanks_runs {w n cursor index table : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : WordRAM.State} (order : List (Fin n))
    (hNodup : order.Nodup) (hCap : 16 ≤ 2^w) (hCursor : cursor+order.length ≤ table)
    (hTable : table+n < 2^w) (hIndex : index+order.length < 2^w)
    (h0 : st.regs 0 = cursor) (h1 : st.regs 1 = index) (h2 : st.regs 2 = order.length)
    (h18 : st.regs 18 = table) (hTape : ListAt st.mem cursor (order.map Fin.val)) :
    ∃ after, Runs w host bits scanTopologicalRanks st .normal after (26*order.length+2) ∧
      (∀ v ∈ order, after.mem (table+v.val) = index+order.idxOf v) ∧
      (∀ a, (∀ v ∈ order, a ≠ table+v.val) → after.mem a = st.mem a) ∧
      (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → after.regs i = st.regs i) := by
  induction order generalizing st cursor index with
  | nil =>
    refine ⟨st,?_,by simp,fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,h2],rfl,rfl,rfl⟩)
  | cons v rest ih =>
    have ⟨hFresh,hRest⟩ := List.nodup_cons.mp hNodup
    change ListAt st.mem cursor (v.val::rest.map Fin.val) at hTape
    obtain ⟨hRead,hTail⟩ := listAt_cons.mp hTape
    simp only [List.length_cons] at hCursor hIndex h2
    obtain ⟨mid,hStep,hMem,hMid0,hMid1,hMid2,hMidKeep⟩ :=
      recordTopologicalRank_runs (host := host) (bits := bits) v hCap (by omega) hTable (by omega)
        (by omega) h0 h1 h2 h18 hRead
    have hMidTape : ListAt mid.mem (cursor+1) (rest.map Fin.val) := by
      intro i hi
      simp only [List.length_map] at hi
      rw [hMem,Function.update_of_ne (by omega)]
      exact hTail i (by simpa using hi)
    obtain ⟨after,hAfter,hValues,hFrame,hAfterKeep⟩ :=
      ih hRest (by omega) (by omega) hMid0 hMid1 hMid2
        ((hMidKeep 18 (by decide) (by decide) (by decide) (by decide)).trans h18) hMidTape
    refine ⟨after,?_,?_,?_,?_⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨rest.length+1,mid,24,26*rest.length+2,
        by simp [Expr.eval,h2],by simp,hStep,hAfter,by simp [Expr.size]; omega⟩))
    · intro u hu
      rcases List.mem_cons.mp hu with hEqual | hIn
      · subst u
        have hDistinct (a : Fin n) (ha : a ∈ rest) : table+v.val ≠ table+a.val := by
          intro hEq
          have hValue : v.val = a.val := by omega
          exact hFresh ((Fin.ext hValue).symm ▸ ha)
        rw [hFrame _ hDistinct,hMem]
        simp
      · have hNe : v ≠ u := fun he => hFresh (he.symm ▸ hIn)
        rw [List.idxOf_cons_ne rest hNe,hValues u hIn]
        omega
    · intro a ha
      rw [hFrame a (fun x hx => ha x (List.mem_cons_of_mem _ hx)),hMem,
        Function.update_of_ne (ha v List.mem_cons_self)]
    · intro i hi0 hi1 hi2 hi4
      exact (hAfterKeep i hi0 hi1 hi2 hi4).trans (hMidKeep i hi0 hi1 hi2 hi4)

private def initializeRankTable : Stmt :=
  .assign 0 (.reg 14) ;;
  .assign 1 (.const 0) ;;
  .assign 2 (.reg 15) ;;
  .assign 18 (.bin .add (.reg 14) (.reg 15))

/-- Invert the actual output permutation using one further linear scan. -/
def indexTopologicalOrder : Stmt := initializeRankTable ;; scanTopologicalRanks

theorem indexTopologicalOrder_runs {w n output : ℕ} {host : Program} {bits : ℕ → Bool} {st : WordRAM.State}
    (order : List (Fin n)) (hNodup : order.Nodup) (hLen : order.length = n) (hFull : ∀ v, v ∈ order)
    (hCap : 16 ≤ 2^w) (hFit : output+2*n < 2^w) (h14 : st.regs 14 = output) (h15 : st.regs 15 = n)
    (hTape : ListAt st.mem output (order.map Fin.val)) :
    ∃ after, Runs w host bits indexTopologicalOrder st .normal after (26*n+16) ∧
      (∀ v : Fin n, after.mem (output+n+v.val) = order.idxOf v) ∧ after.regs 18 = output+n ∧
      (∀ a, a < output+n ∨ output+2*n ≤ a → after.mem a = st.mem a) ∧
      (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 18 → after.regs i = st.regs i) := by
  have hZero : 0 < 2^w := by omega
  have hStartFit : output+n < 2^w := by omega
  let args := Function.update (Function.update (Function.update st.regs 0 output) 1 0) 2 n
  let start := {st with regs := Function.update args 18 (output+n)}
  have hInit : Runs w host bits initializeRankTable st .normal start 13 := by
    refine ⟨4,?_⟩
    simp [initializeRankTable,exec,Expr.eval,Expr.size,BinOp.eval,start,args,h14,h15,hZero,hStartFit]
  obtain ⟨after,hRun,hValues,hFrame,hKeep⟩ :=
    scanTopologicalRanks_runs (st := start) (host := host) (bits := bits) (cursor := output)
      (table := output+n) (index := 0) order hNodup hCap
      (by omega) (by omega) (by omega) (by simp [start,args]) (by simp [start,args]) (by simp [start,args,hLen])
      (by simp [start]) hTape
  refine ⟨after,?_,fun v => by simpa using hValues v (hFull v),?_,?_,?_⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨start,13,26*order.length+2,hInit,hRun,by omega⟩)
  · exact (hKeep 18 (by decide) (by decide) (by decide) (by decide)).trans (by simp [start])
  · intro a ha
    exact hFrame a (fun v _ => by have := v.isLt; omega)
  · intro i hi0 hi1 hi2 hi4 hi18
    exact (hKeep i hi0 hi1 hi2 hi4).trans (by simp [start,args,hi0,hi1,hi2,hi18])

end GreedyShortcuts.ChainCoverFlow.SparseInput
