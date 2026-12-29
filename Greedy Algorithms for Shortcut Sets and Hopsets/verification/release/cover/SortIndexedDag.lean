import RunTopologicalWorklist

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM MinCostFlow.Spanner MinCostFlow.DynSpanner.Program Topological
open DirectedPaths CanonicalSegments

private theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last,List.range_succ,List.map_append,List.map_map]
    change (List.finRange n).map Fin.val++[n] = List.range n++[n]
    rw [ih]

private theorem initial_ready_matches {n : ℕ} (edges : List (Fin n × Fin n)) :
    initialReadyWords (fun v => topoDegree v (topologicalPairs edges)) n =
      worklistStackWords (initialWorklist edges).ready := by
  have hPred : ((fun v => topoDegree v (topologicalPairs edges) == 0) ∘ (Fin.val : Fin n → ℕ)) =
      (fun v : Fin n => (initialWorklist edges).degree[v.val] == 0) := by
    funext v
    simp [initial_degree_eq_topologicalTape]
  unfold initialReadyWords worklistStackWords
  rw [← finRange_values n,← List.map_reverse,List.filter_map,List.filter_reverse,hPred,initialWorklist_ready]

/-- Initialize and execute the topological worklist on the indexed edge tape. -/
def sortIndexedEdges (zeroBase : ℕ) : Stmt :=
  prepareTopologicalWorklist zeroBase ;; runTopologicalWorklist

theorem sortIndexedEdges_runs {w n zeroBase : ℕ} {layout : TopologicalLayout}
    {host : Program} {bits : ℕ → Bool} {machine : WordRAM.State}
    (rows : List (ℕ × ℕ)) (edges : List (Fin n × Fin n))
    (hEdges : rows.reverse = topologicalPairs edges)
    (hZero : host.HasAt zeroBase zeroRangeProcs)
    (hCap : 16 ≤ 2^w) (hFit : layout.Fits w n rows.length)
    (hTape : ListAt machine.mem layout.source (endpointWords rows))
    (hSize : machine.regs 10 = n) (hStack : machine.regs 12 = layout.stack)
    (hOut : machine.regs 14 = layout.output) (hCounter : machine.regs 15 = 0)
    (hSourceReg : machine.regs 16 = layout.source)
    (hArgs : layout.arrays.LoaderRegs machine layout.source rows.length 0) :
    let result := runWorklist edges n (initialWorklist edges)
    ∃ after work, Runs w host bits (sortIndexedEdges zeroBase) machine .normal after work ∧
      ListAt after.mem layout.output (worklistStackWords result.seen) ∧ after.regs 15 = result.seen.length ∧
      after.regs 14 = layout.output ∧ after.regs 16 = layout.source ∧ after.regs 3 = layout.arrays.heads ∧
      (∀ addr, addr < layout.arrays.heads ∨ layout.output+n ≤ addr → after.mem addr = machine.mem addr) ∧
      work ≤ 87*n+106*rows.length+50 := by
  have ⟨hHead,hDeg,hLink⟩ := hFit.arrays
  have hSource := hFit.source
  have hStackFit := hFit.stack
  have hOutput := hFit.output
  have hLimit := hFit.limit
  have hRows (e : ℕ × ℕ) (he : e ∈ rows) : e.1 < n ∧ e.2 < n := by
    have h := List.mem_reverse.mpr he
    rw [hEdges] at h
    obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp h
    exact ⟨a.isLt,b.isLt⟩
  obtain ⟨loaded,loadWork,hLoad,hArrays,hReady,hReadyPos,h3,h4,h5,hKeep,hLoadFrame,hLoadWork⟩ :=
    prepareTopologicalWorklist_runs (bits := bits) rows hZero hCap hSize hStack hArgs hFit.arrays
      hSource hTape hRows hStackFit (by omega)
  let start := initialWorklist edges
  have hStartReady : initialReadyWords (fun v => topoDegree v rows.reverse) n = worklistStackWords start.ready := by
    rw [hEdges]
    exact initial_ready_matches edges
  have hAt : TopologicalWorklistAt layout loaded rows start := by
    constructor
    · intro i hi
      rw [endpointWords_length] at hi
      exact (hLoadFrame _ (Or.inl (by omega))).trans (hTape i (by simpa using hi))
    · exact fun v => hArrays.head v.val v.isLt
    · exact hArrays.link
    · intro v
      rw [hArrays.degree v.val v.isLt,hEdges,initial_degree_eq_topologicalTape,worklistDegreeAt_val]
    · exact hStartReady ▸ hReady
    · simp [start,initialWorklist_seen,worklistStackWords,listAt_nil]
    · exact (hKeep 16 (by decide) (by decide) (by decide)).trans hSourceReg
    · exact h3
    · exact h4
    · exact h5
    · exact (hKeep 12 (by decide) (by decide) (by decide)).trans hStack
    · simpa only [hStartReady,worklistStackWords_length] using hReadyPos
    · exact (hKeep 14 (by decide) (by decide) (by decide)).trans hOut
    · simpa only [start,initialWorklist_seen,List.length_nil] using
        (hKeep 15 (by decide) (by decide) (by decide)).trans hCounter
  obtain ⟨after,orderWork,hRun,hResult,_,hRunFrame,hRunWork⟩ :=
    runTopologicalWorklist_runs (host := host) (bits := bits) n hEdges hCap hFit hAt
      (initialWorklist_valid edges) (by simp [start,initialWorklist_seen])
  have hLen : rows.length = edges.length := by simpa [topologicalPairs] using congrArg List.length hEdges
  have hRemaining := worklistUnprocessed_le edges start
  refine ⟨after,loadWork+orderWork+1,runs_seq_iff.mpr (Or.inr ⟨loaded,_,_,hLoad,hRun,rfl⟩),
    hResult.order,hResult.countReg,hResult.outputReg,hResult.sourceReg,hResult.headsReg,?_,by omega⟩
  intro addr ha
  exact (hRunFrame addr (by omega)).trans (hLoadFrame addr (by omega))

/-- On a strict DAG, the native worklist emits every index in topological
order, with linear machine work in the compact vertices and edge tape. -/
theorem sortIndexedDag_runs {w n zeroBase : ℕ} {layout : TopologicalLayout}
    {host : Program} {bits : ℕ → Bool} {machine : WordRAM.State}
    (rows : List (ℕ × ℕ)) (edges : List (Fin n × Fin n))
    (hEdges : rows.reverse = topologicalPairs edges)
    (hDag : Acyclic (fun u v => (u,v) ∈ edges)) (hLoop : ∀ u, (u,u) ∉ edges)
    (hZero : host.HasAt zeroBase zeroRangeProcs)
    (hCap : 16 ≤ 2^w) (hFit : layout.Fits w n rows.length)
    (hTape : ListAt machine.mem layout.source (endpointWords rows))
    (hSize : machine.regs 10 = n) (hStack : machine.regs 12 = layout.stack)
    (hOut : machine.regs 14 = layout.output) (hCounter : machine.regs 15 = 0)
    (hSourceReg : machine.regs 16 = layout.source)
    (hArgs : layout.arrays.LoaderRegs machine layout.source rows.length 0) :
    ∃ (after : WordRAM.State) (work : ℕ) (order : List (Fin n)),
      Runs w host bits (sortIndexedEdges zeroBase) machine .normal after work ∧
      order.Nodup ∧ (∀ v : Fin n, v ∈ order) ∧ order.Pairwise (fun u v => (v,u) ∉ edges) ∧
      ListAt after.mem layout.output (order.map Fin.val) ∧ after.regs 15 = n ∧
      after.regs 14 = layout.output ∧ after.regs 16 = layout.source ∧ after.regs 3 = layout.arrays.heads ∧
      (∀ addr, addr < layout.arrays.heads ∨ layout.output+n ≤ addr → after.mem addr = machine.mem addr) ∧
      work ≤ 87*n+106*rows.length+50 := by
  obtain ⟨after,work,hRun,hOrder,hCount,hOutputReg,hEdgeReg,hHeadReg,hFrame,hWork⟩ :=
    sortIndexedEdges_runs (bits := bits) rows edges hEdges hZero hCap hFit hTape hSize hStack hOut hCounter hSourceReg hArgs
  obtain ⟨xs,hxs⟩ := order_complete edges hDag hLoop
  obtain ⟨hNodup,hAll,hTopo⟩ := order_sound hxs
  let result := runWorklist edges n (initialWorklist edges)
  have hFinal : result.seen.length = n ∧ result.seen.reverse = xs := by
    change (if result.seen.length = n then some result.seen.reverse else none) = some xs at hxs
    split at hxs
    · rename_i h
      exact ⟨h,Option.some.inj hxs⟩
    · contradiction
  change ListAt after.mem layout.output (result.seen.reverse.map Fin.val) at hOrder
  rw [hFinal.2] at hOrder
  exact ⟨after,work,xs,hRun,hNodup,hAll,hTopo,hOrder,hCount.trans hFinal.1,
    hOutputReg,hEdgeReg,hHeadReg,hFrame,hWork⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
