import PopTopologicalVertex
import TopologicalSuccessorModel

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM MinCostFlow.Spanner Topological

structure TopologicalLayout where
  source : ℕ
  arrays : TopoArrays
  stack : ℕ
  output : ℕ

structure TopologicalLayout.Fits (layout : TopologicalLayout) (w n m : ℕ) : Prop where
  source : layout.source+2*m ≤ layout.arrays.heads
  arrays : layout.arrays.Fits w n m
  stack : layout.arrays.links+m ≤ layout.stack
  output : layout.stack+n+m ≤ layout.output
  limit : layout.output+n < 2^w

/-- Memory for the immutable edge tape and links, mutable degree and stack
arrays, and the order already emitted by the worklist. -/
structure TopologicalWorklistAt (layout : TopologicalLayout) (machine : WordRAM.State)
    {n : ℕ} (rows : List (ℕ × ℕ)) (model : Topological.State n) : Prop where
  tape : ListAt machine.mem layout.source (endpointWords rows)
  heads : ∀ v : Fin n, machine.mem (layout.arrays.heads+v.val) = topoHead v.val rows.reverse
  links : layout.arrays.LinksAt machine.mem rows
  degrees : ∀ v : Fin n, machine.mem (layout.arrays.degrees+v.val) = model.degree[v.val]
  stack : ListAt machine.mem layout.stack (worklistStackWords model.ready)
  order : ListAt machine.mem layout.output (worklistStackWords model.seen)
  sourceReg : machine.regs 16 = layout.source
  headsReg : machine.regs 3 = layout.arrays.heads
  degreesReg : machine.regs 4 = layout.arrays.degrees
  linksReg : machine.regs 5 = layout.arrays.links
  stackBaseReg : machine.regs 12 = layout.stack
  stackEndReg : machine.regs 13 = layout.stack+model.ready.length
  outputReg : machine.regs 14 = layout.output
  countReg : machine.regs 15 = model.seen.length

private def processTopologicalVertex : Stmt := popTopologicalVertex ;; releaseTopologicalSuccessors

private def readyNonempty : Expr := .bin .lt (.reg 12) (.reg 13)

/-- The actual LIFO worklist loop. It emits one vertex per pop and visits
only that vertex's linked successors. -/
def runTopologicalWorklist : Stmt := .loop readyNonempty processTopologicalVertex

private theorem processTopologicalVertex_runs {w n : ℕ} {layout : TopologicalLayout}
    {host : Program} {bits : ℕ → Bool} {machine : WordRAM.State}
    {rows : List (ℕ × ℕ)} {edges : List (Fin n × Fin n)} {model : Topological.State n}
    {u : Fin n} {rest : List (Fin n)} (hEdges : rows.reverse = topologicalPairs edges)
    (hCap : 16 ≤ 2^w) (hFit : layout.Fits w n rows.length)
    (hAt : TopologicalWorklistAt layout machine rows model) (hValid : WorklistValid edges model)
    (hReady : model.ready = u::rest) (hRoom : model.seen.length < n) :
    ∃ after work, Runs w host bits processTopologicalVertex machine .normal after work ∧
      TopologicalWorklistAt layout after rows (advanceWorklist edges model u rest) ∧ after.pos = machine.pos ∧
      (∀ addr, addr < layout.arrays.degrees ∨ layout.output+n ≤ addr → after.mem addr = machine.mem addr) ∧
      work ≤ 50*(worklistSuccessors edges u).length+28 := by
  have ⟨hHead,hDegree,hLink⟩ := hFit.arrays
  have hSource := hFit.source
  have hStackBelow := hFit.stack
  have hOutputBelow := hFit.output
  have hLimit := hFit.limit
  have hU := u.isLt
  have hStackSize := worklist_ready_length_le hValid
  rw [hReady,List.length_cons] at hStackSize
  have hRowsLength : rows.length = edges.length := by
    simpa [topologicalPairs] using congrArg List.length hEdges
  have hRows (e : ℕ × ℕ) (he : e ∈ rows) : e.1 < n ∧ e.2 < n := by
    have hRev : e ∈ rows.reverse := List.mem_reverse.mpr he
    rw [hEdges] at hRev
    obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp hRev
    exact ⟨a.isLt,b.isLt⟩
  let cursor := layout.stack+rest.length
  let slot := layout.output+model.seen.length
  have hStackAt := hAt.stack
  rw [hReady,worklistStackWords_cons] at hStackAt
  obtain ⟨hRestAt,hTopAt⟩ := listAt_append.mp hStackAt
  rw [worklistStackWords_length] at hTopAt
  have hStackReg : machine.regs 13 = cursor+1 := by
    rw [hAt.stackEndReg,hReady,List.length_cons]
    simp only [cursor,Nat.add_assoc]
  obtain ⟨popped,hPop,hPopMem,hPopStack,hPopCounter,hPopPtr,hPopPos,hPopKeep⟩ :=
    popTopologicalVertex_runs (host := host) (bits := bits) hCap (by dsimp [cursor]; omega)
      (by omega) (by omega) hStackReg hAt.headsReg hAt.outputReg hAt.countReg
      (listAt_cons.mp hTopAt).1 (hAt.heads u)
  have hPopFrame (addr : ℕ) (ha : addr ≠ slot) : popped.mem addr = machine.mem addr := by
    rw [hPopMem,Function.update_of_ne ha]
  have hPopTape : ListAt popped.mem layout.source (endpointWords rows) := by
    intro i hi
    rw [endpointWords_length] at hi
    exact (hPopFrame _ (by dsimp [slot]; omega)).trans (hAt.tape i (by simpa using hi))
  have hPopLinks : layout.arrays.LinksAt popped.mem rows := by
    intro a e b hb
    have hbLength := congrArg List.length hb
    simp only [List.length_reverse,List.length_append,List.length_cons] at hbLength
    exact (hPopFrame _ (by dsimp [slot]; omega)).trans (hAt.links a e b hb)
  let poppedModel : Topological.State n := ⟨model.degree,rest,u::model.seen⟩
  have hPopDegree (v : ℕ) (hv : v < n) :
      popped.mem (layout.arrays.degrees+v) = worklistDegreeAt poppedModel v := by
    have hValue := hAt.degrees ⟨v,hv⟩
    change machine.mem (layout.arrays.degrees+v) = model.degree[v] at hValue
    rw [hPopFrame _ (by dsimp [slot]; omega),hValue]
    simp [worklistDegreeAt,hv,poppedModel]
  have hWordDegree (v : ℕ) (hv : v < n) : worklistDegreeAt poppedModel v ≤ rows.length := by
    rw [hRowsLength]
    simpa [worklistDegreeAt,hv,poppedModel] using worklist_degree_le hValid (⟨v,hv⟩ : Fin n)
  let released := releaseSuccessors u.val rows.reverse (worklistDegreeAt poppedModel)
  let advanced := advanceWorklist edges model u rest
  have hRefines : released.1 = worklistDegreeAt advanced ∧
      worklistStackWords rest++released.2 = worklistStackWords advanced.ready := by
    rw [show advanced = (worklistSuccessors edges u).foldl releaseWorklistNeighbor poppedModel from
      advanceWorklist_eq edges model u rest]
    unfold released
    rw [hEdges]
    exact releaseSuccessors_refines edges u poppedModel
  have hEmits : released.2.length ≤ rows.length := by
    simpa [released] using releaseSuccessors_stack_growth_le u.val rows.reverse (worklistDegreeAt poppedModel)
  obtain ⟨after,releaseWork,hRelease,hReleaseDegree,hPushed,hLinkEnd,hReleaseStack,hReleasePos,
    hReleaseKeep,hReleaseFrame,hReleaseWork⟩ :=
    releaseTopologicalSuccessors_runs (host := host) (bits := bits) (st := popped) (u := u.val)
      rows [] rows.reverse (worklistDegreeAt poppedModel) (by simp) hCap hFit.arrays hSource
      hPopTape hRows hPopLinks hPopDegree hWordDegree (by dsimp [cursor]; omega)
      (by rw [List.length_reverse]; dsimp [cursor]; omega)
      ((hPopKeep 16 (by decide) (by decide) (by decide) (by decide)).trans hAt.sourceReg)
      ((hPopKeep 4 (by decide) (by decide) (by decide) (by decide)).trans hAt.degreesReg)
      ((hPopKeep 5 (by decide) (by decide) (by decide) (by decide)).trans hAt.linksReg) hPopPtr hPopStack
  change ListAt after.mem cursor released.2 at hPushed
  change after.regs 13 = cursor+released.2.length at hReleaseStack
  change ∀ addr, (addr < layout.arrays.degrees ∨ layout.arrays.degrees+n ≤ addr) →
    addr < cursor ∨ cursor+released.2.length ≤ addr → after.mem addr = popped.mem addr at hReleaseFrame
  have hExactStack : rest.length+released.2.length = advanced.ready.length := by
    simpa using congrArg List.length hRefines.2
  have hNextSeen : advanced.seen = u::model.seen := (advanceWorklist_valid hValid hReady).2
  have hKeep (i : ℕ) (hi : i=3 ∨ i=4 ∨ i=5 ∨ i=12 ∨ i=14 ∨ i=16) : after.regs i = machine.regs i :=
    (hReleaseKeep i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (hPopKeep i (by omega) (by omega) (by omega) (by omega))
  refine ⟨after,25+releaseWork+1,runs_seq_iff.mpr (Or.inr ⟨popped,_,_,hPop,hRelease,rfl⟩),?_,
    hReleasePos.trans hPopPos,?_,?_⟩
  · constructor
    · intro i hi
      rw [endpointWords_length] at hi
      exact (hReleaseFrame _ (Or.inl (by omega)) (Or.inl (by dsimp [cursor]; omega))).trans
        (hPopTape i (by simpa using hi))
    · intro v
      have hv := v.isLt
      exact (hReleaseFrame _ (Or.inl (by omega)) (Or.inl (by dsimp [cursor]; omega))).trans
        ((hPopFrame _ (by dsimp [slot]; omega)).trans (hAt.heads v))
    · intro a e b hb
      have hbLength := congrArg List.length hb
      simp only [List.length_reverse,List.length_append,List.length_cons] at hbLength
      exact (hReleaseFrame _ (Or.inr (by omega)) (Or.inl (by dsimp [cursor]; omega))).trans (hPopLinks a e b hb)
    · intro v
      have hValue := hReleaseDegree v.val v.isLt
      change after.mem (layout.arrays.degrees+v.val) = released.1 v.val at hValue
      simpa only [hRefines.1,worklistDegreeAt_val] using hValue
    · rw [← hRefines.2]
      apply listAt_append.mpr
      refine ⟨?_,by simpa [cursor] using hPushed⟩
      intro i hi
      rw [worklistStackWords_length] at hi
      exact (hReleaseFrame _ (Or.inr (by omega)) (Or.inl (by dsimp [cursor]; omega))).trans
        ((hPopFrame _ (by dsimp [slot]; omega)).trans (hRestAt i (by simpa using hi)))
    · rw [hNextSeen,worklistStackWords_cons]
      apply listAt_append.mpr
      constructor
      · intro i hi
        rw [worklistStackWords_length] at hi
        exact (hReleaseFrame _ (Or.inr (by omega)) (Or.inr (by dsimp [cursor]; omega))).trans
          ((hPopFrame _ (by dsimp [slot]; omega)).trans (hAt.order i (by simpa using hi)))
      · rw [worklistStackWords_length]
        apply listAt_cons.mpr
        refine ⟨?_,listAt_nil _ _⟩
        exact (hReleaseFrame _ (Or.inr (by omega)) (Or.inr (by dsimp [cursor]; omega))).trans
          (by rw [hPopMem]; simp)
    · exact (hKeep 16 (by decide)).trans hAt.sourceReg
    · exact (hKeep 3 (by decide)).trans hAt.headsReg
    · exact (hKeep 4 (by decide)).trans hAt.degreesReg
    · exact (hKeep 5 (by decide)).trans hAt.linksReg
    · exact (hKeep 12 (by decide)).trans hAt.stackBaseReg
    · simpa [cursor,Nat.add_assoc,hExactStack] using hReleaseStack
    · exact (hKeep 14 (by decide)).trans hAt.outputReg
    · rw [hNextSeen,List.length_cons]
      exact (hReleaseKeep 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPopCounter
  · intro addr ha
    have hOut : addr ≠ slot := by dsimp [slot]; omega
    exact (hReleaseFrame addr (by omega) (by dsimp [cursor]; omega)).trans (hPopFrame addr hOut)
  · rw [hEdges,topologicalPairs_tail_count] at hReleaseWork
    omega

theorem runTopologicalWorklist_runs {w n : ℕ} {layout : TopologicalLayout}
    {host : Program} {bits : ℕ → Bool} {machine : WordRAM.State}
    {rows : List (ℕ × ℕ)} {edges : List (Fin n × Fin n)} {model : Topological.State n}
    (fuel : ℕ) (hEdges : rows.reverse = topologicalPairs edges)
    (hCap : 16 ≤ 2^w) (hFit : layout.Fits w n rows.length)
    (hAt : TopologicalWorklistAt layout machine rows model) (hValid : WorklistValid edges model)
    (hFuel : model.seen.length+fuel = n) :
    ∃ after work, Runs w host bits runTopologicalWorklist machine .normal after work ∧
      TopologicalWorklistAt layout after rows (runWorklist edges fuel model) ∧ after.pos = machine.pos ∧
      (∀ addr, addr < layout.arrays.degrees ∨ layout.output+n ≤ addr → after.mem addr = machine.mem addr) ∧
      work ≤ 32*fuel+50*worklistUnprocessed edges model+4 := by
  have hZero : 0 < 2^w := by omega
  have hOne : 1 < 2^w := by omega
  have hStop (state : WordRAM.State) (view : Topological.State n)
      (hMemory : TopologicalWorklistAt layout state rows view) (hEmpty : view.ready = []) :
      Runs w host bits runTopologicalWorklist state .normal state 4 := by
    exact runs_loop_iff.mpr (Or.inl ⟨by simp [readyNonempty,Expr.eval,BinOp.eval,hMemory.stackBaseReg,
      hMemory.stackEndReg,hEmpty,hZero],rfl,rfl,rfl⟩)
  induction fuel generalizing machine model with
  | zero =>
    have hSeen : model.seen.length = n := by omega
    have hEmpty := worklist_ready_empty_of_full hValid hSeen
    exact ⟨machine,4,hStop machine model hAt hEmpty,hAt,rfl,fun _ _ => rfl,by omega⟩
  | succ fuel ih =>
    cases hReady : model.ready with
    | nil =>
      rw [runWorklist_succ,hReady]
      exact ⟨machine,4,hStop machine model hAt hReady,hAt,rfl,fun _ _ => rfl,by omega⟩
    | cons u rest =>
      obtain ⟨mid,firstWork,hStep,hMid,hPos,hFrame,hFirstWork⟩ :=
        processTopologicalVertex_runs hEdges hCap hFit hAt hValid hReady (by omega)
      obtain ⟨hMidValid,hMidSeen⟩ := advanceWorklist_valid hValid hReady
      have hNewFuel : (advanceWorklist edges model u rest).seen.length+fuel = n := by
        rw [hMidSeen,List.length_cons]
        omega
      obtain ⟨after,tailWork,hTail,hFinal,hFinalPos,hFinalFrame,hTailWork⟩ := ih hMid hMidValid hNewFuel
      have hUnprocessed := advanceWorklist_unprocessed hValid hReady
      rw [runWorklist_succ,hReady]
      refine ⟨after,firstWork+tailWork+4,?_,hFinal,hFinalPos.trans hPos,?_,by omega⟩
      · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨1,mid,firstWork,tailWork,
          by simp [readyNonempty,Expr.eval,BinOp.eval,hAt.stackBaseReg,hAt.stackEndReg,hReady,hOne],
          by decide,hStep,hTail,by simp [readyNonempty,Expr.size]; omega⟩))
      · intro addr ha
        exact (hFinalFrame addr ha).trans (hFrame addr ha)

end GreedyShortcuts.ChainCoverFlow.SparseInput
