import OnlineReachabilityPreservers.IncidenceDirectedReturnCycles
import OnlineReachabilityPreservers.AcyclicDetour
import OnlineReachabilityPreservers.BridgeVertexProjection
import OnlineReachabilityPreservers.FrozenDistinctCleaning

/-! Consecutive splitting with a bounded directed-cycle obstruction. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

open Finset in
/-- A bridge created by convex disjoint pieces either projects to an old
bridge with the same river and final row, or exposes an old directed
cycle on its own labels and parent rows. -/
theorem convex_row_split_projects_bridge_or_directed_cycle
    {I J V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {pieces : J → List V} (parent : J → I)
    (simple : ∀ r, (rows r).Nodup) (sub : ∀ j, (pieces j).Sublist (rows (parent j)))
    (disjoint : ∀ {j t}, j ≠ t → parent j = parent t → ∀ {v}, v ∈ pieces j → v ∉ pieces t)
    (convex : ∀ j {u v w}, u ∈ pieces j → w ∈ pieces j →
      Before rows (parent j) u v → Before rows (parent j) v w → v ∈ pieces j)
    {d : ℕ} (bridge : Bridge (Before pieces) d) :
    (∃ e ≤ d, ∃ old : Bridge (Before rows) e, old.river = parent bridge.river ∧
      old.arc (Fin.last e) = parent (bridge.arc (Fin.last d))) ∨
    ∃ n, 2 ≤ n ∧ n ≤ d+2 ∧ ∃ cycle : DirectedComparisonCycle rows n,
      (∀ j, ∃ t, bridge.vertex t = cycle.vertex j) ∧
      ∀ j, cycle.row j = parent bridge.river ∨ ∃ t, parent (bridge.arc t) = cycle.row j := by
  classical
  let used (r : I) := r = parent bridge.river ∨ ∃ t, parent (bridge.arc t) = r
  let positions (r : I) : Finset (Fin (d+2)) :=
    if used r then Finset.univ.filter (fun j => bridge.vertex j ∈ rows r) else ∅
  let mapped (t : Fin (d+1)) := parent (bridge.arc t)
  have memPositions {r : I} {j : Fin (d+2)} :
      j ∈ positions r ↔ used r ∧ bridge.vertex j ∈ rows r := by
    by_cases on : used r <;> simp [positions,on]
  have arcSteps (t : Fin (d+1)) : Before rows (mapped t) (bridge.vertex t.castSucc) (bridge.vertex t.succ) :=
    listBefore_of_sublist (paths := rows ∘ parent) (simple _) (sub _) (bridge.arcStep t)
  have riverStep : Before rows (parent bridge.river) (bridge.vertex 0) (bridge.vertex (Fin.last (d+1))) :=
    listBefore_of_sublist (paths := rows ∘ parent) (simple _) (sub _) bridge.riverStep
  by_cases backwards : ∃ r, used r ∧ ∃ s t : Fin (d+2), s < t ∧ Before rows r (bridge.vertex t) (bridge.vertex s)
  · obtain ⟨r,rUsed,s,t,order,reverse⟩ := backwards
    obtain ⟨n,two,small,cycle,labels,owners⟩ :=
      comparison_cycle_of_backward_step_along_chain bridge.vertex mapped arcSteps s t order r reverse
    have tFit := t.isLt
    refine Or.inr ⟨n,two,by omega,cycle,labels,?_⟩
    intro j
    rcases owners j with same | occurs
    · exact same.symm ▸ rUsed
    · exact Or.inr occurs
  have forward {r : I} {s t : Fin (d+2)} (comparison : PathBefore positions r s t) :
      Before rows r (bridge.vertex s) (bridge.vertex t) := by
    obtain ⟨rUsed,left⟩ := memPositions.mp comparison.1
    have right := (memPositions.mp comparison.2.1).2
    have diff := bridge.distinctVertices.ne comparison.2.2.ne
    exact (listBefore_total left right diff).resolve_right
      (fun reverse => backwards ⟨r,rUsed,s,t,comparison.2.2,reverse⟩)
  have ordinalRiver : PathBefore positions (parent bridge.river) 0 (Fin.last (d+1)) :=
    ⟨memPositions.mpr ⟨Or.inl rfl,riverStep.1⟩,memPositions.mpr ⟨Or.inl rfl,riverStep.2.1⟩,
      by change 0 < d+1; omega⟩
  have ordinalArcs (j : Fin (d+1)) : PathBefore positions (mapped j) j.castSucc j.succ :=
    ⟨memPositions.mpr ⟨Or.inr ⟨j,rfl⟩,(arcSteps j).1⟩,
      memPositions.mpr ⟨Or.inr ⟨j,rfl⟩,(arcSteps j).2.1⟩,Fin.castSucc_lt_succ⟩
  have offRiver (j : Fin (d+1)) : parent bridge.river ≠ mapped j := by
    intro same
    have forbidden := disjoint (bridge.river_ne_arc j) same
      (v := bridge.vertex j.castSucc)
    have inRiver : bridge.vertex j.castSucc ∈ pieces bridge.river := by
      by_cases atStart : j.val = 0
      · have idx : j.castSucc = 0 := Fin.ext atStart
        exact idx.symm ▸ bridge.riverStep.1
      · have earlier : (0 : Fin (d+2)) < j.castSucc := by change 0 < j.val; omega
        have later : j.castSucc < Fin.last (d+1) := j.isLt
        have atRow : j.castSucc ∈ positions (parent bridge.river) := by
          rw [same]
          exact (ordinalArcs j).1
        exact convex bridge.river bridge.riverStep.1 bridge.riverStep.2.1
          (forward ⟨ordinalRiver.1,atRow,earlier⟩) (forward ⟨atRow,ordinalRiver.2.1,later⟩)
    exact forbidden inRiver (bridge.arcStep j).1
  obtain ⟨e,smaller,old,river,last⟩ :=
    OrderedDetour.shorten_indexed (fun s => s) mapped (parent bridge.river) offRiver ordinalRiver ordinalArcs
  let emitted : Bridge (Before rows) e :=
    old.mapVertices bridge.vertex bridge.distinctVertices (fun _ _ _ step => forward step)
  exact Or.inl ⟨e,smaller,emitted,river,last⟩

/-- Convex disjoint row splitting preserves half and full exclusion if
there is no directed comparison cycle through the cutoff. -/
theorem localOrderAdmissible_of_convex_split_without_short_directed_cycles
    {I J V : Type*} [LinearOrder I] [LinearOrder J] [DecidableEq V]
    {rows : I → List V} {pieces : J → List V} {half : Bool} {k : ℕ}
    (parent : J → I) (ordered : Monotone parent)
    (simple : ∀ r, (rows r).Nodup) (sub : ∀ j, (pieces j).Sublist (rows (parent j)))
    (disjoint : ∀ {j t}, j ≠ t → parent j = parent t → ∀ {v}, v ∈ pieces j → v ∉ pieces t)
    (convex : ∀ j {u v w}, u ∈ pieces j → w ∈ pieces j →
      Before rows (parent j) u v → Before rows (parent j) v w → v ∈ pieces j)
    (free : localOrderAdmissible half k rows)
    (noCycle : ∀ n, 2 ≤ n → n ≤ k → IsEmpty (DirectedComparisonCycle rows n)) :
    localOrderAdmissible half k pieces := by
  have admissible {d : ℕ} (short : d+2 ≤ k) (bridge : Bridge (Before pieces) d)
      (mode : half = false ∨ bridge.arc (Fin.last d) < bridge.river) : False := by
    rcases convex_row_split_projects_bridge_or_directed_cycle parent simple sub disjoint convex bridge with
      ⟨e,small,old,river,last⟩ | ⟨n,two,small,cycle,_,_⟩
    · have fits : e+2 ≤ k := by omega
      cases half
      · exact (free fits).false old
      · apply free fits old
        have chronological := mode.resolve_left (by decide)
        apply lt_of_le_of_ne
        · simpa only [river,last] using ordered chronological.le
        · exact (old.river_ne_arc (Fin.last e)).symm
    · exact (noCycle n two (small.trans short)).false cycle
  cases half
  · exact fun d short => ⟨fun b => admissible short b (Or.inl rfl)⟩
  · exact fun d short b earlier => admissible short b (Or.inr earlier)

open scoped Sigma.Lex in
/-- The ordinary split at a fixed consecutive row width meets the
convex-piece condition, without a common order across all labels. -/
theorem splitListPaths_admissible_without_short_directed_cycles
    {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    (rows : I → List V) (width : ℕ) {half : Bool} {k : ℕ}
    (simple : ∀ i, (rows i).Nodup) (free : localOrderAdmissible half k rows)
    (noCycle : ∀ n, 2 ≤ n → n ≤ k → IsEmpty (DirectedComparisonCycle rows n)) :
    localOrderAdmissible half k (splitListPaths rows width) := by
  refine localOrderAdmissible_of_convex_split_without_short_directed_cycles
    (·.fst) (block_parent_mono (fun i => (rows i).toFinset) width)
    simple (fun _ => List.filter_sublist)
    (fun {_ _} ne same {_} first second => splitListPaths_disjoint ne same first second) ?_ free noCycle
  intro j u v w first last uv vw
  have lo : (rows j.fst).idxOf u / width ≤ (rows j.fst).idxOf v / width :=
    Nat.div_le_div_right uv.2.2.le
  have hi : (rows j.fst).idxOf v / width ≤ (rows j.fst).idxOf w / width :=
    Nat.div_le_div_right vw.2.2.le
  rw [(mem_localPathBlock.mp first).2] at lo
  rw [(mem_localPathBlock.mp last).2] at hi
  exact mem_localPathBlock.mpr ⟨uv.2.1,Nat.le_antisymm hi lo⟩


/-- Projecting strict comparisons sends any directed cycle to a
nonempty closed walk, even if labels or row indices coalesce. -/
theorem no_short_directed_comparison_cycles_of_projection
    {I J V W : Type*} [DecidableEq V] [DecidableEq W]
    {rows : I → List V} {copies : J → List W} {k : ℕ} (parent : J → I) (project : W → V)
    (steps : ∀ {j u v}, Before copies j u v → Before rows (parent j) (project u) (project v))
    (noCycle : ∀ n, 2 ≤ n → n ≤ k → IsEmpty (DirectedComparisonCycle rows n)) :
    ∀ n, 2 ≤ n → n ≤ k → IsEmpty (DirectedComparisonCycle copies n) := by
  intro n _ small
  constructor
  intro cycle
  obtain ⟨m,two,bound,⟨old⟩⟩ := exists_directed_comparison_cycle_of_indexed_return
    (project ∘ cycle.vertex) (parent ∘ cycle.row) (fun j => steps (cycle.step j))
    (congrArg project cycle.closed) cycle.positive
  exact (noCycle m two (bound.trans small)).false old

/-- Without short directed cycles, a projected short return through
strict comparisons cannot join distinct copies of the same label. -/
theorem noShortSplitReturn_of_no_short_directed_comparison_cycles
    {I V W : Type*} [DecidableEq V] [DecidableEq W]
    {rows : I → List V} {copies : I → List W} {k : ℕ} (project : W → V)
    (steps : ∀ {j u v}, Before copies j u v → Before rows j (project u) (project v))
    (noCycle : ∀ n, 2 ≤ n → n ≤ k → IsEmpty (DirectedComparisonCycle rows n)) :
    NoShortSplitReturn copies project k := by
  intro d vertex row small comparisons eq
  by_cases empty : d = 0
  · subst d
    rfl
  obtain ⟨m,two,bound,⟨old⟩⟩ := exists_directed_comparison_cycle_of_indexed_return
    (project ∘ vertex) row (fun j => steps (comparisons j)) eq (Nat.pos_of_ne_zero empty)
  exact (noCycle m two (bound.trans small)).false old |>.elim

open scoped Sigma.Lex in
/-- In the absence of short directed comparison cycles, split vertices
and then consecutive row blocks at both original upper caps. Existing
frozen peeling fits the original budgets and retains a sixteenth. -/
theorem regularization_list_frozen_without_short_directed_cycles
    {n p k : ℕ} {half : Bool} (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : localOrderAdmissible half k rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (noCycle : ∀ j, 2 ≤ j → j ≤ k → IsEmpty (DirectedComparisonCycle rows j)) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 16*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let D := 4*M/n
  let L := 4*M/p
  let copies := splitListVertices rows D
  have projected {i u v} (comparison : Before copies i u v) : Before rows i u.fst v.fst :=
    splitListVertices_step (simple i) comparison
  have noCycleCopied := no_short_directed_comparison_cycles_of_projection (copies := copies)
    id (·.fst) (fun {_ _ _} => projected) noCycle
  have copied : localOrderAdmissible half k copies := by
    cases half
    · exact free.split_list_vertices_any (·.fst) (fun {_ _ _} => projected)
    · have safe : NoShortSplitReturn copies (·.fst) k := noShortSplitReturn_of_no_short_directed_comparison_cycles (copies := copies)
        (·.fst) (fun {_ _ _} => projected) noCycle
      have short : NoShortSplitReturn copies (·.fst) (k-3) :=
        fun vertex row len steps eq => safe vertex row (by omega) steps eq
      exact free.split_list_vertices_of_noShortSplitReturn (·.fst) (fun {_ _ _} => projected) short
  have allowed := splitListPaths_admissible_without_short_directed_cycles copies L
    (fun i => splitListVertices_simple rows D i (simple i)) copied noCycleCopied
  exact regularization_list_frozen_after_width_blocks_of_mass rows simple allowed hn hp dense long le_rfl
    (by omega)

/-- The same directed-cycle condition gives a distinct nonempty
cleaning witness for a distinct nonempty input at cutoff at least two. -/
theorem regularization_literal_frozen_without_short_directed_cycles
    {n p k : ℕ} {half : Bool} (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : localOrderAdmissible half k rows)
    (hn : 0 < n) (hp : 0 < p) (two : 2 ≤ k) (dense : n ≤ ∑ i, (rows i).length)
    (noCycle : ∀ j, 2 ≤ j → j ≤ k → IsEmpty (DirectedComparisonCycle rows j)) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ M ≤ 16*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨n',nv,p',pq,clean,injective,present,simple,admissible,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (retention := 16) rows distinct (fun i => (valid i).1)
      (fun i => (valid i).2) free two hn hp dense (by decide)
      (fun long => regularization_list_frozen_without_short_directed_cycles rows
        (fun i => (valid i).2) free hn hp dense long noCycle)
  exact ⟨n',nv,p',pq,clean,injective,fun i => ⟨present i,simple i⟩,admissible,lower,upper,caps⟩

end OnlineReachabilityPreservers
