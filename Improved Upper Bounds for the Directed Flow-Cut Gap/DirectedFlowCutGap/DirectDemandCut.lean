import DirectedFlowCutGap.EdgeFactorSearchDomain
import DirectedFlowCutGap.RationalExactEdgeOracle

/-! Directly demanded arcs are compulsory. This checks whether those arcs
already separate all explicit demands, and returns the least feasible cut
when they do. -/
namespace DirectedFlowCutGap.DirectDemandCut

open scoped NNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)

def forced {n : Nat} (A : Adjacency n) (D : List (Edge n)) : Finset (Edge n) :=
  (arcSet A).filter fun e => e ∈ D ∧ e.1 ≠ e.2

theorem forced_subset_actual {n : Nat} (A : Adjacency n) (D : List (Edge n)) :
    forced A D ⊆ graphEdges (graph A) := by
  rw [← arcSet_value]
  exact Finset.filter_subset _ _

theorem forced_subset_cut {n : Nat} {A : Adjacency n} {D : List (Edge n)}
    {X : Finset (Edge n)} (valid : IsIntegralEdgeCut (graph A) X {e | e ∈ D}) :
    forced A D ⊆ X := by
  intro e member
  obtain ⟨s,t⟩ := e
  obtain ⟨actual,demand,distinct⟩ := Finset.mem_filter.mp member
  have adjacent := (mem_graphEdges (graph A) (s,t)).mp (arcSet_value A ▸ actual)
  obtain ⟨e,appears,selected⟩ := valid s t demand (SimplePath.edge adjacent distinct)
  rw [SimplePath.edge_edges] at appears
  simpa only [Finset.mem_singleton.mp appears] using selected

private def erase {n : Nat} (A : Adjacency n) (X : Finset (Edge n)) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => A[s.val][t.val] && !(decide ((s,t) ∈ X))

private theorem erase_graph {n : Nat} (A : Adjacency n) (X : Finset (Edge n)) :
    graph (erase A X) = edgeDeletedGraph (graph A) X := by
  ext s t
  change (erase A X)[s.val][t.val] = true ↔ A[s.val][t.val] = true ∧ (s,t) ∉ X
  simp [erase]

private def separates {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) : Bool :=
  let reachable := EdgeFactorSearchDomain.reachablePairs (erase A X)
  D.all fun e => decide (e.1 ≠ e.2 ∧ e ∉ reachable)

private theorem separates_iff {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) :
    separates A D X = true ↔ IsIntegralEdgeCut (graph A) X {e | e ∈ D} := by
  simp only [separates,List.all_eq_true,decide_eq_true_eq,EdgeFactorSearchDomain.mem_reachablePairs,
    erase_graph]
  constructor
  · intro all s t demand
    obtain ⟨distinct,absent⟩ := all (s,t) demand
    exact (edgeCutsPair_iff_edgeDeletedGraph _ _ _ _).mpr fun path => absent ⟨distinct,path⟩
  · intro valid e demand
    by_cases same : e.1 = e.2
    · obtain ⟨s,t⟩ := e
      change s = t at same
      subst t
      exact False.elim (not_edgeCutsPair_self (graph A) X s (valid s s demand))
    · refine ⟨same,fun connected => ?_⟩
      exact (edgeCutsPair_iff_edgeDeletedGraph _ _ _ _).mp (valid e.1 e.2 demand) connected.2

def select {n : Nat} (A : Adjacency n) (D : List (Edge n)) : Option (Finset (Edge n)) :=
  let X := forced A D
  if separates A D X then some X else none

theorem select_some_iff {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) :
    select A D = some X ↔ X = forced A D ∧ IsIntegralEdgeCut (graph A) X {e | e ∈ D} := by
  constructor
  · unfold select
    dsimp only
    split
    · rename_i yes
      intro chosen
      obtain rfl := (Option.some.inj chosen).symm
      exact ⟨rfl,(separates_iff A D _).mp yes⟩
    · simp
  · rintro ⟨rfl,valid⟩
    simp [select,(separates_iff A D _).mpr valid]

private theorem only_edge_walk {n : Nat} (G : Digraph (Fin n)) (e : Edge n)
    {s t : Fin n} (walk : DirectedWalk (edgeDeletedGraph G (graphEdges G \ {e})) s t) :
    s = t ∨ ((s,t) = e ∧ G.Adj s t) := by
  induction walk with
  | refl => exact Or.inl rfl
  | @cons s u t arc _ tail =>
    have first : (s,u) = e := by
      by_contra different
      exact arc.2 (Finset.mem_sdiff.mpr
        ⟨(mem_graphEdges G (s,u)).mpr arc.1,by simpa only [Finset.mem_singleton] using different⟩)
    apply Or.inr
    rcases tail with rfl | ⟨second,_⟩
    · exact ⟨first,arc.1⟩
    · have target : u = t := (congrArg Prod.snd first).trans (congrArg Prod.snd second).symm
      subst u
      exact ⟨first,arc.1⟩

private theorem all_except_valid {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (e : Edge n) (distinct : ∀ d ∈ D, d.1 ≠ d.2) (optional : e ∉ forced A D) :
    IsIntegralEdgeCut (graph A) (graphEdges (graph A) \ {e}) {d | d ∈ D} := by
  intro s t demand
  apply (edgeCutsPair_iff_no_deleted_walk _ _ _ _).mpr
  rintro ⟨walk⟩
  rcases only_edge_walk (graph A) e walk with same | ⟨same,adjacent⟩
  · exact distinct (s,t) demand same
  · subst e
    exact optional (Finset.mem_filter.mpr
      ⟨(arcSet_value A).symm ▸ (mem_graphEdges _ _).mpr adjacent,demand,distinct _ demand⟩)

/-- Among feasible demand instances, these are precisely the compulsory arcs. -/
theorem forced_iff_compulsory {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (distinct : ∀ d ∈ D, d.1 ≠ d.2) (e : Edge n) :
    e ∈ forced A D ↔
      ∀ Y : Finset (Edge n), IsIntegralEdgeCut (graph A) Y {d | d ∈ D} → e ∈ Y := by
  constructor
  · exact fun chosen _ valid => forced_subset_cut valid chosen
  · intro all
    by_contra optional
    have absurd := all _ (all_except_valid A D e distinct optional)
    exact (Finset.mem_sdiff.mp absurd).2 (Finset.mem_singleton_self e)

/-- The recognition test succeeds exactly when a feasible cut is contained in
every feasible cut, including instances with duplicate or empty demand lists. -/
theorem select_exists_iff {n : Nat} (A : Adjacency n) (D : List (Edge n)) :
    (∃ X, select A D = some X) ↔
      ∃ X : Finset (Edge n), IsIntegralEdgeCut (graph A) X {d | d ∈ D} ∧
        ∀ Y : Finset (Edge n), IsIntegralEdgeCut (graph A) Y {d | d ∈ D} → X ⊆ Y := by
  constructor
  · rintro ⟨X,chosen⟩
    obtain ⟨rfl,valid⟩ := (select_some_iff A D X).mp chosen
    exact ⟨_,valid,fun _ feasible => forced_subset_cut feasible⟩
  · rintro ⟨X,valid,least⟩
    have distinct (d : Edge n) (member : d ∈ D) : d.1 ≠ d.2 := by
      obtain ⟨s,t⟩ := d
      intro same
      change s = t at same
      subst t
      exact not_edgeCutsPair_self _ _ s (valid s s member)
    have included : X ⊆ forced A D :=
      fun e member => (forced_iff_compulsory A D distinct e).mpr (fun Y h => least Y h member)
    have same := Finset.Subset.antisymm (forced_subset_cut valid) included
    exact ⟨X,(select_some_iff A D X).mpr ⟨same.symm,valid⟩⟩

private theorem cost_mono {n : Nat} (G : Digraph (Fin n)) (c : Edge n → ℝ≥0)
    {X Y : Finset (Edge n)} (included : X ⊆ Y) :
    edgeCutCost G c X ≤ edgeCutCost G c Y := by
  classical
  unfold edgeCutCost
  apply Finset.sum_le_sum_of_subset
  intro e member
  obtain ⟨selected,adjacent⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨included selected,adjacent⟩

theorem select_optimal {n : Nat} {A : Adjacency n} {D : List (Edge n)} {X : Finset (Edge n)}
    (chosen : select A D = some X) :
    X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X {e | e ∈ D} ∧
      ∀ (c : Edge n → ℝ≥0) (Y : Finset (Edge n)),
        IsIntegralEdgeCut (graph A) Y {e | e ∈ D} →
          edgeCutCost (graph A) c X ≤ edgeCutCost (graph A) c Y := by
  obtain ⟨rfl,valid⟩ := (select_some_iff A D X).mp chosen
  exact ⟨forced_subset_actual A D,valid,fun c _ feasible =>
    cost_mono (graph A) c (forced_subset_cut feasible)⟩

end DirectedFlowCutGap.DirectDemandCut
