import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import OnlineReachabilityPreservers.HalfSixIncidenceComponents

/-! Split an incidence graph at a row or a vertex and put the selected
endpoint back into just those branches that use it. -/

namespace OnlineReachabilityPreservers

open Finset

noncomputable local instance {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Fintype (pathIncidenceGraph paths).ConnectedComponent := by
  classical
  exact inferInstance

private noncomputable def reattachPartitionEndpoint {A C : Type*} [Fintype A] [DecidableEq A]
    (owner : A → C) (cut : A) (touches : C → Prop) (c : C) : Finset A := by
  classical
  let others := (univ.erase cut).filter (fun a => owner a = c)
  exact if touches c then insert cut others else others

private theorem mem_reattachPartitionEndpoint {A C : Type*} [Fintype A] [DecidableEq A]
    {owner : A → C} {cut : A} {touches : C → Prop} {c : C} {a : A} :
    a ∈ reattachPartitionEndpoint owner cut touches c ↔
      (a ≠ cut ∧ owner a = c) ∨ (a = cut ∧ touches c) := by
  classical
  by_cases use : touches c <;>
    simp [reattachPartitionEndpoint, use, or_comm, and_comm]

private theorem reattachPartitionEndpoint_debit {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    (owner : A → C) (cut : A) (touches : C → Prop) :
    (∑ c, ((reattachPartitionEndpoint owner cut touches c).card - 1)) ≤ Fintype.card A - 1 := by
  classical
  let others (c : C) := (univ.erase cut).filter (fun a => owner a = c)
  have sums : (∑ c, (others c).card) = Fintype.card A - 1 := by
    simpa [others] using sum_card_fiberwise_eq_card_filter (univ.erase cut) univ owner
  rw [← sums]
  apply sum_le_sum
  intro c _
  unfold reattachPartitionEndpoint
  split
  · rw [card_insert_of_notMem (by simp)]
    simp [others]
  · exact Nat.sub_le _ _

/-- Include a rectangle of chosen rows and vertices into the ambient incidence set. -/
def incidenceRectangleEmbedding {n p : ℕ} (A : Finset (Fin n)) (B : Finset (Fin p)) :
    (↥B × ↥A) ↪ (Fin p × Fin n) where
  toFun e := (e.1.val,e.2.val)
  inj' _ _ same := Prod.ext (Subtype.ext (congrArg Prod.fst same)) (Subtype.ext (congrArg Prod.snd same))

private theorem pieceIncidences_restrictListPaths_map {n p : ℕ} (paths : Fin p → List (Fin n))
    (A : Finset (Fin n)) (B : Finset (Fin p)) :
    (pieceIncidences (restrictListPaths paths A B) univ).map (incidenceRectangleEmbedding A B) =
      (pieceIncidences paths univ).filter (fun a => a.1 ∈ B ∧ a.2 ∈ A) := by
  ext a
  constructor
  · intro on
    obtain ⟨e,here,rfl⟩ := mem_map.mp on
    exact mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,
      mem_restrictListPath.mp (mem_pieceIncidences.mp here).2⟩, e.1.property,e.2.property⟩
  · intro on
    obtain ⟨original,row,vertex⟩ := mem_filter.mp on
    let e : B × A := (⟨a.1,row⟩,⟨a.2,vertex⟩)
    exact mem_map.mpr ⟨e,mem_pieceIncidences.mpr ⟨mem_univ _,
      mem_restrictListPath.mpr (mem_pieceIncidences.mp original).2⟩,rfl⟩

/-- Omit the given row before forming incidence components. -/
def omitIncidenceRow {n p : ℕ} (paths : Fin p → List (Fin n)) (r : Fin p) (i : Fin p) : List (Fin n) :=
  if i = r then [] else paths i

/-- Put the cut row back only in branches that contain one of its vertices. -/
noncomputable def incidenceRowCutBranchRows {n p : ℕ} (paths : Fin p → List (Fin n)) (r : Fin p)
    (c : (pathIncidenceGraph (omitIncidenceRow paths r)).ConnectedComponent) : Finset (Fin p) :=
  reattachPartitionEndpoint (fun i => (pathIncidenceGraph (omitIncidenceRow paths r)).connectedComponentMk (.inl i))
    r (fun c => ((paths r).toFinset ∩ incidenceComponentVertices (omitIncidenceRow paths r) c).Nonempty) c

/-- The subrows of the original paths assigned to a branch after a row cut. -/
noncomputable def incidenceRowCutBranchPaths {n p : ℕ} (paths : Fin p → List (Fin n)) (r : Fin p)
    (c : (pathIncidenceGraph (omitIncidenceRow paths r)).ConnectedComponent) :
    incidenceRowCutBranchRows paths r c → List (incidenceComponentVertices (omitIncidenceRow paths r) c) :=
  restrictListPaths paths (incidenceComponentVertices (omitIncidenceRow paths r) c) (incidenceRowCutBranchRows paths r c)

/-- The branch of a cell after a row cut is precisely the component
of its vertex. -/
theorem incidenceRowCutBranch_cells {n p : ℕ} (paths : Fin p → List (Fin n)) (r : Fin p)
    (c : (pathIncidenceGraph (omitIncidenceRow paths r)).ConnectedComponent) :
    (pieceIncidences (incidenceRowCutBranchPaths paths r c) univ).map
        (incidenceRectangleEmbedding (incidenceComponentVertices (omitIncidenceRow paths r) c)
          (incidenceRowCutBranchRows paths r c)) =
      (pieceIncidences paths univ).filter (fun a => a.2 ∈ incidenceComponentVertices (omitIncidenceRow paths r) c) := by
  classical
  rw [incidenceRowCutBranchPaths, pieceIncidences_restrictListPaths_map]
  ext ⟨i,v⟩
  simp only [mem_filter]
  constructor
  · rintro ⟨on,_,vert⟩
    exact ⟨on,vert⟩
  · rintro ⟨on,vertex⟩
    have present := (mem_pieceIncidences.mp on).2
    have component := (mem_filter.mp vertex).2
    refine ⟨on,mem_reattachPartitionEndpoint.mpr ?_,vertex⟩
    by_cases row : i = r
    · exact Or.inr ⟨row,⟨v,mem_inter.mpr ⟨List.mem_toFinset.mpr (row ▸ present),vertex⟩⟩⟩
    · have adjacent : (pathIncidenceGraph (omitIncidenceRow paths r)).Adj (.inl i) (.inr v) := by
        change v ∈ omitIncidenceRow paths r i
        simpa [omitIncidenceRow,row] using present
      exact Or.inl ⟨row,(SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj adjacent).trans component⟩

/-- Row-cut branches preserve incidence mass and the vertex budget.
Each branch may debit one row to account for reusing the cut row. -/
theorem incidenceRowCutBranch_accounting {n p : ℕ} (paths : Fin p → List (Fin n))
    (r : Fin p) (simple : ∀ i, (paths i).Nodup) :
    (∑ c, (incidenceComponentVertices (omitIncidenceRow paths r) c).card) = n ∧
      (∑ c, ((incidenceRowCutBranchRows paths r c).card - 1)) ≤ p - 1 ∧
      (∑ c, ∑ i, (incidenceRowCutBranchPaths paths r c i).length) = ∑ i, (paths i).length := by
  classical
  refine ⟨(incidenceComponentPaths_sums (omitIncidenceRow paths r)).1,?_,?_⟩
  · simpa only [incidenceRowCutBranchRows,Fintype.card_fin] using
      reattachPartitionEndpoint_debit
        (fun i => (pathIncidenceGraph (omitIncidenceRow paths r)).connectedComponentMk (.inl i)) r
        (fun c => ((paths r).toFinset ∩ incidenceComponentVertices (omitIncidenceRow paths r) c).Nonempty)
  · calc
      _ = ∑ c, #((pieceIncidences paths univ).filter (fun a =>
          a.2 ∈ incidenceComponentVertices (omitIncidenceRow paths r) c)) := by
        apply sum_congr rfl
        intro c _
        rw [← incidenceRowCutBranch_cells, card_map]
        have simpleBranch (i : incidenceRowCutBranchRows paths r c) :
            (incidenceRowCutBranchPaths paths r c i).Nodup :=
          restrictListPath_nodup (simple i.val) _
        exact (pieceIncidences_card simpleBranch univ).symm
      _ = (pieceIncidences paths univ).card := by
        simpa [incidenceComponentVertices] using sum_card_fiberwise_eq_card_filter (pieceIncidences paths univ) univ
          (fun a => (pathIncidenceGraph (omitIncidenceRow paths r)).connectedComponentMk (.inr a.2))
      _ = _ := pieceIncidences_card simple univ

/-- Omit the given vertex before forming incidence components. -/
def omitIncidenceVertex {n p : ℕ} (paths : Fin p → List (Fin n)) (v : Fin n) (i : Fin p) : List (Fin n) :=
  (paths i).filter fun w => decide (w ≠ v)

/-- Put the cut vertex back only in branches with an incident row. -/
noncomputable def incidenceVertexCutBranchVertices {n p : ℕ} (paths : Fin p → List (Fin n)) (v : Fin n)
    (c : (pathIncidenceGraph (omitIncidenceVertex paths v)).ConnectedComponent) : Finset (Fin n) :=
  reattachPartitionEndpoint
    (fun w => (pathIncidenceGraph (omitIncidenceVertex paths v)).connectedComponentMk (.inr w))
    v (fun c => ∃ i ∈ incidenceComponentRows (omitIncidenceVertex paths v) c, v ∈ paths i) c

/-- The subrows of the original paths assigned to a branch after a vertex cut. -/
noncomputable def incidenceVertexCutBranchPaths {n p : ℕ} (paths : Fin p → List (Fin n)) (v : Fin n)
    (c : (pathIncidenceGraph (omitIncidenceVertex paths v)).ConnectedComponent) :
    incidenceComponentRows (omitIncidenceVertex paths v) c → List (incidenceVertexCutBranchVertices paths v c) :=
  restrictListPaths paths (incidenceVertexCutBranchVertices paths v c)
    (incidenceComponentRows (omitIncidenceVertex paths v) c)

/-- The branch of a cell after a vertex cut is precisely the component
of its row. -/
theorem incidenceVertexCutBranch_cells {n p : ℕ} (paths : Fin p → List (Fin n)) (v : Fin n)
    (c : (pathIncidenceGraph (omitIncidenceVertex paths v)).ConnectedComponent) :
    (pieceIncidences (incidenceVertexCutBranchPaths paths v c) univ).map
        (incidenceRectangleEmbedding (incidenceVertexCutBranchVertices paths v c)
          (incidenceComponentRows (omitIncidenceVertex paths v) c)) =
      (pieceIncidences paths univ).filter (fun a => a.1 ∈ incidenceComponentRows (omitIncidenceVertex paths v) c) := by
  classical
  rw [incidenceVertexCutBranchPaths, pieceIncidences_restrictListPaths_map]
  ext ⟨i,w⟩
  simp only [mem_filter]
  constructor
  · rintro ⟨on,row,_⟩
    exact ⟨on,row⟩
  · rintro ⟨on,row⟩
    have present := (mem_pieceIncidences.mp on).2
    have component := (mem_filter.mp row).2
    refine ⟨on,row,mem_reattachPartitionEndpoint.mpr ?_⟩
    by_cases vertex : w = v
    · exact Or.inr ⟨vertex,⟨i,row,vertex ▸ present⟩⟩
    · have adjacent : (pathIncidenceGraph (omitIncidenceVertex paths v)).Adj (.inr w) (.inl i) := by
        change w ∈ omitIncidenceVertex paths v i
        simp [omitIncidenceVertex,present,vertex]
      exact Or.inl ⟨vertex,(SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj adjacent).trans component⟩

/-- Vertex-cut branches preserve incidence mass and the row budget.
Each branch may debit one vertex to account for reusing the cut vertex. -/
theorem incidenceVertexCutBranch_accounting {n p : ℕ} (paths : Fin p → List (Fin n))
    (v : Fin n) (simple : ∀ i, (paths i).Nodup) :
    (∑ c, (incidenceComponentRows (omitIncidenceVertex paths v) c).card) = p ∧
      (∑ c, ((incidenceVertexCutBranchVertices paths v c).card - 1)) ≤ n - 1 ∧
      (∑ c, ∑ i, (incidenceVertexCutBranchPaths paths v c i).length) = ∑ i, (paths i).length := by
  classical
  refine ⟨(incidenceComponentPaths_sums (omitIncidenceVertex paths v)).2.1,?_,?_⟩
  · simpa only [incidenceVertexCutBranchVertices,Fintype.card_fin] using
      reattachPartitionEndpoint_debit
        (fun w => (pathIncidenceGraph (omitIncidenceVertex paths v)).connectedComponentMk (.inr w)) v
        (fun c => ∃ i ∈ incidenceComponentRows (omitIncidenceVertex paths v) c, v ∈ paths i)
  · calc
      _ = ∑ c, #((pieceIncidences paths univ).filter (fun a =>
          a.1 ∈ incidenceComponentRows (omitIncidenceVertex paths v) c)) := by
        apply sum_congr rfl
        intro c _
        rw [← incidenceVertexCutBranch_cells, card_map]
        have simpleBranch (i : incidenceComponentRows (omitIncidenceVertex paths v) c) :
            (incidenceVertexCutBranchPaths paths v c i).Nodup :=
          restrictListPath_nodup (simple i.val) _
        exact (pieceIncidences_card simpleBranch univ).symm
      _ = (pieceIncidences paths univ).card := by
        simpa [incidenceComponentRows] using sum_card_fiberwise_eq_card_filter (pieceIncidences paths univ) univ
          (fun a => (pathIncidenceGraph (omitIncidenceVertex paths v)).connectedComponentMk (.inl a.1))
      _ = _ := pieceIncidences_card simple univ

private def incidenceRectangleNodes {n p : ℕ} (A : Finset (Fin n)) (B : Finset (Fin p)) :
    Set (Fin p ⊕ Fin n) :=
  {x | Sum.elim (fun i => i ∈ B) (fun v => v ∈ A) x}

private theorem incidenceRectangle_connected_of_induce {n p : ℕ} (paths : Fin p → List (Fin n))
    (A : Finset (Fin n)) (B : Finset (Fin p))
    (connected : ((pathIncidenceGraph paths).induce (incidenceRectangleNodes A B)).Connected) :
    (pathIncidenceGraph (restrictListPaths paths A B)).Connected := by
  let e : incidenceRectangleNodes A B ≃ (↥B ⊕ ↥A) := Equiv.subtypeSum
  let iso : pathIncidenceGraph (restrictListPaths paths A B) ≃g
      (pathIncidenceGraph paths).induce (incidenceRectangleNodes A B) :=
    { toEquiv := e.symm
      map_rel_iff' := by
        rintro (i|v) (j|w)
        · rfl
        · change w.val ∈ paths i.val ↔ w ∈ restrictListPaths paths A B i
          exact mem_restrictListPath.symm
        · change v.val ∈ paths j.val ↔ v ∈ restrictListPaths paths A B j
          exact mem_restrictListPath.symm
        · rfl }
  exact iso.connected_iff.mpr connected

private theorem connected_induce_reattach {A : Type*} {G : SimpleGraph A} {s : Set A}
    {root neighbor : A} (connected : (G.induce s).Connected)
    (there : neighbor ∈ s) (adjacent : G.Adj root neighbor) :
    (G.induce (insert root s)).Connected := by
  have one : (G.induce ({root} : Set A)).Preconnected := SimpleGraph.Preconnected.of_subsingleton
  have linked := SimpleGraph.connected_induce_union one connected.preconnected
    (Set.mem_singleton root) there adjacent
  simpa only [Set.singleton_union] using linked

/-- The incidence graph of a row-cut branch is connected, except for the
omitted row's own isolated component, which supplies no branch. -/
theorem incidenceRowCutBranchPaths_connected {n p : ℕ} (paths : Fin p → List (Fin n)) (r : Fin p)
    (c : (pathIncidenceGraph (omitIncidenceRow paths r)).ConnectedComponent)
    (outside : (Sum.inl r : Fin p ⊕ Fin n) ∉ c.supp) :
    (pathIncidenceGraph (incidenceRowCutBranchPaths paths r c)).Connected := by
  classical
  let cut := omitIncidenceRow paths r
  let A := incidenceComponentVertices cut c
  let B := incidenceRowCutBranchRows paths r c
  have sub : pathIncidenceGraph cut ≤ pathIncidenceGraph paths := by
    rintro (i|v) (j|w) on
    · exact on
    · by_cases same : i = r
      · simp [pathIncidenceGraph,cut,omitIncidenceRow,same] at on
      · simpa [pathIncidenceGraph,cut,omitIncidenceRow,same] using on
    · by_cases same : j = r
      · simp [pathIncidenceGraph,cut,omitIncidenceRow,same] at on
      · simpa [pathIncidenceGraph,cut,omitIncidenceRow,same] using on
    · exact on
  have old : ((pathIncidenceGraph paths).induce c.supp).Connected :=
    c.connected_toSimpleGraph.mono (fun _ _ on => sub on)
  apply incidenceRectangle_connected_of_induce paths A B
  by_cases touch : ((paths r).toFinset ∩ A).Nonempty
  · have nodes : incidenceRectangleNodes A B = insert (.inl r) c.supp := by
      ext x
      cases x with
      | inl i =>
        change i ∈ B ↔ Sum.inl i ∈ insert (Sum.inl r) c.supp
        by_cases same : i = r
        · simp [B,cut,incidenceRowCutBranchRows,mem_reattachPartitionEndpoint,same,touch,A]
        · simp [B,incidenceRowCutBranchRows,mem_reattachPartitionEndpoint,same]
      | inr v =>
        change v ∈ A ↔ Sum.inr v ∈ insert (Sum.inl r) c.supp
        simp [A,cut,mem_incidenceComponentVertices]
    rw [nodes]
    obtain ⟨v,here⟩ := touch
    obtain ⟨on,vertex⟩ := mem_inter.mp here
    exact connected_induce_reattach old (mem_incidenceComponentVertices.mp vertex) (List.mem_toFinset.mp on)
  · have nodes : incidenceRectangleNodes A B = c.supp := by
      ext x
      cases x with
      | inl i =>
        change i ∈ B ↔ Sum.inl i ∈ c.supp
        by_cases same : i = r
        · simp [B,cut,incidenceRowCutBranchRows,mem_reattachPartitionEndpoint,same,touch,A,outside]
        · simp [B,cut,incidenceRowCutBranchRows,mem_reattachPartitionEndpoint,same,touch,A]
      | inr v => exact mem_incidenceComponentVertices
    rw [nodes]
    exact old

/-- The incidence graph of a vertex-cut branch is connected, except for
the omitted vertex's own isolated component. -/
theorem incidenceVertexCutBranchPaths_connected {n p : ℕ} (paths : Fin p → List (Fin n)) (v : Fin n)
    (c : (pathIncidenceGraph (omitIncidenceVertex paths v)).ConnectedComponent)
    (outside : (Sum.inr v : Fin p ⊕ Fin n) ∉ c.supp) :
    (pathIncidenceGraph (incidenceVertexCutBranchPaths paths v c)).Connected := by
  classical
  let cut := omitIncidenceVertex paths v
  let A := incidenceVertexCutBranchVertices paths v c
  let B := incidenceComponentRows cut c
  have sub : pathIncidenceGraph cut ≤ pathIncidenceGraph paths := by
    rintro (i|x) (j|y) on
    · exact on
    · exact (List.mem_filter.mp on).1
    · exact (List.mem_filter.mp on).1
    · exact on
  have old : ((pathIncidenceGraph paths).induce c.supp).Connected :=
    c.connected_toSimpleGraph.mono (fun _ _ on => sub on)
  apply incidenceRectangle_connected_of_induce paths A B
  by_cases touch : ∃ i ∈ B, v ∈ paths i
  · have nodes : incidenceRectangleNodes A B = insert (.inr v) c.supp := by
      ext x
      cases x with
      | inl i =>
        change i ∈ B ↔ Sum.inl i ∈ insert (Sum.inr v) c.supp
        simp [B,cut,mem_incidenceComponentRows]
      | inr w =>
        change w ∈ A ↔ Sum.inr w ∈ insert (Sum.inr v) c.supp
        by_cases same : w = v
        · simp [A,incidenceVertexCutBranchVertices,mem_reattachPartitionEndpoint,same,touch,B,cut]
        · simp [A,incidenceVertexCutBranchVertices,mem_reattachPartitionEndpoint,same]
    rw [nodes]
    obtain ⟨i,on,neighbor⟩ := touch
    exact connected_induce_reattach old (mem_incidenceComponentRows.mp on) neighbor
  · have nodes : incidenceRectangleNodes A B = c.supp := by
      ext x
      cases x with
      | inl i => exact mem_incidenceComponentRows
      | inr w =>
        change w ∈ A ↔ Sum.inr w ∈ c.supp
        by_cases same : w = v
        · simp [A,incidenceVertexCutBranchVertices,mem_reattachPartitionEndpoint,same,touch,B,cut,outside]
        · simp [A,incidenceVertexCutBranchVertices,mem_reattachPartitionEndpoint,same,touch,B,cut]
    rw [nodes]
    exact old

end OnlineReachabilityPreservers
