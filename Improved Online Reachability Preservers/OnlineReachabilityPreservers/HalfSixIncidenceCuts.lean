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

private theorem connected_component_touches_omitted_endpoint {A : Type*} {G H : SimpleGraph A}
    {root : A} (connected : G.Connected)
    (uncut : ∀ ⦃x y⦄, x ≠ root → y ≠ root → G.Adj x y → H.Adj x y)
    (c : H.ConnectedComponent) (outside : root ∉ c.supp) :
    ∃ neighbor ∈ c.supp, G.Adj root neighbor := by
  by_contra! noAttachment
  have closed {x y : A} (inside : x ∈ c.supp) (adjacent : G.Adj x y) : y ∈ c.supp := by
    have xNe : x ≠ root := fun eq => outside (eq ▸ inside)
    by_cases yNe : y = root
    · subst y
      exact (noAttachment x inside adjacent.symm).elim
    · exact c.mem_supp_of_adj_mem_supp inside (uncut xNe yNe adjacent)
  have along {x y : A} (walk : G.Walk x y) : x ∈ c.supp → y ∈ c.supp := by
    induction walk with
    | nil => exact id
    | cons adj _ ih => exact fun inside => ih (closed inside adj)
  obtain ⟨x,here⟩ := c.nonempty_supp
  obtain ⟨walk⟩ := connected.preconnected x root
  exact outside (along walk here)

private theorem incidenceRowCutBranch_touched {n p : ℕ} {paths : Fin p → List (Fin n)}
    (connected : (pathIncidenceGraph paths).Connected) (r : Fin p)
    (c : (pathIncidenceGraph (omitIncidenceRow paths r)).ConnectedComponent)
    (outside : (Sum.inl r : Fin p ⊕ Fin n) ∉ c.supp) :
    ((paths r).toFinset ∩ incidenceComponentVertices (omitIncidenceRow paths r) c).Nonempty := by
  have uncut {x y : Fin p ⊕ Fin n} (left : x ≠ .inl r) (right : y ≠ .inl r)
      (adjacent : (pathIncidenceGraph paths).Adj x y) :
      (pathIncidenceGraph (omitIncidenceRow paths r)).Adj x y := by
    cases x with
    | inl i =>
      cases y with
      | inl j => exact adjacent
      | inr v =>
        have ne : i ≠ r := fun eq => left (congrArg Sum.inl eq)
        simpa [pathIncidenceGraph,omitIncidenceRow,ne] using adjacent
    | inr v =>
      cases y with
      | inl i =>
        have ne : i ≠ r := fun eq => right (congrArg Sum.inl eq)
        simpa [pathIncidenceGraph,omitIncidenceRow,ne] using adjacent
      | inr w => exact adjacent
  obtain ⟨x,on,adjacent⟩ := connected_component_touches_omitted_endpoint connected
    (fun {_ _} => uncut) c outside
  cases x with
  | inl i => exact False.elim adjacent
  | inr v => exact ⟨v,mem_inter.mpr ⟨List.mem_toFinset.mpr adjacent,mem_incidenceComponentVertices.mpr on⟩⟩

private theorem incidenceVertexCutBranch_touched {n p : ℕ} {paths : Fin p → List (Fin n)}
    (connected : (pathIncidenceGraph paths).Connected) (v : Fin n)
    (c : (pathIncidenceGraph (omitIncidenceVertex paths v)).ConnectedComponent)
    (outside : (Sum.inr v : Fin p ⊕ Fin n) ∉ c.supp) :
    ∃ i ∈ incidenceComponentRows (omitIncidenceVertex paths v) c, v ∈ paths i := by
  have uncut {x y : Fin p ⊕ Fin n} (left : x ≠ .inr v) (right : y ≠ .inr v)
      (adjacent : (pathIncidenceGraph paths).Adj x y) :
      (pathIncidenceGraph (omitIncidenceVertex paths v)).Adj x y := by
    cases x with
    | inl i =>
      cases y with
      | inl j => exact adjacent
      | inr w =>
        have ne : w ≠ v := fun eq => right (congrArg Sum.inr eq)
        exact List.mem_filter.mpr ⟨adjacent,decide_eq_true ne⟩
    | inr w =>
      cases y with
      | inl i =>
        have ne : w ≠ v := fun eq => left (congrArg Sum.inr eq)
        exact List.mem_filter.mpr ⟨adjacent,decide_eq_true ne⟩
      | inr z => exact adjacent
  obtain ⟨x,on,adjacent⟩ := connected_component_touches_omitted_endpoint connected
    (fun {_ _} => uncut) c outside
  cases x with
  | inl i => exact ⟨i,mem_incidenceComponentRows.mpr on,adjacent⟩
  | inr w => exact False.elim adjacent

private theorem incidenceRectangle_mass_pos {n p : ℕ} (paths : Fin p → List (Fin n))
    {A : Finset (Fin n)} {B : Finset (Fin p)} {i : Fin p} {v : Fin n}
    (row : i ∈ B) (vertex : v ∈ A) (adjacent : v ∈ paths i) :
    0 < ∑ j : B, (restrictListPaths paths A B j).length := by
  let j : B := ⟨i,row⟩
  have cell : (⟨v,vertex⟩ : A) ∈ restrictListPaths paths A B j := mem_restrictListPath.mpr adjacent
  have pos := List.length_pos_of_mem cell
  exact pos.trans_le (Finset.single_le_sum
    (f := fun k : B => (restrictListPaths paths A B k).length) (fun _ _ => Nat.zero_le _) (mem_univ j))

/-- Every residual component other than the isolated omitted row
contains an incidence of the reattached row in a connected input. -/
theorem incidenceRowCutBranch_mass_positive {n p : ℕ} {paths : Fin p → List (Fin n)}
    (connected : (pathIncidenceGraph paths).Connected) (r : Fin p)
    (c : (pathIncidenceGraph (omitIncidenceRow paths r)).ConnectedComponent)
    (outside : (Sum.inl r : Fin p ⊕ Fin n) ∉ c.supp) :
    0 < ∑ i, (incidenceRowCutBranchPaths paths r c i).length := by
  obtain ⟨v,here⟩ := incidenceRowCutBranch_touched connected r c outside
  obtain ⟨adjacent,vertex⟩ := mem_inter.mp here
  have row : r ∈ incidenceRowCutBranchRows paths r c :=
    mem_reattachPartitionEndpoint.mpr (Or.inr ⟨rfl,⟨v,here⟩⟩)
  exact incidenceRectangle_mass_pos paths row vertex (List.mem_toFinset.mp adjacent)

/-- Every residual component other than the isolated omitted vertex
contains an incidence of the reattached vertex in a connected input. -/
theorem incidenceVertexCutBranch_mass_positive {n p : ℕ} {paths : Fin p → List (Fin n)}
    (connected : (pathIncidenceGraph paths).Connected) (v : Fin n)
    (c : (pathIncidenceGraph (omitIncidenceVertex paths v)).ConnectedComponent)
    (outside : (Sum.inr v : Fin p ⊕ Fin n) ∉ c.supp) :
    0 < ∑ i, (incidenceVertexCutBranchPaths paths v c i).length := by
  obtain ⟨i,row,adjacent⟩ := incidenceVertexCutBranch_touched connected v c outside
  have vertex : v ∈ incidenceVertexCutBranchVertices paths v c :=
    mem_reattachPartitionEndpoint.mpr (Or.inr ⟨rfl,⟨i,row,adjacent⟩⟩)
  exact incidenceRectangle_mass_pos paths row vertex adjacent

private theorem lt_total_of_other_positive {C : Type*} [Fintype C] (mass : C → ℕ)
    {c other : C} (different : other ≠ c) (positive : 0 < mass other) :
    mass c < ∑ b, mass b := by
  classical
  have both : mass c + mass other ≤ ∑ b, mass b := calc
    _ = ∑ b ∈ ({c,other} : Finset C), mass b := by simp [different.symm]
    _ ≤ _ := Finset.sum_le_sum_of_subset (subset_univ _)
  omega

/-- Every positive branch of a proper row cut has strictly smaller mass.
A second residual component is required besides the row's isolated one. -/
theorem incidenceRowCutBranch_mass_lt {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (connected : (pathIncidenceGraph paths).Connected)
    (r : Fin p) (c other : (pathIncidenceGraph (omitIncidenceRow paths r)).ConnectedComponent)
    (different : other ≠ c) (outside : (Sum.inl r : Fin p ⊕ Fin n) ∉ other.supp) :
    (∑ i, (incidenceRowCutBranchPaths paths r c i).length) < ∑ i, (paths i).length := by
  rw [← (incidenceRowCutBranch_accounting paths r simple).2.2]
  exact lt_total_of_other_positive (fun b => ∑ i, (incidenceRowCutBranchPaths paths r b i).length)
    different (incidenceRowCutBranch_mass_positive connected r other outside)

/-- Every positive branch of a proper vertex cut has strictly smaller
mass when a second residual component is present. -/
theorem incidenceVertexCutBranch_mass_lt {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (connected : (pathIncidenceGraph paths).Connected)
    (v : Fin n) (c other : (pathIncidenceGraph (omitIncidenceVertex paths v)).ConnectedComponent)
    (different : other ≠ c) (outside : (Sum.inr v : Fin p ⊕ Fin n) ∉ other.supp) :
    (∑ i, (incidenceVertexCutBranchPaths paths v c i).length) < ∑ i, (paths i).length := by
  rw [← (incidenceVertexCutBranch_accounting paths v simple).2.2]
  exact lt_total_of_other_positive (fun b => ∑ i, (incidenceVertexCutBranchPaths paths v b i).length)
    different (incidenceVertexCutBranch_mass_positive connected v other outside)

private theorem sum_debit_le_total_debit {C : Type*} (cs : Finset C) (sizes : C → ℕ) :
    (∑ c ∈ cs, (sizes c - 1)) ≤ (∑ c ∈ cs, sizes c) - 1 := by
  classical
  induction cs using Finset.induction_on with
  | empty => simp
  | @insert c rest notMem ih =>
    simp only [sum_insert notMem]
    omega

/-- Deducting one available label and one row in every branch does not
increase either debited budget in a row cut. -/
theorem incidenceRowCutBranch_debited_budgets {n p : ℕ}
    (paths : Fin p → List (Fin n)) (r : Fin p) (simple : ∀ i, (paths i).Nodup) :
    (∑ c, ((incidenceComponentVertices (omitIncidenceRow paths r) c).card - 1)) ≤ n - 1 ∧
      (∑ c, ((incidenceRowCutBranchRows paths r c).card - 1)) ≤ p - 1 := by
  have accounting := incidenceRowCutBranch_accounting paths r simple
  exact ⟨(sum_debit_le_total_debit univ
    (fun c => (incidenceComponentVertices (omitIncidenceRow paths r) c).card)).trans_eq
      (congrArg (· - 1) accounting.1),accounting.2.1⟩

/-- Both debited budgets are also nonincreasing under a vertex cut. -/
theorem incidenceVertexCutBranch_debited_budgets {n p : ℕ}
    (paths : Fin p → List (Fin n)) (v : Fin n) (simple : ∀ i, (paths i).Nodup) :
    (∑ c, ((incidenceVertexCutBranchVertices paths v c).card - 1)) ≤ n - 1 ∧
      (∑ c, ((incidenceComponentRows (omitIncidenceVertex paths v) c).card - 1)) ≤ p - 1 := by
  have accounting := incidenceVertexCutBranch_accounting paths v simple
  exact ⟨accounting.2.1,(sum_debit_le_total_debit univ
    (fun c => (incidenceComponentRows (omitIncidenceVertex paths v) c).card)).trans_eq
      (congrArg (· - 1) accounting.1)⟩

private theorem signedExcess_le_of_budget_partition {C : Type*} [Fintype C]
    {n p M : ℕ} (vertices rows mass : C → ℕ) (hp : 0 < p)
    (total : ∑ c, mass c = M)
    (side : ∑ c, vertices c ≤ n) (debit : ∑ c, (rows c - 1) ≤ p - 1) :
    (M : ℤ) - n - p + 1 ≤ ∑ c with 0 < mass c, ((mass c : ℤ) - vertices c - rows c + 1) := by
  classical
  let positive := (univ : Finset C).filter (fun c => 0 < mass c)
  have sameMass : ∑ c ∈ positive, mass c = M := by
    rw [← total]
    unfold positive
    rw [sum_filter]
    apply sum_congr rfl
    intro c _
    by_cases positive : 0 < mass c
    · simp [positive]
    · simp [show mass c = 0 by omega]
  have verticesBound : (∑ c ∈ positive, vertices c) ≤ n :=
    (sum_le_sum_of_subset (subset_univ _)).trans side
  have rowBound : (∑ c ∈ positive, (rows c - 1)) ≤ p - 1 :=
    (sum_le_sum_of_subset (subset_univ _)).trans debit
  have intMass : (∑ c ∈ positive, (mass c : ℤ)) = M := by exact_mod_cast sameMass
  have intVertices : (∑ c ∈ positive, (vertices c : ℤ)) ≤ n := by exact_mod_cast verticesBound
  have intRows : (∑ c ∈ positive, ((rows c - 1 : ℕ) : ℤ)) ≤ ((p - 1 : ℕ) : ℤ) := by
    exact_mod_cast rowBound
  calc
    (M : ℤ) - n - p + 1 ≤ (∑ c ∈ positive, (mass c : ℤ)) -
        (∑ c ∈ positive, (vertices c : ℤ)) - ∑ c ∈ positive, ((rows c - 1 : ℕ) : ℤ) := by
      omega
    _ = ∑ c ∈ positive, ((mass c : ℤ) - vertices c - ((rows c - 1 : ℕ) : ℤ)) := by
      rw [sum_sub_distrib, sum_sub_distrib]
    _ ≤ _ := by
      apply sum_le_sum
      intro c _
      omega

/-- Discarding the empty branches of a row cut preserves the lower
bound on mass minus the two budgets plus one. -/
theorem incidenceRowCutBranch_excess {n p : ℕ} (paths : Fin p → List (Fin n))
    (r : Fin p) (simple : ∀ i, (paths i).Nodup) :
    let mass := fun c => ∑ i, (incidenceRowCutBranchPaths paths r c i).length
    let M := ∑ i, (paths i).length
    (M : ℤ) - n - p + 1 ≤ ∑ c with 0 < mass c, ((mass c : ℤ) -
      (incidenceComponentVertices (omitIncidenceRow paths r) c).card -
      (incidenceRowCutBranchRows paths r c).card + 1) := by
  obtain ⟨vertices,debit,total⟩ := incidenceRowCutBranch_accounting paths r simple
  exact signedExcess_le_of_budget_partition _ _ _ (Nat.zero_lt_of_lt r.isLt) total vertices.le debit

/-- The same signed mass bound holds after a vertex cut. -/
theorem incidenceVertexCutBranch_excess {n p : ℕ} (paths : Fin p → List (Fin n))
    (v : Fin n) (simple : ∀ i, (paths i).Nodup) :
    let mass := fun c => ∑ i, (incidenceVertexCutBranchPaths paths v c i).length
    let M := ∑ i, (paths i).length
    (M : ℤ) - n - p + 1 ≤ ∑ c with 0 < mass c, ((mass c : ℤ) -
      (incidenceVertexCutBranchVertices paths v c).card -
      (incidenceComponentRows (omitIncidenceVertex paths v) c).card + 1) := by
  obtain ⟨rows,debit,total⟩ := incidenceVertexCutBranch_accounting paths v simple
  let mass := fun c => ∑ i, (incidenceVertexCutBranchPaths paths v c i).length
  have swapped := signedExcess_le_of_budget_partition
    (fun c => (incidenceComponentRows (omitIncidenceVertex paths v) c).card)
    (fun c => (incidenceVertexCutBranchVertices paths v c).card) mass
    (Nat.zero_lt_of_lt v.isLt) total rows.le debit
  dsimp only
  rw [show (↑(∑ i, (paths i).length) : ℤ) - n - p + 1 =
    (↑(∑ i, (paths i).length) : ℤ) - p - n + 1 by ring]
  refine swapped.trans_eq (sum_congr rfl ?_)
  intro c _
  ring

end OnlineReachabilityPreservers
