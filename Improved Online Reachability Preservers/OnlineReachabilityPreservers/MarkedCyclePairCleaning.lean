import OnlineReachabilityPreservers.IncidenceGirthCleaning

/-! Short projected bridges can collide only when the two marked return
edges of a short cycle pair attach to different copies. -/

namespace OnlineReachabilityPreservers

open SimpleGraph Finset
local notation "Before" => SourceAudit.BeforeIn

/-- If two projected incident edges can start a short disjoint cycle pair,
these edges attach to the same copy of their common endpoint. -/
def KeepsRootedCycleEdgePairs {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G →g H) (L : ℕ) : Prop :=
  ∀ {a b x y}, f a = f b → G.Adj a x → G.Adj b y →
    RootedCycleEdgePair H L (f a) s(f a,f x) s(f b,f y) → a = b

/-- The attachment test implies vertex injectivity on each short cycle of
the split graph. Edge injectivity is required only on occupied edges. -/
theorem KeepsRootedCycleEdgePairs.injOn_cycle {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    {f : G →g H} {L : ℕ} (safe : KeepsRootedCycleEdgePairs f L)
    (edgeInj : Set.InjOn (Sym2.map f) G.edgeSet) {a : A} {w : G.Walk a a}
    (cycle : w.IsCycle) (short : w.length ≤ L) :
    Set.InjOn f {v | v ∈ w.support} := by
  have trail : (w.map f).IsTrail := by
    rw [Walk.isTrail_def,Walk.edges_map]
    apply List.Nodup.map_on _ cycle.isTrail.edges_nodup
    intro e he g hg same
    exact edgeInj (w.edges_subset_edgeSet he) (w.edges_subset_edgeSet hg) same
  have pos : 0 < w.length := lt_of_lt_of_le (by decide : 0 < 3) cycle.three_le_length
  have beforeEnd {v : A} (on : v ∈ w.support) : ∃ i < w.length, w.getVert i = v := by
    obtain ⟨i,eq,fit⟩ := Walk.mem_support_iff_exists_getVert.mp on
    by_cases last : i = w.length
    · subst i
      exact ⟨0,pos,by simpa using eq⟩
    · exact ⟨i,lt_of_le_of_ne fit last,eq⟩
  have between {i j : ℕ} (ij : i < j) (jFit : j < w.length)
      (same : f (w.getVert i) = f (w.getVert j)) :
      w.getVert i = w.getVert j := by
    have iFit := ij.trans jFit
    have jMapped : j < (w.map f).length := by simpa using jFit
    have matchMapped : (w.map f).getVert i = (w.map f).getVert j := by
      simpa only [Walk.getVert_map] using same
    obtain pair := rootedCycleEdgePair_of_revisit trail ij jMapped matchMapped
    simp only [Walk.getElem_edges, Walk.getVert_map, Walk.length_map] at pair
    obtain ⟨x,y,xc,yc,apart,length,ex,ey⟩ := pair
    exact safe same (w.adj_getVert_succ iFit) (w.adj_getVert_succ jFit)
      ⟨x,y,xc,yc,apart,length.trans short,ex,ey⟩
  intro x hx y hy same
  obtain ⟨i,iFit,rfl⟩ := beforeEnd hx
  obtain ⟨j,jFit,rfl⟩ := beforeEnd hy
  rcases lt_trichotomy i j with earlier | equal | later
  · exact between earlier jFit same
  · exact congrArg w.getVert equal
  · exact (between later iFit same.symm).symm


private theorem bridge_incidence_walk_isCycle {J W : Type*} [DecidableEq W]
    {pieces : J → List W} {d : ℕ} (b : Bridge (Before pieces) d)
    (w : (pathIncidenceGraph pieces).Walk (.inr (b.vertex 0)) (.inr (b.vertex 0)))
    (length : w.length = 2*(d+2)) (vertices : ∀ i, Sum.inr (b.vertex i) ∈ w.support)
    (arcs : ∀ i, Sum.inl (b.arc i) ∈ w.support) (river : Sum.inl b.river ∈ w.support) : w.IsCycle := by
  classical
  let slots : Fin (d+2) → J := Fin.snoc b.arc b.river
  have slotInj : Function.Injective slots :=
    Fin.snoc_injective_of_injective b.distinctArcs (fun ⟨i,hi⟩ => b.river_ne_arc i hi.symm)
  let nodes : Fin (d+2) ⊕ Fin (d+2) → J ⊕ W :=
    Sum.elim (Sum.inl ∘ slots) (Sum.inr ∘ b.vertex)
  have nodeInj : Function.Injective nodes := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (slotInj (Sum.inl.inj eq))
    · cases eq
    · cases eq
    · exact congrArg Sum.inr (b.distinctVertices (Sum.inr.inj eq))
  have slotMem (i : Fin (d+2)) : Sum.inl (slots i) ∈ w.support := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [slots] using river
    · simpa [slots] using arcs j
  have allMem (i) : nodes i ∈ w.support := by
    cases i with
    | inl i => exact slotMem i
    | inr i => exact vertices i
  have size : w.support.dropLast.length = w.length := by
    simp only [List.length_dropLast, Walk.length_support, Nat.add_sub_cancel]
  have pos : 0 < w.length := by omega
  have keep {a : J ⊕ W} (on : a ∈ w.support) : a ∈ w.support.dropLast := by
    obtain ⟨i,eq,fit⟩ := Walk.mem_support_iff_exists_getVert.mp on
    have before : ∃ j < w.length, w.getVert j = a := by
      by_cases last : i = w.length
      · subst i
        exact ⟨0,pos,by simpa using eq⟩
      · exact ⟨i,lt_of_le_of_ne fit last,eq⟩
    obtain ⟨j,jFit,eq⟩ := before
    exact List.mem_iff_getElem.mpr ⟨j,by rwa [size],
      (List.getElem_dropLast _).trans ((w.getVert_eq_support_getElem jFit.le).symm.trans eq)⟩
  let embed : Fin (d+2) ⊕ Fin (d+2) → w.support.dropLast.toFinset :=
    fun i => ⟨nodes i,List.mem_toFinset.mpr (keep (allMem i))⟩
  have ample := Fintype.card_le_of_injective embed (fun _ _ same => nodeInj (congrArg Subtype.val same))
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at ample
  have cards : w.support.dropLast.toFinset.card = w.support.dropLast.length :=
    (List.toFinset_card_le _).antisymm (by rw [size,length]; omega)
  have noDup : w.support.dropLast.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp cards
  have tailNodup : w.tail.support.Nodup := by
    simp only [Walk.tail, Walk.drop_support_eq_support_drop_min,
      min_eq_left (Nat.succ_le_of_lt pos), List.drop_one]
    exact w.tail_support_perm_dropLast_support.nodup_iff.mpr noDup
  have isCycle : w.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨Walk.IsPath.mk' tailNodup,by omega⟩
  exact isCycle

/-- The alternating incidence walk of a bridge is a simple cycle. It
covers all corner vertices and all its arc and river rows. -/
theorem Bridge.exists_incidence_cycle {J W : Type*} [DecidableEq W]
    {pieces : J → List W} {d : ℕ} (b : Bridge (Before pieces) d) :
    ∃ w : (pathIncidenceGraph pieces).Walk (.inr (b.vertex 0)) (.inr (b.vertex 0)),
      w.IsCycle ∧ w.length = 2 * (d+2) ∧
      (∀ i, Sum.inr (b.vertex i) ∈ w.support) ∧
      (∀ i, Sum.inl (b.arc i) ∈ w.support) ∧ Sum.inl b.river ∈ w.support := by
  obtain ⟨w,length,vertices,arcs,river⟩ := b.exists_incidence_closed_walk
  exact ⟨w,bridge_incidence_walk_isCycle b w length vertices arcs river,length,vertices,arcs,river⟩

/-- The simple incidence cycle uses both edges of each bridge comparison. -/
theorem Bridge.exists_incidence_cycle_with_steps {J W : Type*} [DecidableEq W]
    {pieces : J → List W} {d : ℕ} (b : Bridge (Before pieces) d) :
    ∃ w : (pathIncidenceGraph pieces).Walk (.inr (b.vertex 0)) (.inr (b.vertex 0)),
      w.IsCycle ∧ w.length = 2*(d+2) ∧
      (∀ i, s(Sum.inl (b.arc i),Sum.inr (b.vertex i.castSucc)) ∈ w.edges ∧
        s(Sum.inl (b.arc i),Sum.inr (b.vertex i.succ)) ∈ w.edges) ∧
      s(Sum.inl b.river,Sum.inr (b.vertex 0)) ∈ w.edges ∧
      s(Sum.inl b.river,Sum.inr (b.vertex (Fin.last (d+1)))) ∈ w.edges := by
  obtain ⟨w,length,vertices,arcs,river,arcEdges,riverFirst,riverLast⟩ := b.exists_incidence_closed_walk_with_steps
  exact ⟨w,bridge_incidence_walk_isCycle b w length vertices arcs river,length,arcEdges,riverFirst,riverLast⟩

/-- Ordered splitting preserves either bridge exclusion when short
rooted cycle pairs cannot attach to distinct copies at their root. -/
theorem localOrderAdmissible_of_marked_cycle_pair_projection
    {I J V W : Type*} [LinearOrder I] [LinearOrder J] [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {pieces : J → List W} {k : ℕ} {half : Bool}
    (allowed : localOrderAdmissible half k paths)
    (parent : J → I) (project : W → V) (ordered : Monotone parent)
    (members : ∀ {i x}, x ∈ pieces i → project x ∈ paths (parent i))
    (incidences : ∀ {i j x y}, x ∈ pieces i → y ∈ pieces j → parent i = parent j →
      project x = project y → i = j ∧ x = y)
    (steps : ∀ {i x y}, Before pieces i x y → Before paths (parent i) (project x) (project y))
    (safe : KeepsRootedCycleEdgePairs (pathIncidenceGraph_hom parent project (fun {_ _} => members)) (2*k)) :
    localOrderAdmissible half k pieces := by
  let f := pathIncidenceGraph_hom parent project (fun {_ _} => members)
  have edgeInj := pathIncidenceGraph_hom_edge_injective parent project
    (fun {_ _} => members) (fun {_ _ _ _} => incidences)
  have labels {d : ℕ} (fit : d+2 ≤ k) (b : Bridge (Before pieces) d) :
      Function.Injective (project ∘ b.vertex) ∧ Function.Injective (parent ∘ b.arc) ∧
        (∀ i, parent b.river ≠ parent (b.arc i)) := by
    obtain ⟨w,cycle,len,vertices,arcs,river⟩ := b.exists_incidence_cycle
    have inj : Set.InjOn f {v | v ∈ w.support} :=
      safe.injOn_cycle edgeInj cycle (len.trans_le (Nat.mul_le_mul_left 2 fit))
    refine ⟨?_, ?_, ?_⟩
    · intro i j eq
      exact b.distinctVertices (Sum.inr.inj (inj (vertices i) (vertices j) (congrArg Sum.inr eq)))
    · intro i j eq
      exact b.distinctArcs (Sum.inl.inj (inj (arcs i) (arcs j) (congrArg Sum.inl eq)))
    · intro i eq
      exact b.river_ne_arc i (Sum.inl.inj (inj river (arcs i) (congrArg Sum.inl eq)))
  let lift {d : ℕ} (fit : d+2 ≤ k) (b : Bridge (Before pieces) d) : Bridge (Before paths) d :=
    ⟨project ∘ b.vertex,parent ∘ b.arc,parent b.river,(labels fit b).1,(labels fit b).2.1,
      (labels fit b).2.2,steps b.riverStep,fun i => steps (b.arcStep i)⟩
  cases half
  · intro d fit
    exact ⟨fun b => (allowed fit).false (lift fit b)⟩
  · intro d fit b earlier
    let original := lift fit b
    have strict : original.arc (Fin.last d) < original.river :=
      lt_of_le_of_ne (ordered earlier.le) (original.river_ne_arc _).symm
    exact allowed fit original strict


/-- No marked cycle pair at a row straddles two of its pieces. -/
def MarkedRowSplitSafe {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    (paths : I → List V) (k L : ℕ) : Prop :=
  ∀ (i j : ListBlockIndex paths L) {x y : V},
    i.fst = j.fst → x ∈ splitListPaths paths L i → y ∈ splitListPaths paths L j →
    RootedCycleEdgePair (pathIncidenceGraph paths) (2*k) (.inl i.fst)
      s(Sum.inl i.fst,Sum.inr x) s(Sum.inl j.fst,Sum.inr y) → i = j

/-- For a row split, test only the two incidence edges that would be
assigned to different pieces of the same parent row. -/
theorem splitListPaths_admissible_of_marked_row_cycle_pairs
    {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    {paths : I → List V} {k : ℕ} {half : Bool}
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths) (L : ℕ)
    (together : MarkedRowSplitSafe paths k L) :
    localOrderAdmissible half k (splitListPaths paths L) := by
  let pieces := splitListPaths paths L
  let parent : ListBlockIndex paths L → I := Sigma.fst
  have sub (i : ListBlockIndex paths L) : (pieces i).Sublist (paths (parent i)) := List.filter_sublist
  have members {i x} (on : x ∈ pieces i) : x ∈ paths (parent i) := (sub i).subset on
  have incidences {i j x y} (one : x ∈ pieces i) (two : y ∈ pieces j)
      (row : parent i = parent j) (vertex : x = y) : i = j ∧ x = y := by
    refine ⟨?_,vertex⟩
    by_contra different
    exact splitListPaths_disjoint different row one (vertex.symm ▸ two)
  apply localOrderAdmissible_of_marked_cycle_pair_projection allowed parent id
    (block_parent_mono (fun i => (paths i).toFinset) L)
    (fun {_ _} => members) (fun {_ _ _ _} => incidences)
  · intro i x y step
    exact listBefore_of_sublist (paths := fun j : ListBlockIndex paths L => paths (parent j))
      (simple (parent i)) (sub i) step
  · rintro (i|x) (j|y) a b root aEdge bEdge pair
    · cases a with
      | inl a => exact aEdge.elim
      | inr a =>
        cases b with
        | inl b => exact bEdge.elim
        | inr b =>
          exact congrArg Sum.inl (together i j (Sum.inl.inj root) aEdge bEdge pair)
    · cases root
    · cases root
    · exact congrArg Sum.inr (Sum.inr.inj root)


/-- No marked cycle pair at a vertex straddles two of its copies. -/
def MarkedVertexSplitSafe {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    (paths : I → List V) (k D : ℕ) : Prop :=
  ∀ (x y : ListVertexBlockIndex paths D) {i j : I},
    x.fst = y.fst → x ∈ splitListVertices paths D i → y ∈ splitListVertices paths D j →
    RootedCycleEdgePair (pathIncidenceGraph paths) (2*k) (.inr x.fst)
      s(Sum.inr x.fst,Sum.inl i) s(Sum.inr y.fst,Sum.inl j) → x = y

/-- For a vertex split, test only the two incidence edges that would be
assigned to distinct copies of the same original vertex. -/
theorem splitListVertices_admissible_of_marked_vertex_cycle_pairs
    {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    {paths : I → List V} {k : ℕ} {half : Bool}
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths) (D : ℕ)
    (together : MarkedVertexSplitSafe paths k D) :
    localOrderAdmissible half k (splitListVertices paths D) := by
  let copies := splitListVertices paths D
  let project : ListVertexBlockIndex paths D → V := Sigma.fst
  have members {i x} (on : x ∈ copies i) : project x ∈ paths i := by
    rw [← splitListVertices_project paths D i]
    exact List.mem_map_of_mem on
  have incidences {i j x y} (one : x ∈ copies i) (two : y ∈ copies j)
      (row : i = j) (vertex : project x = project y) : i = j ∧ x = y := by
    subst j
    have mapped : ((copies i).map project).Nodup :=
      (splitListVertices_project paths D i).symm ▸ simple i
    exact ⟨rfl,List.inj_on_of_nodup_map mapped one two vertex⟩
  apply localOrderAdmissible_of_marked_cycle_pair_projection allowed id project monotone_id
    (fun {_ _} => members) (fun {_ _ _ _} => incidences)
  · exact fun {_ _ _} step => splitListVertices_step (simple _) step
  · rintro (i|x) (j|y) a b root aEdge bEdge pair
    · exact congrArg Sum.inl (Sum.inl.inj root)
    · cases root
    · cases root
    · cases a with
      | inr a => exact aEdge.elim
      | inl a =>
        cases b with
        | inr b => exact bEdge.elim
        | inl b =>
          exact congrArg Sum.inr (together x y (Sum.inr.inj root) aEdge bEdge pair)

/-- The marked tests for the degree split and for the ensuing row
split may be checked on their respective input incidence graphs. -/
theorem listRegularizedPaths_admissible_of_marked_cycle_pairs
    {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]
    {paths : I → List V} {k : ℕ} {half : Bool}
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths) (D L : ℕ)
    (degree : MarkedVertexSplitSafe paths k D)
    (length : MarkedRowSplitSafe (splitListVertices paths D) k L) :
    localOrderAdmissible half k (listRegularizedPaths paths D L) :=
  splitListPaths_admissible_of_marked_row_cycle_pairs
    (fun i => splitListVertices_simple paths D i (simple i))
    (splitListVertices_admissible_of_marked_vertex_cycle_pairs simple allowed D degree) L length

/-- The marked tests at the two original widths suffice for all four
original-average caps, both budgets, and one sixteenth of the mass. -/
theorem regularization_list_frozen_of_marked_cycle_pairs {n p k : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (degree : let M := ∑ i, (paths i).length
      MarkedVertexSplitSafe paths k (4*M/n))
    (length : let M := ∑ i, (paths i).length
      MarkedRowSplitSafe (splitListVertices paths (4*M/n)) k (4*M/p))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ localOrderAdmissible half k rows ∧
      M ≤ 16*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length) ≤ M ∧ frozenListCaps n p M rows := by
  let M := ∑ i, (paths i).length
  exact regularization_list_frozen_after_width_blocks_of_mass paths simple
    (listRegularizedPaths_admissible_of_marked_cycle_pairs simple allowed (4*M/n) (4*M/p)
      degree length) hn hp dense long le_rfl (by ring_nf; omega)


/-- At the selected dense rectangles and widths, marked pair tests
also give all four output-average caps and both starting budgets. -/
theorem regularization_list_output_average_of_marked_cycle_pairs {n p k : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (marked : ∀ (A : Finset (Fin n)) (B : Finset (Fin p)),
      let quarter := restrictListPaths paths A B
      let m := ∑ i : B, (quarter i).length
      (∑ i, (paths i).length) ≤ 49*m → 392*max n p < (∑ i, (paths i).length) →
      MarkedVertexSplitSafe quarter k (2*m/n) ∧
        MarkedRowSplitSafe (splitListVertices quarter (2*m/n)) k (2*m/p))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ localOrderAdmissible half k rows ∧
      M ≤ 392*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length) ≤ M ∧ listOutputAverageCaps rows := by
  refine regularization_list_output_average_of_dense_rectangle_splits paths simple half
    ?_ hn hp dense long (by omega) le_rfl
  intro A B quarter m enough large
  have quarterSimple (i : B) : (quarter i).Nodup := restrictListPath_nodup (simple i.val) A
  have quarterAllowed : localOrderAdmissible half k quarter := by
    cases half
    · exact restrictListPaths_fullFree simple allowed A B
    · exact restrictListPaths_halfFree simple allowed A B
  obtain ⟨degree,length⟩ := marked A B enough large
  exact listRegularizedPaths_admissible_of_marked_cycle_pairs quarterSimple quarterAllowed _ _ degree length

end OnlineReachabilityPreservers
