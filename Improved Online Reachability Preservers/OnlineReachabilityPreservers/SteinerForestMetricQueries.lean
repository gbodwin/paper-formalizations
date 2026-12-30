import OnlineReachabilityPreservers.SteinerUnaryMetricPriceMachine

/-! An indexed forest link needs only the directed hop queries of a single history and its price. -/

namespace OnlineReachabilityPreservers

open Finset

private theorem heightForestVertex_copy {V : Type*} {h : ℕ} (v : HeightForestVertex V h) :
    heightCopy (heightForestRoot v) (heightForestSide v) (heightForestHistory v) = v := rfl

variable {V : Type*} [LinearOrder V] [Fintype V] {h : ℕ}

local instance : DecidableEq (ForestNetworkVertex V h) :=
  (inferInstance : LinearOrder (ForestNetworkVertex V h)).toDecidableEq

private theorem forestEdge_local (G : Arcs V) (arc : HeightForestVertex V h × HeightForestVertex V h) :
    let left := arc.1
    let right := arc.2
    let root := heightForestRoot left
    let x := heightForestHistory left
    let y := heightForestHistory right
    arc ∈ heightForest G h ↔ root = heightForestRoot right ∧
      ((heightForestSide left = false ∧ heightForestSide right = false ∧ x.val ≠ [] ∧
          y = heightParent x ∧ heightHistoryValid G root x) ∨
        (heightForestSide left = true ∧ heightForestSide right = true ∧ y.val ≠ [] ∧
          x = heightParent y ∧ heightHistoryValid (reverseArcs G) root y) ∨
        (heightForestSide left = false ∧ heightForestSide right = true ∧ x = heightRoot ∧ y = heightRoot)) := by
  dsimp only
  constructor
  · intro member
    obtain ⟨root,_,joined⟩ := mem_biUnion.mp member
    rcases mem_union.mp joined with together | center
    · rcases mem_union.mp together with inward | outward
      · obtain ⟨e,inside,rfl⟩ := mem_map.mp inward
        obtain ⟨nonempty,chain,parent⟩ := (inwardHeightTree_edge_iff (G := G) (root := root)).mp inside
        exact ⟨rfl,Or.inl ⟨rfl,rfl,nonempty,parent,chain⟩⟩
      · obtain ⟨e,inside,rfl⟩ := mem_map.mp outward
        obtain ⟨nonempty,chain,parent⟩ := (inwardHeightTree_edge_iff (G := reverseArcs G) (root := root)).mp
          (edge_reverseArcs.mp inside)
        exact ⟨rfl,Or.inr (Or.inl ⟨rfl,rfl,nonempty,parent,chain⟩)⟩
    · obtain rfl := mem_singleton.mp center
      exact ⟨rfl,Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩)⟩
  · rintro ⟨same,inward | outward | center⟩
    all_goals apply mem_biUnion.mpr
    all_goals refine ⟨heightForestRoot arc.1,mem_univ _,?_⟩
    · obtain ⟨left,right,nonempty,parent,chain⟩ := inward
      apply mem_union_left
      apply mem_union_left
      refine mem_map.mpr ⟨(heightForestHistory arc.1,heightForestHistory arc.2),?_,?_⟩
      · exact inwardHeightTree_edge_iff.mpr ⟨nonempty,chain,parent⟩
      · apply Prod.ext
        · change heightCopy (heightForestRoot arc.1) false (heightForestHistory arc.1) = arc.1
          rw [← left,heightForestVertex_copy]
        · change heightCopy (heightForestRoot arc.1) false (heightForestHistory arc.2) = arc.2
          rw [same,← right,heightForestVertex_copy]
    · obtain ⟨left,right,nonempty,parent,chain⟩ := outward
      apply mem_union_left
      apply mem_union_right
      refine mem_map.mpr ⟨(heightForestHistory arc.1,heightForestHistory arc.2),?_,?_⟩
      · exact edge_reverseArcs.mpr (inwardHeightTree_edge_iff.mpr ⟨nonempty,chain,parent⟩)
      · apply Prod.ext
        · change heightCopy (heightForestRoot arc.1) true (heightForestHistory arc.1) = arc.1
          rw [← left,heightForestVertex_copy]
        · change heightCopy (heightForestRoot arc.1) true (heightForestHistory arc.2) = arc.2
          rw [same,← right,heightForestVertex_copy]
    · obtain ⟨left,right,start,finish⟩ := center
      apply mem_union_right
      apply mem_singleton.mpr
      symm
      apply Prod.ext
      · change heightCopy (heightForestRoot arc.1) false heightRoot = arc.1
        rw [← start,← left,heightForestVertex_copy]
      · change heightCopy (heightForestRoot arc.1) true heightRoot = arc.2
        rw [same,← finish,← right,heightForestVertex_copy]

/-- Query consecutive history labels in the direction used by the forest side. -/
def forestHistoryLinkQueries (outward : Bool) (root : V) : List V → List (V × V)
  | [] => []
  | child::rest =>
    (if outward then (root,child) else (child,root))::forestHistoryLinkQueries outward child rest

omit [LinearOrder V] [Fintype V] in
theorem forestHistoryLinkQueries_length (outward : Bool) (root : V) (history : List V) :
    (forestHistoryLinkQueries outward root history).length = history.length := by
  induction history generalizing root with
  | nil => rfl
  | cons child rest ih => simp only [forestHistoryLinkQueries,List.length_cons,ih]

private theorem forestHistoryLinkQueries_inward (G : Arcs V) (root : V) (history : List V) :
    (∀ e ∈ forestHistoryLinkQueries false root history, Reach G e.1 e.2) ↔
      (root::history).IsChain fun parent child => child ∈ reaches G parent := by
  induction history generalizing root with
  | nil => simp [forestHistoryLinkQueries]
  | cons child rest ih =>
    simp only [forestHistoryLinkQueries,Bool.false_eq_true,ite_false,List.forall_mem_cons,List.isChain_cons_cons,mem_reaches,ih]

private theorem forestHistoryLinkQueries_outward (G : Arcs V) (root : V) (history : List V) :
    (∀ e ∈ forestHistoryLinkQueries true root history, Reach G e.1 e.2) ↔
      (root::history).IsChain fun parent child => child ∈ reaches (reverseArcs G) parent := by
  induction history generalizing root with
  | nil => simp [forestHistoryLinkQueries]
  | cons child rest ih =>
    simp only [forestHistoryLinkQueries,ite_true,List.forall_mem_cons,List.isChain_cons_cons,mem_reaches,reach_reverseArcs,ih]

/-- Test the graph-independent shape and expose just the history queries it requires. -/
def forestMetricLinkQueries (arc : HeightForestVertex V h × HeightForestVertex V h) : Option (List (V × V)) :=
  let left := arc.1
  let right := arc.2
  let root := heightForestRoot left
  let x := heightForestHistory left
  let y := heightForestHistory right
  if root = heightForestRoot right then
    if heightForestSide left = false ∧ heightForestSide right = false ∧ x.val ≠ [] ∧ y = heightParent x then
      some (forestHistoryLinkQueries false root x.val)
    else if heightForestSide left = true ∧ heightForestSide right = true ∧ y.val ≠ [] ∧ x = heightParent y then
      some (forestHistoryLinkQueries true root y.val)
    else if heightForestSide left = false ∧ heightForestSide right = true ∧ x = heightRoot ∧ y = heightRoot then
      some []
    else none
  else none

omit [Fintype V] in
/-- A candidate tests at most the fixed forest height's number of history transfers. -/
theorem forestMetricLinkQueries_length_le (arc : HeightForestVertex V h × HeightForestVertex V h)
    {queries : List (V × V)} (selected : forestMetricLinkQueries arc = some queries) : queries.length ≤ h := by
  unfold forestMetricLinkQueries at selected
  dsimp only at selected
  split at selected
  · split at selected
    · cases selected
      rw [forestHistoryLinkQueries_length]
      exact (heightForestHistory arc.1).property
    · split at selected
      · cases selected
        rw [forestHistoryLinkQueries_length]
        exact (heightForestHistory arc.2).property
      · split at selected
        · cases selected
          exact Nat.zero_le h
        · cases selected
  · cases selected

/-- The history tests give exactly the arcs of the joined metric forest. -/
theorem forestMetricLinkQueries_refines (G : Arcs V) (arc : HeightForestVertex V h × HeightForestVertex V h) :
    arc ∈ heightForest G h ↔ ∃ queries, forestMetricLinkQueries arc = some queries ∧ ∀ e ∈ queries, Reach G e.1 e.2 := by
  have shape := forestEdge_local G arc
  dsimp only at shape
  rw [shape]
  dsimp only [forestMetricLinkQueries]
  by_cases root : heightForestRoot arc.1 = heightForestRoot arc.2
  · simp only [root,ite_true,true_and]
    by_cases inward : heightForestSide arc.1 = false ∧ heightForestSide arc.2 = false ∧
        (heightForestHistory arc.1).val ≠ [] ∧ heightForestHistory arc.2 = heightParent (heightForestHistory arc.1)
    · simp [inward.1,inward.2.1,inward.2.2.1,inward.2.2.2,heightHistoryValid]
      simpa using (forestHistoryLinkQueries_inward G (heightForestRoot arc.2) (heightForestHistory arc.1).val).symm
    · have noInward : ¬(heightForestSide arc.1 = false ∧ heightForestSide arc.2 = false ∧
          (heightForestHistory arc.1).val ≠ [] ∧ heightForestHistory arc.2 = heightParent (heightForestHistory arc.1) ∧
          heightHistoryValid G (heightForestRoot arc.2) (heightForestHistory arc.1)) :=
        fun e => inward ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩
      simp only [inward,ite_false,noInward,false_or]
      by_cases outward : heightForestSide arc.1 = true ∧ heightForestSide arc.2 = true ∧
          (heightForestHistory arc.2).val ≠ [] ∧ heightForestHistory arc.1 = heightParent (heightForestHistory arc.2)
      · simp [outward.1,outward.2.1,outward.2.2.1,outward.2.2.2,heightHistoryValid]
        simpa using (forestHistoryLinkQueries_outward G (heightForestRoot arc.2) (heightForestHistory arc.2).val).symm
      · have noOutward : ¬(heightForestSide arc.1 = true ∧ heightForestSide arc.2 = true ∧
            (heightForestHistory arc.2).val ≠ [] ∧ heightForestHistory arc.1 = heightParent (heightForestHistory arc.2) ∧
            heightHistoryValid (reverseArcs G) (heightForestRoot arc.2) (heightForestHistory arc.2)) :=
          fun e => outward ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩
        simp only [outward,ite_false,noOutward,false_or]
        split <;> simp_all
  · simp [root]


private def forestMetricArcBody (arc : ForestNetworkVertex V h × ForestNetworkVertex V h) :
    HeightForestVertex V h × HeightForestVertex V h :=
  ((ofLex arc.1).2,(ofLex arc.2).2)

/-- The reachability queries for a candidate in the paid and zero-cost forest layer. -/
def forestMetricArcQueries (arc : ForestNetworkVertex V h × ForestNetworkVertex V h) : Option (List (V × V)) :=
  if (ofLex arc.1).1 = 0 ∧ (ofLex arc.2).1 = 0 then forestMetricLinkQueries (forestMetricArcBody arc) else none

/-- A candidate's last query is its original-graph hop price in the directed orientation of the arc. -/
def forestMetricArcEndpoints (arc : ForestNetworkVertex V h × ForestNetworkVertex V h) : V × V :=
  (heightForestLabel (forestMetricArcBody arc).1,heightForestLabel (forestMetricArcBody arc).2)

private theorem mem_copied_heightForest_iff (G : Arcs V) (arc : ForestNetworkVertex V h × ForestNetworkVertex V h) :
    arc ∈ (heightForest G h).map (forestNetworkCopy.prodMap forestNetworkCopy) ↔
      ((ofLex arc.1).1 = 0 ∧ (ofLex arc.2).1 = 0) ∧ forestMetricArcBody arc ∈ heightForest G h := by
  constructor
  · intro member
    obtain ⟨e,inside,rfl⟩ := mem_map.mp member
    exact ⟨⟨rfl,rfl⟩,inside⟩
  · rintro ⟨⟨left,right⟩,inside⟩
    refine mem_map.mpr ⟨forestMetricArcBody arc,inside,?_⟩
    apply Prod.ext
    · change toLex (0,(ofLex arc.1).2) = arc.1
      rw [← left]
      rfl
    · change toLex (0,(ofLex arc.2).2) = arc.2
      rw [← right]
      rfl

omit [Fintype V] in
/-- An accepted shape has at most one history query per level. -/
theorem forestMetricArcQueries_length_le (arc : ForestNetworkVertex V h × ForestNetworkVertex V h)
    {queries : List (V × V)} (selected : forestMetricArcQueries arc = some queries) : queries.length ≤ h := by
  unfold forestMetricArcQueries at selected
  split at selected
  · exact forestMetricLinkQueries_length_le _ selected
  · cases selected

/-- History queries recognize the exact copied forest, including its zero-cost links. -/
theorem forestMetricArcQueries_refines (G : Arcs V) (arc : ForestNetworkVertex V h × ForestNetworkVertex V h) :
    arc ∈ (heightForest G h).map (forestNetworkCopy.prodMap forestNetworkCopy) ↔
      ∃ queries, forestMetricArcQueries arc = some queries ∧ ∀ e ∈ queries, Reach G e.1 e.2 := by
  rw [mem_copied_heightForest_iff]
  by_cases layer : (ofLex arc.1).1 = 0 ∧ (ofLex arc.2).1 = 0
  · simpa only [forestMetricArcQueries,layer,ite_true,true_and] using forestMetricLinkQueries_refines G (forestMetricArcBody arc)
  · simp [forestMetricArcQueries,layer]

/-- Query the shape's history for reachability, then classify the final distance. -/
def forestMetricArcPriceFromHops (read : V × V → ℕ)
    (arc : ForestNetworkVertex V h × ForestNetworkVertex V h) : Option ℕ :=
  match forestMetricArcQueries arc with
  | none => none
  | some tests =>
    if tests.all (fun e => decide (read e ≤ Fintype.card V)) then
      steinerBoundedMetricPrice (Fintype.card V) (some (read (forestMetricArcEndpoints arc)))
    else none

/-- The local lookup returns the original metric price for every forest link and absence otherwise. -/
theorem forestMetricArcPriceFromHops_refines (G : Arcs V) (read : V × V → ℕ)
    (exactHop : ∀ e, read e = hops G e.1 e.2) (arc : ForestNetworkVertex V h × ForestNetworkVertex V h) :
    forestMetricArcPriceFromHops read arc =
      if arc ∈ (heightForest G h).map (forestNetworkCopy.prodMap forestNetworkCopy) then
        some (forestNetworkWeight G arc) else none := by
  let linked := arc ∈ (heightForest G h).map (forestNetworkCopy.prodMap forestNetworkCopy)
  cases selected : forestMetricArcQueries arc with
  | none =>
    have missing : ¬ linked := by
      intro member
      obtain ⟨qs,known,_⟩ := (forestMetricArcQueries_refines G arc).mp member
      rw [selected] at known
      cases known
    change forestMetricArcPriceFromHops read arc = if linked then _ else _
    simp only [forestMetricArcPriceFromHops,selected,missing,ite_false]
  | some tests =>
    have exact : linked ↔ ∀ e ∈ tests, Reach G e.1 e.2 := by
      change arc ∈ _ ↔ _
      rw [forestMetricArcQueries_refines]
      simp only [selected,Option.some.injEq]
      constructor
      · rintro ⟨_,rfl,valid⟩
        exact valid
      · exact fun valid => ⟨tests,rfl,valid⟩
    have checked : tests.all (fun e => decide (read e ≤ Fintype.card V)) = true ↔ linked := by
      rw [List.all_eq_true,exact]
      simp only [decide_eq_true_eq,exactHop,hops_le_vertices_iff]
    change forestMetricArcPriceFromHops read arc = if linked then _ else _
    by_cases present : linked
    · have cap : forestNetworkWeight G arc ≤ Fintype.card V := by
        obtain ⟨e,inside,rfl⟩ := mem_map.mp present
        exact (hops_spec (heightForest_edge_spec inside).2).1
      have price : read (forestMetricArcEndpoints arc) = forestNetworkWeight G arc := exactHop _
      simp only [forestMetricArcPriceFromHops,selected,checked.mpr present,ite_true,present,price,steinerBoundedMetricPrice,
        Option.filter,cap,decide_true]
    · have no : tests.all (fun e => decide (read e ≤ Fintype.card V)) ≠ true := fun passed => present (checked.mp passed)
      simp [forestMetricArcPriceFromHops,selected,no,present]

private theorem mem_filtered_copied_forest_iff (G : Arcs V) (keep : ℕ → Prop) [DecidablePred keep]
    (arc : ForestNetworkVertex V h × ForestNetworkVertex V h) :
    arc ∈ ((heightForest G h).filter (fun e => keep (heightForestWeight G e))).map
      (forestNetworkCopy.prodMap forestNetworkCopy) ↔
    arc ∈ (heightForest G h).map (forestNetworkCopy.prodMap forestNetworkCopy) ∧ keep (forestNetworkWeight G arc) := by
  constructor
  · intro member
    obtain ⟨e,inside,rfl⟩ := mem_map.mp member
    obtain ⟨base,price⟩ := mem_filter.mp inside
    exact ⟨mem_map_of_mem _ base,price⟩
  · rintro ⟨present,price⟩
    obtain ⟨e,inside,rfl⟩ := mem_map.mp present
    exact mem_map_of_mem _ (mem_filter.mpr ⟨inside,price⟩)

/-- Filtering the nonzero classified prices yields exactly the paid forest arcs and their costs. -/
theorem forestMetricArcPaidPrice_refines (G : Arcs V) (read : V × V → ℕ)
    (exactHop : ∀ e, read e = hops G e.1 e.2) (arc : ForestNetworkVertex V h × ForestNetworkVertex V h) :
    (forestMetricArcPriceFromHops read arc).filter (fun price => decide (0 < price)) =
      if arc ∈ forestNetworkPriced G (heightForest G h) then some (forestNetworkWeight G arc) else none := by
  have paid : arc ∈ forestNetworkPriced G (heightForest G h) ↔
      arc ∈ (heightForest G h).map (forestNetworkCopy.prodMap forestNetworkCopy) ∧ 0 < forestNetworkWeight G arc :=
    mem_filtered_copied_forest_iff G (0 < ·) arc
  rw [forestMetricArcPriceFromHops_refines G read exactHop arc]
  by_cases member : arc ∈ (heightForest G h).map (forestNetworkCopy.prodMap forestNetworkCopy)
  · by_cases positive : 0 < forestNetworkWeight G arc <;> simp [Option.filter,member,paid,positive]
  · simp [Option.filter,member,paid]

/-- Selecting classified zero prices yields exactly the always-free forest links. -/
theorem forestMetricArcFreePrice_refines (G : Arcs V) (read : V × V → ℕ)
    (exactHop : ∀ e, read e = hops G e.1 e.2) (arc : ForestNetworkVertex V h × ForestNetworkVertex V h) :
    forestMetricArcPriceFromHops read arc = some 0 ↔ arc ∈ forestNetworkZero G h := by
  have free : arc ∈ forestNetworkZero G h ↔
      arc ∈ (heightForest G h).map (forestNetworkCopy.prodMap forestNetworkCopy) ∧ forestNetworkWeight G arc = 0 :=
    mem_filtered_copied_forest_iff G (· = 0) arc
  rw [forestMetricArcPriceFromHops_refines G read exactHop arc,free]
  by_cases member : arc ∈ (heightForest G h).map (forestNetworkCopy.prodMap forestNetworkCopy) <;> simp [member]

end OnlineReachabilityPreservers
