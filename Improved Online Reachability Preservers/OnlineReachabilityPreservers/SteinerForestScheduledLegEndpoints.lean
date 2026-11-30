import OnlineReachabilityPreservers.SteinerUnaryForestScheduledJobChoiceMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphShortestPathMachine
import OnlineReachabilityPreservers.SteinerUnaryCanonicalArcMachine

/-! Labels and canonical original routes for purchased forest legs. -/

namespace OnlineReachabilityPreservers

/-- The parent and child labels are taken in the directed order of the copied leg. -/
def steinerForestScheduledLegEndpoints (coords : SteinerForestSeedLegCoordinates) : ℕ × ℕ :=
  let base := coords.root::coords.labels.dropLast
  let full := coords.root::coords.labels
  let parent := base.getLast (List.cons_ne_nil _ _)
  let child := full.getLast (List.cons_ne_nil _ _)
  if coords.side then (parent,child) else (child,parent)

/-- The last two labels of the decoded history are exactly the labels of the selected copied arc. -/
theorem steinerForestScheduledLegEndpoints_eq {n h : ℕ} (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h) (trial tier : ℕ) :
    let arc := heightForestLegArc root side node
    steinerForestScheduledLegEndpoints ⟨trial,root.val,tier,side,node.val.map Fin.val⟩ =
      ((heightForestLabel arc.1).val,(heightForestLabel arc.2).val) := by
  intro arc
  cases side <;> simp only [arc,steinerForestScheduledLegEndpoints,heightForestLegArc,Bool.false_eq_true,ite_false,ite_true,
    heightForestLabel_copy,heightLabel,heightParent,← List.map_dropLast,← List.map_cons,List.getLast_map]

/-- For an actual scheduled job, the decoded labels give the original directed endpoints. -/
theorem steinerForestScheduledLegEndpoints_original (h : ℕ) {n : ℕ} (G : Arcs (Fin n)) (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestOriginalRoundingJobs h G) :
    let data := steinerForestOriginalRoundingJobData h G job member
    let v := data.2.2
    let arc := heightForestLegArc (heightForestRoot v) (heightForestSide v) (heightForestHistory v)
    steinerForestScheduledLegEndpoints (steinerForestScheduledTierCoordinates h G job member) =
      ((heightForestLabel arc.1).val,(heightForestLabel arc.2).val) := by
  intro data v arc
  exact steinerForestScheduledLegEndpoints_eq (heightForestRoot v) (heightForestSide v) (heightForestHistory v) data.1.val data.2.1.val

private theorem scheduledCanonicalArcSet {n : ℕ} (G : Arcs (Fin n)) : (steinerPresentArcQueries G).toFinset = G := by
  ext edge
  exact List.mem_toFinset.trans (steinerPresentArcQueries_mem G edge)

private theorem scheduledCanonicalArcOrder {n : ℕ} (G : Arcs (Fin n)) : (steinerPresentArcQueries G).Pairwise (fun a b => toLex a < toLex b) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj ordered
  let lex : (Fin n × Fin n) ≃ Fin n ×ₗ Fin n := toLex
  let keys := G.map lex.toEmbedding
  let keyCount : keys.card = G.card := Finset.card_map lex.toEmbedding
  let a : Fin G.card := ⟨i,by simpa only [steinerPresentArcQueries_length] using hi⟩
  let b : Fin G.card := ⟨j,by simpa only [steinerPresentArcQueries_length] using hj⟩
  have first : (steinerPresentArcQueries G)[i] = ((steinerArcIndex G).symm a).val := steinerPresentArcQueries_get G a
  have second : (steinerPresentArcQueries G)[j] = ((steinerArcIndex G).symm b).val := steinerPresentArcQueries_get G b
  rw [first,second]
  change keys.orderEmbOfFin keyCount a < keys.orderEmbOfFin keyCount b
  exact (keys.orderEmbOfFin keyCount).strictMono ordered

private def scheduledDecreasingGraph {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) : Arcs (Fin n) :=
  G.filter (fun edge => hops G edge.2 target < hops G edge.1 target)

private theorem scheduledDecreasingReach {n : ℕ} (G : Arcs (Fin n)) (source target : Fin n) :
    Reach (scheduledDecreasingGraph G target) source target ↔ Reach G source target := by
  let H := scheduledDecreasingGraph G target
  refine ⟨reach_mono (Finset.filter_subset _ _),?_⟩
  intro reachable
  obtain ⟨path,found⟩ := routePath_succeeds.mpr reachable
  change forwardPath H ∅ source target = some path at found
  exact (forwardPath_spec (Finset.empty_subset H) found).1.reachable

private theorem scheduledDecreasingCandidates {n : ℕ} (G : Arcs (Fin n)) (source target : Fin n) (depth : ℕ)
    (sourceDepth : hops G source target = depth+1) (bounded : depth+1 ≤ Fintype.card (Fin n)) (v : Fin n) :
    v ∈ (reaches (scheduledDecreasingGraph G target) target).filter (Edge (scheduledDecreasingGraph G target) source) ↔
      Edge G source v ∧ hops G v target = depth := by
  rw [Finset.mem_filter,mem_reaches,scheduledDecreasingReach]
  change Reach G v target ∧ (source,v) ∈ scheduledDecreasingGraph G target ↔ _
  simp only [scheduledDecreasingGraph,Finset.mem_filter]
  constructor
  · rintro ⟨reach,edge,less⟩
    have step := hops_le_edge edge reach
    exact ⟨edge,by omega⟩
  · rintro ⟨edge,hopsEq⟩
    exact ⟨(hops_le_vertices_iff G v target).mp (by omega),edge,by omega⟩

private theorem scheduledCanonicalNext {n : ℕ} (G : Arcs (Fin n)) (source target : Fin n) (depth : ℕ)
    (sourceDepth : hops G source target = depth+1) (bounded : depth+1 ≤ Fintype.card (Fin n)) :
    nextVertex (scheduledDecreasingGraph G target) ∅ (reaches (scheduledDecreasingGraph G target) target) source =
      (steinerFindDecreasingArc (steinerPresentArcQueries G) (fun v => hops G v target) source depth).map Prod.snd := by
  let H := scheduledDecreasingGraph G target
  let R := reaches H target
  let S := R.filter (Edge H source)
  let arcs := steinerPresentArcQueries G
  let pred (edge : Fin n × Fin n) := decide (source = edge.1 ∧ hops G edge.2 target = depth)
  have candidates (v : Fin n) : v ∈ S ↔ Edge G source v ∧ hops G v target = depth :=
    scheduledDecreasingCandidates G source target depth sourceDepth bounded v
  have noOld : R.filter (Edge (∅ : Arcs (Fin n)) source) = ∅ := by ext v; simp [Edge]
  change (least? (R.filter (Edge (∅ : Arcs (Fin n)) source))).or (least? S) = (arcs.find? pred).map Prod.snd
  rw [noOld,least?_eq_none.mpr rfl,Option.none_or]
  cases found : arcs.find? pred with
  | none =>
    apply least?_eq_none.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v present
    obtain ⟨edge,length⟩ := (candidates v).mp present
    have listed : (source,v) ∈ arcs := (steinerPresentArcQueries_mem G (source,v)).mpr edge
    exact List.find?_eq_none.mp found (source,v) listed (decide_eq_true ⟨rfl,length⟩)
  | some edge =>
    obtain ⟨right,before,after,shape,missed⟩ := List.find?_eq_some_iff_append.mp found
    have qualifies : source = edge.1 ∧ hops G edge.2 target = depth := of_decide_eq_true right
    have listed : edge ∈ arcs := List.mem_of_find?_eq_some found
    have present : edge.2 ∈ S := (candidates edge.2).mpr
      ⟨by rw [qualifies.1]; exact (steinerPresentArcQueries_mem G edge).mp listed,qualifies.2⟩
    have lower (v : Fin n) (member : v ∈ S) : edge.2 ≤ v := by
      obtain ⟨original,length⟩ := (candidates v).mp member
      have memberArc := (steinerPresentArcQueries_mem G (source,v)).mpr original
      change (source,v) ∈ arcs at memberArc
      rw [shape,List.mem_append,List.mem_cons] at memberArc
      rcases memberArc with inBefore|equal|inAfter
      · have holds : pred (source,v) = true := decide_eq_true ⟨rfl,length⟩
        have fails := missed (source,v) inBefore
        rw [holds] at fails
        cases fails
      · exact (congrArg Prod.snd equal).ge
      · have ordered := scheduledCanonicalArcOrder G
        change arcs.Pairwise (fun a b => toLex a < toLex b) at ordered
        rw [shape,List.pairwise_append,List.pairwise_cons] at ordered
        have next := (Prod.Lex.toLex_lt_toLex.mp (ordered.2.1.1 _ inAfter))
        rcases next with earlier|⟨_,later⟩
        · have impossible : edge.1 < source := earlier
          rw [qualifies.1] at impossible
          exact (lt_irrefl _ impossible).elim
        · exact later.le
    obtain ⟨v,least⟩ := least?_some ⟨edge.2,present⟩
    have same : v = edge.2 := le_antisymm (least?_le least present) (lower v (least?_mem least))
    rw [least,same]
    rfl

private theorem scheduledCanonicalPath {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) (depth : ℕ) (source : Fin n)
    (sourceDepth : hops G source target = depth) (fuel : ℕ) (enough : depth ≤ fuel) (bounded : fuel ≤ Fintype.card (Fin n)) :
    steinerPathFromHopColumn (steinerPresentArcQueries G) (fun v => hops G v target) target depth source =
      growFrom (scheduledDecreasingGraph G target) ∅ (reaches (scheduledDecreasingGraph G target) target) target fuel source := by
  induction depth generalizing source fuel with
  | zero =>
    have reaches := (steinerHops_le_iff_reachIn G source target (limit := 0) (Nat.zero_le _)).mp sourceDepth.le
    have equal : source = target := by simpa [reachIn] using reaches
    subst source
    cases fuel <;> simp [steinerPathFromHopColumn,growFrom]
  | succ depth ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have distinct : source ≠ target := by
        intro same
        subst source
        rw [hops_self] at sourceDepth
        omega
      have stepEq := scheduledCanonicalNext G source target depth sourceDepth (enough.trans bounded)
      rw [steinerPathFromHopColumn,growFrom,ite_eq_right distinct,stepEq]
      cases found : steinerFindDecreasingArc (steinerPresentArcQueries G) (fun v => hops G v target) source depth with
      | none => rfl
      | some edge =>
        have hit := List.find?_some (show (steinerPresentArcQueries G).find?
          (fun e => decide (source = e.1 ∧ hops G e.2 target = depth)) = some edge from found)
        obtain ⟨equal,length⟩ := of_decide_eq_true hit
        simp only [Option.map_some,Option.bind_some]
        rw [ih edge.2 length fuel (by omega) (by omega)]
        obtain ⟨left,right⟩ := edge
        change source = left at equal
        subst source
        let tail := growFrom (scheduledDecreasingGraph G target) ∅ (reaches (scheduledDecreasingGraph G target) target) target fuel right
        change tail.map (fun path => (left,right)::path) = tail.bind (fun path => some ((left,right)::path))
        cases tail <;> rfl

/-- Canonical arc order makes the native shortest walk agree with the original tie-breaking rule. -/
theorem steinerShortestPathFromHopColumn_canonical {n : ℕ} (G : Arcs (Fin n)) (source target : Fin n) :
    steinerShortestPathFromHopColumn (steinerPresentArcQueries G) (fun v => hops G v target) source target = routePath G source target := by
  unfold steinerShortestPathFromHopColumn
  split
  · rename_i bound
    exact scheduledCanonicalPath G target _ source rfl _ bound le_rfl
  · rename_i bound
    have unreachable : ¬ Reach G source target := fun reach => bound ((hops_le_vertices_iff G source target).mpr reach)
    cases found : routePath G source target with
    | none => rfl
    | some path => exact (unreachable (routePath_some found).1.reachable).elim

/-- The native shortest-path result on canonical arcs encodes the original path on the same graph. -/
theorem steinerUnaryGraphShortestPathAnswer_canonical {n : ℕ} (G : Arcs (Fin n)) (source target : Fin n) :
    steinerUnaryGraphShortestPathAnswer (steinerPresentArcQueries G) source target =
      encodeSteinerUnaryScoredPathAnswer ((routePath G source target).map (List.map steinerUnaryArcValues)) := by
  rw [steinerUnaryGraphShortestPathAnswer,scheduledCanonicalArcSet,steinerShortestPathFromHopColumn_canonical]

/-- On canonical rows, the polynomial native run returns the same ordered walk as the original expansion. -/
noncomputable def steinerUnaryGraphShortestPathMachine_run_canonical {n : ℕ} (G : Arcs (Fin n)) (source target : Fin n) :
    let input := encodeSteinerUnaryGraphShortestPath (steinerPresentArcQueries G) source target
    Turing.TM2OutputsInTime steinerUnaryGraphShortestPathMachine input
      (some (encodeSteinerUnaryScoredPathAnswer ((routePath G source target).map (List.map steinerUnaryArcValues))))
      (steinerUnaryGraphShortestPathTime input.length) := by
  have native := steinerUnaryGraphShortestPathMachine_run (steinerPresentArcQueries G) source target
  rw [steinerUnaryGraphShortestPathAnswer_canonical] at native
  exact native

/-- The canonical route expands the selected forest leg to exactly its original graph edges. -/
theorem steinerForestScheduledLegCanonicalExpansion {n h : ℕ} (G : Arcs (Fin n)) (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h) :
    let arc := heightForestLegArc root side node
    pathArcs (steinerShortestPathFromHopColumn (steinerPresentArcQueries G) (fun v => hops G v (heightForestLabel arc.2))
      (heightForestLabel arc.1) (heightForestLabel arc.2)) = expandHeightForest G {arc} := by
  intro arc
  rw [steinerShortestPathFromHopColumn_canonical]
  simp [expandHeightForest,expandLabelledLinks]

end OnlineReachabilityPreservers
