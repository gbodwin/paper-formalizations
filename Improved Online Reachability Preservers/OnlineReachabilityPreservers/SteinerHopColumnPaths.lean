import OnlineReachabilityPreservers.SteinerDistanceHopRounds

/-! Reconstruct an ordered shortest path from one exact hop column. -/

namespace OnlineReachabilityPreservers

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Find the first stored outgoing arc whose destination has the
requested remaining distance. The stored arc order breaks ties. -/
def steinerFindDecreasingArc (arcs : List (V × V)) (column : V → ℕ) (source : V) (remaining : ℕ) :
    Option (V × V) :=
  arcs.find? fun edge => decide (source = edge.1 ∧ column edge.2 = remaining)

/-- At the minimal reachable depth, membership in the next reverse
search layer is equivalent to decreasing the exact distance by one.
Thus the same first arc is selected in any supplied arc order. -/
theorem steinerFindDecreasingArc_eq_findReachIn (arcs : List (V × V)) (source target : V)
    (remaining : ℕ) (sourceDepth : hops arcs.toFinset source target = remaining+1)
    (bounded : remaining+1 ≤ Fintype.card V) :
    steinerFindDecreasingArc arcs (fun vertex => hops arcs.toFinset vertex target) source remaining =
      arcs.find? (fun edge => decide (source = edge.1 ∧ edge.2 ∈ reachIn arcs.toFinset target remaining)) := by
  apply List.find?_congr
  intro edge member
  have threshold := steinerHops_le_iff_reachIn arcs.toFinset edge.2 target (limit := remaining) (by omega)
  rw [decide_eq_decide]
  constructor
  · rintro ⟨start,distance⟩
    exact ⟨start,threshold.mp distance.le⟩
  · rintro ⟨start,reaches⟩
    have present : Edge arcs.toFinset source edge.2 := by
      rw [start]
      exact List.mem_toFinset.mpr member
    have next := threshold.mpr reaches
    have lower := hops_le_edge present (reachIn_sound reaches)
    rw [sourceDepth] at lower
    refine ⟨start,?_⟩
    change hops arcs.toFinset edge.2 target = remaining
    omega

/-- Recover a prescribed number of steps by consulting the same column
at each endpoint. A zero-step success requires the target itself. -/
def steinerPathFromHopColumn (arcs : List (V × V)) (column : V → ℕ) (target : V) :
    ℕ → V → Option (List (V × V))
  | 0,source => if source = target then some [] else none
  | remaining+1,source =>
    (steinerFindDecreasingArc arcs column source remaining).bind fun edge =>
      (steinerPathFromHopColumn arcs column target remaining edge.2).map (edge::·)

private theorem steinerPathFromHopColumn_exact (arcs : List (V × V)) (target : V)
    (depth : ℕ) (source : V) (sourceDepth : hops arcs.toFinset source target = depth)
    (bounded : depth ≤ Fintype.card V) :
    ∃ path, steinerPathFromHopColumn arcs (fun v => hops arcs.toFinset v target) target depth source = some path ∧
      SimpleWalk arcs.toFinset source target path ∧ path.length = depth ∧
        ∀ v ∈ path.map Prod.fst++[target], hops arcs.toFinset v target ≤ depth := by
  induction depth generalizing source with
  | zero =>
    have reaches := (steinerHops_le_iff_reachIn arcs.toFinset source target bounded).mp sourceDepth.le
    have same : source = target := by simpa [reachIn] using reaches
    subst source
    refine ⟨[],by simp [steinerPathFromHopColumn],⟨.nil target,by simp⟩,rfl,?_⟩
    intro vertex member
    have endVertex : vertex = target := by simpa using member
    simp [endVertex]
  | succ remaining ih =>
    let column (v : V) := hops arcs.toFinset v target
    have layer := (steinerHops_le_iff_reachIn arcs.toFinset source target bounded).mp sourceDepth.le
    have existsArc : ∃ edge ∈ arcs, source = edge.1 ∧ edge.2 ∈ reachIn arcs.toFinset target remaining := by
      rcases reachIn_succ.mp layer with earlier | ⟨next,present,reaches⟩
      · have small := (steinerHops_le_iff_reachIn arcs.toFinset source target (limit := remaining) (by omega)).mpr earlier
        omega
      · exact ⟨(source,next),List.mem_toFinset.mp present,rfl,reaches⟩
    cases selected : steinerFindDecreasingArc arcs column source remaining with
    | none =>
      rw [steinerFindDecreasingArc_eq_findReachIn arcs source target remaining sourceDepth bounded] at selected
      obtain ⟨edge,present,passes⟩ := existsArc
      exact ((List.find?_eq_none.mp selected edge present) (decide_eq_true passes)).elim
    | some edge =>
      have exactFind : arcs.find? (fun candidate => decide (source = candidate.1 ∧ column candidate.2 = remaining)) =
          some edge := selected
      have chosen := List.find?_some exactFind
      have present := List.mem_of_find?_eq_some exactFind
      obtain ⟨same,nextDistance⟩ := of_decide_eq_true chosen
      obtain ⟨rest,recovered,walk,length,vertices⟩ := ih edge.2 nextDistance (by omega)
      have graphArc : Edge arcs.toFinset edge.1 edge.2 := List.mem_toFinset.mpr present
      have clean : edge.1 ∉ rest.map Prod.fst++[target] := by
        intro used
        have inner := vertices edge.1 used
        rw [← same,sourceDepth] at inner
        omega
      refine ⟨edge::rest,?_,?_,by simp [length],?_⟩
      · rw [steinerPathFromHopColumn,selected]
        change (steinerPathFromHopColumn arcs column target remaining edge.2).map (edge::·) = _
        rw [recovered]
        rfl
      · obtain ⟨a,b⟩ := edge
        rw [same]
        exact ⟨.cons graphArc walk.1,List.nodup_cons.mpr ⟨clean,walk.2⟩⟩
      · intro v member
        rw [List.map_cons,List.cons_append,List.mem_cons] at member
        rcases member with equal | within
        · rw [equal,← same,sourceDepth]
        · exact (vertices v within).trans (Nat.le_succ _)

/-- A value above the vertex count represents an unreachable pair.
Otherwise one exact column suffices for all steps of reconstruction. -/
def steinerShortestPathFromHopColumn (arcs : List (V × V)) (column : V → ℕ) (source target : V) :
    Option (List (V × V)) :=
  if column source ≤ Fintype.card V then steinerPathFromHopColumn arcs column target (column source) source
  else none

/-- The exact hop column produces a simple shortest path on a reachable
pair, including the empty path on the diagonal. It reports failure
for an unreachable pair. -/
theorem steinerShortestPathFromHopColumn_spec (arcs : List (V × V)) (column : V → ℕ)
    (source target : V) (exactColumn : ∀ v, column v = hops arcs.toFinset v target) :
    let out := steinerShortestPathFromHopColumn arcs column source target
    (out = none ∧ ¬ Reach arcs.toFinset source target) ∨
      ∃ path, out = some path ∧ SimpleWalk arcs.toFinset source target path ∧
        path.length = hops arcs.toFinset source target ∧
        ∀ earlier < path.length, source ∉ reachIn arcs.toFinset target earlier := by
  have shape : column = fun v => hops arcs.toFinset v target := funext exactColumn
  subst column
  by_cases reachable : Reach arcs.toFinset source target
  · have fits := (hops_spec reachable).1
    obtain ⟨path,found,walk,length,_⟩ := steinerPathFromHopColumn_exact arcs target
      (hops arcs.toFinset source target) source rfl fits
    refine Or.inr ⟨path,?_,walk,length,?_⟩
    · simpa [steinerShortestPathFromHopColumn,fits] using found
    · intro earlier small reached
      have smaller := (steinerHops_le_iff_reachIn arcs.toFinset source target (limit := earlier) (by omega)).mpr reached
      omega
  · have tooFar : ¬ hops arcs.toFinset source target ≤ Fintype.card V :=
      fun fits => reachable ((hops_le_vertices_iff arcs.toFinset source target).mp fits)
    exact Or.inl ⟨by simp [steinerShortestPathFromHopColumn,tooFar],reachable⟩

/-- The column produced by one relaxation round per vertex can be used
unchanged for the ordered path reconstruction. -/
theorem steinerShortestPathFromHopColumn_rounds (arcs : List (V × V)) (source target : V) :
    steinerShortestPathFromHopColumn arcs
      (fun v => steinerDistanceHopRounds arcs.toFinset (Fintype.card V) (v,target)) source target =
    steinerShortestPathFromHopColumn arcs (fun v => hops arcs.toFinset v target) source target := by
  exact congrArg (fun column => steinerShortestPathFromHopColumn arcs column source target)
    (funext fun v => steinerDistanceHopRounds_exact arcs.toFinset (v,target))

end OnlineReachabilityPreservers
