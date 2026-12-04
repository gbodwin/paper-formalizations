import OnlineReachabilityPreservers.HalfFiveShiftedTerminalBlocks

/-! Exact feasibility and support costs for shifted half-five degree blocks. -/

namespace OnlineReachabilityPreservers

open Finset

local notation "Before" => SourceAudit.BeforeIn

/-- At one of these sites a shift can rule out a projected half-five pattern. -/
inductive HalfFiveShiftSite
  | terminal | source | firstJoin | returnJoin

section
variable {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]
variable {paths : I → List V} {v : V}

def HalfFiveTerminalPattern.siteVertex (h : HalfFiveTerminalPattern paths v) :
    HalfFiveShiftSite → V
  | .terminal => v
  | .source => h.triangle.vertex 0
  | .firstJoin => h.triangle.vertex 1
  | .returnJoin => h.middle

/-- The required join at an auxiliary site can be broken; at the
terminal the same shift must prevent the local collision. -/
def HalfFiveTerminalPattern.shiftBlocksAt (h : HalfFiveTerminalPattern paths v)
    (D : ℕ) (site : HalfFiveShiftSite) (s : ℕ) : Prop :=
  let block (i : I) := (listVertexArrivalRank paths i (h.siteVertex site) + s)/D
  match site with
  | .terminal => ¬ h.ShiftCollision D s
  | .source => block h.triangle.river ≠ block (h.triangle.arc 0)
  | .firstJoin => block (h.triangle.arc 0) ≠ block (h.triangle.arc 1)
  | .returnJoin => block h.outRow ≠ block h.inRow

/-- A shifted pattern is absent exactly when one of its four sites can
be charged for breaking it. -/
theorem HalfFiveTerminalPattern.not_realized_shifted_iff_exists_site
    (h : HalfFiveTerminalPattern paths v) (free : HalfBridgeFree (Before paths) 5)
    (D : ℕ) (shift : V → ℕ) :
    ¬ h.Realized (fun i w => (listVertexArrivalRank paths i w + shift w)/D) ↔
      ∃ site, h.shiftBlocksAt D site (shift (h.siteVertex site)) := by
  classical
  let assigned (i : I) (w : V) := (listVertexArrivalRank paths i w + shift w)/D
  change ¬ h.Realized assigned ↔ _
  have increasing : assigned h.triangle.river v ≤ assigned (h.triangle.arc 1) v :=
    Nat.div_le_div_right (Nat.add_le_add_right
      (predecessor_count_mono _ (le_of_not_gt (free (by decide) h.triangle))) _)
  constructor
  · intro missing
    by_contra! all
    have atTerminal := not_not.mp (all .terminal)
    exact missing ⟨not_not.mp (all .source), not_not.mp (all .firstJoin),
      atTerminal.1, not_not.mp (all .returnJoin), atTerminal.2.1, atTerminal.2.2.ne'⟩
  · rintro ⟨site, off⟩ on
    cases site with
    | terminal => exact off ⟨on.terminalJoin, on.riverEnd, increasing.lt_of_ne on.copiesApart.symm⟩
    | source => exact off on.source
    | firstJoin => exact off on.firstJoin
    | returnJoin => exact off on.returnJoin

/-- An assignment chooses one site to block for each projected pattern. -/
abbrev HalfFiveShiftBlockSites (paths : I → List V) :=
  ∀ w : V, HalfFiveTerminalPattern paths w → HalfFiveShiftSite

/-- Once the sites are fixed, each selected constraint depends on just
the shift at the corresponding original vertex. -/
noncomputable def halfFiveSitePermittedShifts (paths : I → List V)
    (sites : HalfFiveShiftBlockSites paths) (D : ℕ) (w : V) : Finset ℕ := by
  classical
  exact (range D).filter fun s => ∀ u (h : HalfFiveTerminalPattern paths u),
    h.siteVertex (sites u h) = w → h.shiftBlocksAt D (sites u h) s

open scoped Prod.Lex in
/-- The two copy presentations differ by an injective relabeling. -/
theorem shiftedListVertexPaths_halfFree_five_iff_ranked
    (simple : ∀ i, (paths i).Nodup) (D : ℕ) (shift : V → ℕ) :
    HalfBridgeFree (Before (shiftedListVertexPaths paths D shift)) 5 ↔
      HalfBridgeFree (Before (halfFiveRankedVertexCopies paths
        (fun i w => (listVertexArrivalRank paths i w + shift w)/D))) 5 := by
  let raw := shiftedListVertexPaths paths D shift
  let ranked := halfFiveRankedVertexCopies paths
    (fun i w => (listVertexArrivalRank paths i w + shift w)/D)
  have rawSimple (i : I) : (raw i).Nodup :=
    (simple i).map (fun _ _ same => congrArg Prod.fst same)
  have rankedSimple (i : I) : (ranked i).Nodup :=
    halfFiveRankedVertexCopies_simple simple _ i
  have rawMap (i : I) : (raw i).map toLex = ranked i := by
    simp only [raw, ranked, shiftedListVertexPaths, halfFiveRankedVertexCopies,
      List.map_map, Function.comp_def]
  have rankedMap (i : I) : (ranked i).map ofLex = raw i := by
    rw [← rawMap, List.map_map]
    simp [Function.comp_def]
  constructor
  · intro free j small b earlier
    refine free small (b.mapVertices ofLex ofLex.injective (fun i x y step => ?_)) earlier
    have before : Before ranked i x y := step
    have mapped := listBefore_map ofLex ((rankedMap i).symm ▸ rawSimple i) before
    rw [funext rankedMap] at mapped
    exact mapped
  · intro free j small b earlier
    refine free small (b.mapVertices toLex toLex.injective (fun i x y step => ?_)) earlier
    have before : Before raw i x y := step
    have mapped := listBefore_map toLex ((rawMap i).symm ▸ rankedSimple i) before
    rw [funext rawMap] at mapped
    exact mapped

theorem HalfFiveTerminalPattern.siteVertex_occurs (h : HalfFiveTerminalPattern paths v)
    (site : HalfFiveShiftSite) :
    h.siteVertex site ∈ univ.biUnion (fun i => (paths i).toFinset) := by
  cases site with
  | terminal =>
    exact mem_biUnion.mpr ⟨h.inRow, mem_univ _, List.mem_toFinset.mpr h.inStep.2.1⟩
  | source =>
    exact mem_biUnion.mpr ⟨h.triangle.river, mem_univ _, List.mem_toFinset.mpr h.triangle.riverStep.1⟩
  | firstJoin =>
    exact mem_biUnion.mpr ⟨h.triangle.arc 0, mem_univ _, List.mem_toFinset.mpr (h.triangle.arcStep 0).2.1⟩
  | returnJoin =>
    exact mem_biUnion.mpr ⟨h.inRow, mem_univ _, List.mem_toFinset.mpr h.inStep.1⟩

/-- A safe shifted split within a copy budget exists exactly when there
is an assignment of blocking sites whose independent minimum fits. -/
theorem shiftedListVertexPaths_halfFree_five_within_budget_iff_sites
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    {D n : ℕ} (positive : 0 < D) :
    let active := univ.biUnion (fun i => (paths i).toFinset)
    (∃ shift : V → ℕ, (∀ w, shift w < D) ∧
      HalfBridgeFree (Before (shiftedListVertexPaths paths D shift)) 5 ∧
      (univ.biUnion fun i => (shiftedListVertexPaths paths D shift i).toFinset).card ≤ n) ↔
    ∃ sites : HalfFiveShiftBlockSites paths,
      (∀ w ∈ active, (halfFiveSitePermittedShifts paths sites D w).Nonempty) ∧
      minimumShiftedVertexSupport paths D (halfFiveSitePermittedShifts paths sites D) ≤ n := by
  classical
  have fits (sites : HalfFiveShiftBlockSites paths) (w : V) :
      halfFiveSitePermittedShifts paths sites D w ⊆ range D :=
    filter_subset _ _
  constructor
  · rintro ⟨shift, fit, safe, within⟩
    have rankedSafe := (shiftedListVertexPaths_halfFree_five_iff_ranked simple D shift).mp safe
    have patterns := (halfFiveRankedVertexCopies_halfFree_iff_no_realized_terminal_pattern
      simple free _).mp rankedSafe
    have existsSite (u : V) (h : HalfFiveTerminalPattern paths u) :=
      (h.not_realized_shifted_iff_exists_site free D shift).mp (patterns u h)
    choose sites blocked using existsSite
    have shiftedAllowed (w : V) :
        shift w ∈ halfFiveSitePermittedShifts paths sites D w := by
      refine mem_filter.mpr ⟨mem_range.mpr (fit w), fun u h same => ?_⟩
      exact same ▸ blocked u h
    have possible (w : V) (_ : w ∈ univ.biUnion (fun i => (paths i).toFinset)) :
        (halfFiveSitePermittedShifts paths sites D w).Nonempty := ⟨shift w, shiftedAllowed w⟩
    obtain ⟨_, _, _, count, least⟩ :=
      exists_minimum_shifted_vertex_support paths positive _ (fits sites) possible
    exact ⟨sites, possible, count.symm.trans_le ((least shift fit (fun w _ => shiftedAllowed w)).trans within)⟩
  · rintro ⟨sites, possible, within⟩
    obtain ⟨shift, fit, member, count, _⟩ :=
      exists_minimum_shifted_vertex_support paths positive _ (fits sites) possible
    refine ⟨shift, fit, (shiftedListVertexPaths_halfFree_five_iff_ranked simple D shift).mpr ?_,
      count.trans_le within⟩
    apply (halfFiveRankedVertexCopies_halfFree_iff_no_realized_terminal_pattern simple free _).mpr
    intro u h
    let site := sites u h
    have on := (mem_filter.mp (member (h.siteVertex site) (h.siteVertex_occurs site))).2 u h rfl
    exact (h.not_realized_shifted_iff_exists_site free D shift).mpr ⟨site, on⟩

end
/-- Apply the exact shifted-support criterion at the original degree
width, with a ratio for the expanded support and the original length cap. -/
theorem regularization_list_frozen_half_five_of_shift_sites {n p vNum vDen retention : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (sites : HalfFiveShiftBlockSites paths)
    (room : let D := 4*(∑ i, (paths i).length)/n
      ∀ v ∈ univ.biUnion (fun i => (paths i).toFinset),
        (halfFiveSitePermittedShifts paths sites D v).Nonempty)
    (ratioPositive : 0 < vDen) (ratioOrder : vNum ≤ vDen)
    (budget : let D := 4*(∑ i, (paths i).length)/n
      vNum * minimumShiftedVertexSupport paths D (halfFiveSitePermittedShifts paths sites D) ≤ vDen*n)
    (enough : vDen*(retention+2) ≤ 2*vNum*retention) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let minSupport := minimumShiftedVertexSupport paths D (halfFiveSitePermittedShifts paths sites D)
  have positive : 0 < D := (four_average_width hn dense).1
  obtain ⟨shift, _, safe, within⟩ :=
    (shiftedListVertexPaths_halfFree_five_within_budget_iff_sites simple free
      (n := minSupport) positive).mpr ⟨sites, room, le_rfl⟩
  let copies := shiftedListVertexPaths paths D shift
  have simpleCopies (i : Fin p) : (copies i).Nodup :=
    (simple i).map (fun _ _ same => congrArg Prod.fst same)
  have mass : (∑ i, (copies i).length) = M := by simp only [copies, shiftedListVertexPaths, List.length_map, M]
  have labels := (Nat.mul_le_mul_left vNum within).trans budget
  have witness := regularization_list_frozen_half_of_copied_rows_ratio copies simpleCopies safe
    hn hp (mass.symm ▸ dense) (mass.symm ▸ long)
    (by simpa only [copies, shiftedListVertexPaths, List.length_map] using lengthCap)
    (fun v => by rw [mass]; exact shiftedListVertexPaths_degree_le paths D shift positive v)
    ratioPositive ratioOrder labels enough
  simpa only [mass] using witness


end OnlineReachabilityPreservers
