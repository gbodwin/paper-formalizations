import OnlineReachabilityPreservers.IncidenceShortCycleSplitPreservation
import OnlineReachabilityPreservers.HalfFivePathRepair

/-! Splitting through cutoff five when surviving opposite comparisons
do not cross the selected path cuts. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn

/-- An original comparison between distinct pieces of one row has no
opposite comparison inside an actual piece. -/
def NoOppositeComparisonAcrossPieces {I J V : Type*} [DecidableEq V]
    (rows : I → List V) (pieces : J → List V) (parent : J → I) : Prop :=
  ∀ {a b c : J} {u v : V}, a ≠ b → parent a = parent b →
    u ∈ pieces a → v ∈ pieces b → Before rows (parent a) u v → ¬ Before pieces c v u

/-- The piece condition is equivalent to absence of edges in the
existing arrival-ordered crossed comparison graph. -/
theorem no_opposite_across_pieces_iff_no_width_conflict
    {p : ℕ} {J V : Type*} [DecidableEq V] {rows : Fin p → List V} {pieces : J → List V}
    {parent : J → Fin p}
    (steps : ∀ {j u v}, Before pieces j u v → Before rows (parent j) u v) :
    NoOppositeComparisonAcrossPieces rows pieces parent ↔
      ∀ a b, ¬ OppositeWidthConflict rows pieces parent a b := by
  constructor
  · intro guard a b conflict
    rcases conflict with ⟨label,_,x,⟨i,apart,same,onX,onA,forward,reverse⟩ |
      ⟨j,apart,same,onX,onB,forward,reverse⟩⟩
    · exact guard apart same onX onA (same.symm ▸ forward) (label.symm ▸ reverse)
    · exact guard apart.symm same.symm onB onX reverse (label ▸ forward)
  · intro none a b c u v apart parentEq uOn vOn forward reverse
    have other : parent a ≠ parent c := fun same =>
      forward.2.2.asymm (same.symm ▸ steps reverse).2.2
    rcases lt_or_gt_of_ne other with earlier | later
    · exact none (b,v) (c,v) ⟨rfl,parentEq ▸ earlier,u,
        Or.inl ⟨a,apart,parentEq,uOn,vOn,parentEq ▸ forward,reverse⟩⟩
    · exact none (c,u) (a,u) ⟨rfl,later,v,
        Or.inr ⟨b,apart.symm,parentEq.symm,vOn,uOn,reverse,forward⟩⟩

/-- An opposite-safe disjoint split through size five projects the
whole bridge to its original rows. The pieces may be arbitrary
ordered sublists. -/
def bridge_after_split_through_five_without_opposites_across_pieces
    {I J V : Type*} [DecidableEq V] {rows : I → List V} {pieces : J → List V}
    (parent : J → I)
    (steps : ∀ {j u v}, Before pieces j u v → Before rows (parent j) u v)
    (disjoint : ∀ {j t}, j ≠ t → parent j = parent t → ∀ {v}, v ∈ pieces j → v ∉ pieces t)
    (noParallel : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s u v)
    (guard : NoOppositeComparisonAcrossPieces rows pieces parent)
    {d : ℕ} (short : d ≤ 3) (bridge : Bridge (Before pieces) d) : Bridge (Before rows) d :=
  listBridge_after_opposite_safe_split_through_five parent
    (fun {_ _ _} => steps)
    (fun {_ _ _} diff same u v => disjoint diff same u v)
    (fun _ {_ _ _ _} => noParallel)
    (fun _ {_ _ _ _ _} same _ forward reverse left right => by
      by_contra apart
      exact guard apart same left right forward reverse)
    short bridge

/-- Disjoint pieces in parent arrival order preserve both bridge modes
through cutoff five under the crossed comparison guard. -/
theorem localOrderAdmissible_of_split_through_five_without_opposites_across_pieces
    {I J V : Type*} [LinearOrder I] [LinearOrder J] [DecidableEq V]
    {rows : I → List V} {pieces : J → List V} {half : Bool} {k : ℕ}
    (parent : J → I) (ordered : Monotone parent)
    (steps : ∀ {j u v}, Before pieces j u v → Before rows (parent j) u v)
    (disjoint : ∀ {j t}, j ≠ t → parent j = parent t → ∀ {v}, v ∈ pieces j → v ∉ pieces t)
    (free : localOrderAdmissible half k rows) (small : k ≤ 5)
    (guard : NoOppositeComparisonAcrossPieces rows pieces parent) :
    localOrderAdmissible half k pieces := by
  have forbidden {d : ℕ} (fit : d+2 ≤ k) (bridge : Bridge (Before pieces) d)
      (mode : half = false ∨ bridge.arc (Fin.last d) < bridge.river) : False := by
    have noParallel : HalfBridgeFree (Before rows) 2 := by
      have halfFree : HalfBridgeFree (Before rows) k := by
        cases half
        · exact free.halfFree
        · exact free
      intro e size b violates
      exact halfFree (by omega) b violates
    let old := bridge_after_split_through_five_without_opposites_across_pieces parent
      (fun {_ _ _} => steps) (fun {_ _} apt same {_} => disjoint apt same)
      (fun {_ _ _ _} apt forward => no_parallel_list_steps noParallel le_rfl apt forward)
      guard (by omega) bridge
    cases half
    · exact (free fit).false old
    · apply free fit old
      have prior := mode.resolve_left (by decide)
      change parent (bridge.arc (Fin.last d)) < parent bridge.river
      exact (ordered prior.le).lt_of_ne (old.river_ne_arc _).symm
  cases half
  · exact fun d size => ⟨fun b => forbidden size b (Or.inl rfl)⟩
  · exact fun d size b early => forbidden size b (Or.inr early)

/-- A cover of the actual cut conflicts suffices to preserve either
bridge mode after incidence deletion at any cutoff through five. -/
theorem localOrderAdmissible_erase_opposite_width_cover
    {p : ℕ} {J V : Type*} [LinearOrder J] [DecidableEq V]
    {rows : Fin p → List V} {pieces : J → List V} {parent : J → Fin p}
    {half : Bool} {k : ℕ} (ordered : Monotone parent)
    (simple : ∀ j, (pieces j).Nodup)
    (steps : ∀ {j u v}, Before pieces j u v → Before rows (parent j) u v)
    (disjoint : ∀ {j t}, j ≠ t → parent j = parent t → ∀ {v}, v ∈ pieces j → v ∉ pieces t)
    (free : localOrderAdmissible half k rows) (small : k ≤ 5)
    (deleted : Finset (J × V))
    (cover : ∀ {a b}, OppositeWidthConflict rows pieces parent a b → a ∈ deleted ∨ b ∈ deleted) :
    localOrderAdmissible half k (erasePieceIncidences pieces deleted) := by
  let kept := erasePieceIncidences pieces deleted
  have retained {j v} (on : v ∈ kept j) := mem_erasePieceIncidences.mp on
  have original {j u v} (step : Before kept j u v) : Before pieces j u v :=
    listBefore_of_sublist (simple j) (erasePieceIncidences_sublist pieces deleted j) step
  have keptSteps {j u v} (step : Before kept j u v) : Before rows (parent j) u v :=
    steps (original step)
  have keptDisjoint {j t} (different : j ≠ t) (same : parent j = parent t) {v}
      (left : v ∈ kept j) (right : v ∈ kept t) : False :=
    disjoint different same (retained left).1 (retained right).1
  refine localOrderAdmissible_of_split_through_five_without_opposites_across_pieces
    parent ordered (fun {_ _ _} => keptSteps) (fun {_ _} => keptDisjoint) free small ?_
  apply (no_opposite_across_pieces_iff_no_width_conflict (fun {_ _ _} => keptSteps)).mpr
  intro a b conflict
  have beforeDeletion : OppositeWidthConflict rows pieces parent a b := by
    rcases conflict with ⟨same, older, x, ⟨j, diff, parentEq, xOn, on, xy, yx⟩ |
      ⟨j, diff, parentEq, xOn, on, xy, yx⟩⟩
    · exact ⟨same, older, x, Or.inl
        ⟨j, diff, parentEq, (retained xOn).1, (retained on).1, xy, original yx⟩⟩
    · exact ⟨same, older, x, Or.inr
        ⟨j, diff, parentEq, (retained xOn).1, (retained on).1, original xy, yx⟩⟩
  exact (cover beforeDeletion).elim (retained conflict.left_mem).2 (retained conflict.right_mem).2

open scoped Sigma.Lex in
/-- Consecutive width blocks preserve both modes through five under
the crossed-comparison guard. -/
theorem splitListPaths_admissible_through_five_without_opposites_across_pieces
    {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    (rows : I → List V) (width : ℕ) {half : Bool} {k : ℕ}
    (simple : ∀ i, (rows i).Nodup) (free : localOrderAdmissible half k rows) (small : k ≤ 5)
    (guard : NoOppositeComparisonAcrossPieces rows (splitListPaths rows width) (·.fst)) :
    localOrderAdmissible half k (splitListPaths rows width) := by
  refine localOrderAdmissible_of_split_through_five_without_opposites_across_pieces
    (·.fst) (block_parent_mono (fun i => (rows i).toFinset) width) ?_
    (fun {_ _} ne same {_} first second => splitListPaths_disjoint ne same first second)
    free small guard
  intro j u v h
  exact listBefore_of_sublist (paths := fun j : ListBlockIndex rows width => rows j.fst)
    (simple j.fst) List.filter_sublist h

private theorem noOppositeAcrossPieces_of_noOppositeComparisons
    {I J V : Type*} [DecidableEq V] {rows : I → List V} {pieces : J → List V}
    {parent : J → I} (steps : ∀ {j u v}, Before pieces j u v → Before rows (parent j) u v)
    (noOpposite : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s v u) :
    NoOppositeComparisonAcrossPieces rows pieces parent := by
  intro a b c u v _ _ _ _ forward reverse
  have original := steps reverse
  have different : parent a ≠ parent c := fun same => forward.2.2.asymm (same.symm ▸ original).2.2
  exact noOpposite different forward original

-- Retain the convexity parameter for existing callers.
set_option linter.unusedVariables false in
theorem convex_row_split_projects_bridge_through_five_without_opposite_comparisons
    {I J V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {pieces : J → List V} (parent : J → I)
    (simple : ∀ r, (rows r).Nodup) (sub : ∀ j, (pieces j).Sublist (rows (parent j)))
    (disjoint : ∀ {j t}, j ≠ t → parent j = parent t → ∀ {v}, v ∈ pieces j → v ∉ pieces t)
    (convex : ∀ j {u v w}, u ∈ pieces j → w ∈ pieces j →
      Before rows (parent j) u v → Before rows (parent j) v w → v ∈ pieces j)
    (noParallel : HalfBridgeFree (Before rows) 2)
    (noOpposite : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s v u)
    {d : ℕ} (small : d ≤ 3) (bridge : Bridge (Before pieces) d) :
    ∃ e ≤ d, ∃ old : Bridge (Before rows) e, old.river = parent bridge.river ∧
      old.arc (Fin.last e) = parent (bridge.arc (Fin.last d)) := by
  clear convex
  have lifted {j u v} (step : Before pieces j u v) : Before rows (parent j) u v :=
    listBefore_of_sublist (paths := rows ∘ parent) (simple _) (sub _) step
  let old := bridge_after_split_through_five_without_opposites_across_pieces parent
    (fun {_ _ _} => lifted) (fun {_ _} apt same {_} => disjoint apt same)
    (fun {_ _ _ _} apt forward => no_parallel_list_steps noParallel le_rfl apt forward)
    (noOppositeAcrossPieces_of_noOppositeComparisons (fun {_ _ _} => lifted)
      (fun {_ _ _ _} => noOpposite)) small bridge
  exact ⟨d,le_rfl,old,rfl,rfl⟩

set_option linter.unusedVariables false in
/-- Excluding opposite comparisons suffices for consecutive splitting
through cutoff five. The comparison graph can still contain triangles. -/
theorem localOrderAdmissible_of_convex_split_through_five_without_opposite_comparisons
    {I J V : Type*} [LinearOrder I] [LinearOrder J] [DecidableEq V]
    {rows : I → List V} {pieces : J → List V} {half : Bool} {k : ℕ}
    (parent : J → I) (ordered : Monotone parent)
    (simple : ∀ r, (rows r).Nodup) (sub : ∀ j, (pieces j).Sublist (rows (parent j)))
    (disjoint : ∀ {j t}, j ≠ t → parent j = parent t → ∀ {v}, v ∈ pieces j → v ∉ pieces t)
    (convex : ∀ j {u v w}, u ∈ pieces j → w ∈ pieces j →
      Before rows (parent j) u v → Before rows (parent j) v w → v ∈ pieces j)
    (free : localOrderAdmissible half k rows)
    (small : k ≤ 5)
    (noOpposite : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s v u) :
    localOrderAdmissible half k pieces := by
  clear convex
  have lifted {j u v} (step : Before pieces j u v) : Before rows (parent j) u v :=
    listBefore_of_sublist (paths := rows ∘ parent) (simple _) (sub _) step
  exact localOrderAdmissible_of_split_through_five_without_opposites_across_pieces
    parent ordered (fun {_ _ _} => lifted) (fun {_ _} => disjoint) free small
    (noOppositeAcrossPieces_of_noOppositeComparisons (fun {_ _ _} => lifted)
      (fun {_ _ _ _} => noOpposite))

open scoped Sigma.Lex in
/-- Opposite-free rows admit consecutive width splitting through cutoff five. -/
theorem splitListPaths_admissible_through_five_without_opposite_comparisons
    {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    (rows : I → List V) (width : ℕ) {half : Bool} {k : ℕ}
    (simple : ∀ i, (rows i).Nodup) (free : localOrderAdmissible half k rows) (small : k ≤ 5)
    (noOpposite : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s v u) :
    localOrderAdmissible half k (splitListPaths rows width) := by
  apply splitListPaths_admissible_through_five_without_opposites_across_pieces rows width simple free small
  have lifted {j u v} (step : Before (splitListPaths rows width) j u v) : Before rows j.fst u v :=
    listBefore_of_sublist (paths := fun j : ListBlockIndex rows width => rows j.fst)
      (simple j.fst) List.filter_sublist step
  exact @noOppositeAcrossPieces_of_noOppositeComparisons I (ListBlockIndex rows width) V _
    rows (splitListPaths rows width) (·.fst) (fun {_ _ _} => lifted)
    (fun {_ _ _ _} => noOpposite)

open scoped Sigma.Lex in
/-- Through cutoff five, absence of opposite comparisons is enough
for both ordinary splits and the frozen cleaning after an earlier loss. -/
theorem regularization_list_frozen_without_opposite_comparisons_through_five_of_mass
    {n p k M retention : ℕ} {half : Bool} (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : localOrderAdmissible half k rows) (small : k ≤ 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (noOpposite : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s v u)
    (upper : (∑ i, (rows i).length) ≤ M)
    (lower : 8*(retention+2)*M ≤ 9*retention*(∑ i, (rows i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let D := 4*M/n
  let L := 4*M/p
  let copies := splitListVertices rows D
  have projected {i u v} (comparison : Before copies i u v) : Before rows i u.fst v.fst :=
    splitListVertices_step (simple i) comparison
  have noCycle (j : ℕ) (two : 2 ≤ j) (bound : j ≤ 2) :
      IsEmpty (DirectedComparisonCycle rows j) := ⟨fun cycle => by
    have eq : j = 2 := by omega
    obtain ⟨r,s,u,v,different,outward,inward⟩ := (eq ▸ cycle : DirectedComparisonCycle rows 2).has_opposite_comparisons
    exact noOpposite different outward inward⟩
  have copied : localOrderAdmissible half k copies := by
    cases half
    · exact free.split_list_vertices_any (·.fst) (fun {_ _ _} => projected)
    · have safe : NoShortSplitReturn copies (·.fst) 2 :=
        noShortSplitReturn_of_no_short_directed_comparison_cycles (copies := copies)
          (·.fst) (fun {_ _ _} => projected) noCycle
      have returnSafe : NoShortSplitReturn copies (·.fst) (k-3) :=
        fun vertex row len steps eq => safe vertex row (by omega) steps eq
      exact free.split_list_vertices_of_noShortSplitReturn (·.fst) (fun {_ _ _} => projected) returnSafe
  have compatible := splitListPaths_admissible_through_five_without_opposite_comparisons copies L
    (fun i => splitListVertices_simple rows D i (simple i)) copied small
    (fun {_ _ _ _} different outward inward => noOpposite different (projected outward) (projected inward))
  exact regularization_list_frozen_after_width_blocks_of_mass rows simple compatible hn hp dense long upper lower


/-- Through cutoff five, opposite-free indexed rows can be cleaned at
their original averages with retention at least one sixteenth. -/
theorem regularization_list_frozen_without_opposite_comparisons_through_five
    {n p k : ℕ} {half : Bool} (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : localOrderAdmissible half k rows) (small : k ≤ 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (noOpposite : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s v u) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 16*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_without_opposite_comparisons_through_five_of_mass rows simple free small
    hn hp dense long (fun {_ _ _ _} different => noOpposite different) le_rfl (by omega)

/-- The same opposite-free cleaning has a distinct nonempty witness
when the input is distinct and nonempty and the cutoff is at least two. -/
theorem regularization_literal_frozen_without_opposite_comparisons_through_five
    {n p k : ℕ} {half : Bool} (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : localOrderAdmissible half k rows)
    (hn : 0 < n) (hp : 0 < p) (two : 2 ≤ k) (small : k ≤ 5) (dense : n ≤ ∑ i, (rows i).length)
    (noOpposite : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s v u) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ M ≤ 16*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨n',nv,p',pq,clean,injective,present,simple,admissible,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (retention := 16) rows distinct (fun i => (valid i).1)
      (fun i => (valid i).2) free two hn hp dense (by decide)
      (fun long => regularization_list_frozen_without_opposite_comparisons_through_five rows
        (fun i => (valid i).2) free small hn hp dense long
        (fun {_ _ _ _} different => noOpposite different))
  exact ⟨n',nv,p',pq,clean,injective,fun i => ⟨present i,simple i⟩,admissible,lower,upper,caps⟩

open scoped Sigma.Lex in
/-- Testing only actual copies and pieces suffices for the frozen
cleaning in both modes through size five. -/
theorem regularization_list_frozen_through_five_of_no_opposites_across_copied_pieces
    {n p k M retention : ℕ} {half : Bool} (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : localOrderAdmissible half k rows) (small : k ≤ 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (halfSafe : half = true → NoShortSplitReturn (splitListVertices rows (4*M/n)) (·.fst) (k-3))
    (guard : NoOppositeComparisonAcrossPieces (splitListVertices rows (4*M/n)) (listRegularizedPaths rows (4*M/n) (4*M/p)) (·.fst))
    (upper : (∑ i, (rows i).length) ≤ M)
    (lower : 8*(retention+2)*M ≤ 9*retention*(∑ i, (rows i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let D := 4*M/n
  let L := 4*M/p
  let copies := splitListVertices rows D
  have projected {i u v} (comparison : Before copies i u v) : Before rows i u.fst v.fst :=
    splitListVertices_step (simple i) comparison
  have copied : localOrderAdmissible half k copies := by
    cases half
    · exact free.split_list_vertices_any (·.fst) (fun {_ _ _} => projected)
    · exact free.split_list_vertices_of_noShortSplitReturn (·.fst) (fun {_ _ _} => projected) (halfSafe rfl)
  have compatible := splitListPaths_admissible_through_five_without_opposites_across_pieces copies L
    (fun i => splitListVertices_simple rows D i (simple i)) copied small guard
  exact regularization_list_frozen_after_width_blocks_of_mass rows simple compatible hn hp dense long upper lower

end OnlineReachabilityPreservers
