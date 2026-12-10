import OnlineReachabilityPreservers.HalfSixCommonSuccessor
import OnlineReachabilityPreservers.ComponentSplitCleaning

/-! Clean increasing successor classes without a bound on the bridge cutoff. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- An increasing rank preserves the projected vertices of a split bridge
and separates the rank intervals of contiguous pieces of the same parent. -/
theorem listRegularizedPaths_halfFree_of_increasing_rank
    {I V R : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] [LinearOrder R]
    {paths : I → List V} {k : ℕ} (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) k)
    (rank : V → R) (increases : ∀ {i x y}, Before paths i x y → rank x < rank y)
    (D L : ℕ) : HalfBridgeFree (Before (listRegularizedPaths paths D L)) k := by
  let support := (univ : Finset V).image rank
  let height (x : V) := (predecessors support (rank x)).card
  have ordered {i x y} (step : Before paths i x y) : height x < height y :=
    predecessor_count_strict (mem_image_of_mem rank (mem_univ _)) (increases step)
  let copies := splitListVertices paths D
  let pieces := splitListPaths copies L
  let project (x : ListVertexBlockIndex paths D) := x.fst
  have copyStep {i x y} (step : Before copies i x y) : Before paths i (project x) (project y) :=
    splitListVertices_step (simple i) step
  have copyFree : HalfBridgeFree (Before copies) k := by
    intro j size bridge earlier
    have monotone : StrictMono (height ∘ project ∘ bridge.vertex) :=
      Fin.strictMono_iff_lt_succ.mpr fun i => ordered (copyStep (bridge.arcStep i))
    have distinct : Function.Injective (project ∘ bridge.vertex) :=
      fun _ _ equal => monotone.injective (congrArg height equal)
    exact free size ⟨project ∘ bridge.vertex, bridge.arc, bridge.river, distinct, bridge.distinctArcs,
      bridge.river_ne_arc, copyStep bridge.riverStep, fun i => copyStep (bridge.arcStep i)⟩ earlier
  let parent (i : ListBlockIndex copies L) := i.fst
  have pieceStep {i x y} (step : Before pieces i x y) : Before copies (parent i) x y :=
    listBefore_of_sublist (paths := fun j : ListBlockIndex copies L => copies (parent j))
      (splitListVertices_simple paths D i.fst (simple i.fst)) List.filter_sublist step
  apply halfBridgeFree_of_rank_separated_split copyFree parent
    (block_parent_mono (fun i => (copies i).toFinset) L) (height ∘ project)
    (fun {_ _ _} => pieceStep) (fun step => (ordered (copyStep step)).le)
  intro i j different same
  rcases contiguousBlocks_separated different same with forward | backward
  · exact Or.inl fun x hx y hy => ordered (copyStep (forward hx hy))
  · exact Or.inr fun x hx y hy => ordered (copyStep (backward hx hy))

/-- An increasing repair of mass at least `M/r` gives output-average
regularization with the original budgets and any half-bridge cutoff. -/
theorem regularization_list_output_average_half_of_increasing_repair
    {n p k r : ℕ} {R : Type*} [LinearOrder R] (paths kept : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) k)
    (sub : ∀ i, (kept i).Sublist (paths i)) (rank : Fin n → R)
    (increases : ∀ {i x y}, Before kept i x y → rank x < rank y)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length)
    (retain : (∑ i, (paths i).length) ≤ r * (∑ i, (kept i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) k ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have keptFree : HalfBridgeFree (Before kept) k :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  apply regularization_list_output_average_of_retained_rectangle_splits kept keptSimple true _
    hn hp dense long retain (sum_le_sum (fun i _ => (sub i).length_le))
  intro A B D L
  let quarter := restrictListPaths kept A B
  have quarterSimple (i : B) : (quarter i).Nodup := restrictListPath_nodup (keptSimple i.val) A
  exact listRegularizedPaths_halfFree_of_increasing_rank quarterSimple
    (restrictListPaths_halfFree keptSimple keptFree A B) (rank ∘ Subtype.val)
    (fun {i x y} step => increases (restrictListPaths_step (keptSimple i.val) step)) D L

/-- The successor-class repair works at every half cutoff of at least three. -/
theorem regularization_list_output_average_half_of_successor_classes {n p k r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) k) (three : 3 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (sinkOf : Fin n → Fin n) (rowSink : Fin p → Fin n)
    (massFloor : (∑ i, (paths i).length) ≤ r *
      (∑ i, (successorClassRows (removeOppositeIntersections paths) sinkOf rowSink i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) k ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  let pruned := removeOppositeIntersections paths
  let kept := successorClassRows pruned sinkOf rowSink
  have toPruned (i : Fin p) : (pruned i).Sublist (paths i) :=
    removeOppositeIntersections_sublist paths i
  have toKept (i : Fin p) : (kept i).Sublist (pruned i) := List.filter_sublist
  have prunedSimple (i : Fin p) : (pruned i).Nodup := (toPruned i).nodup (simple i)
  have prunedFree : HalfBridgeFree (Before pruned) 3 := by
    refine localOrderAdmissible_of_sublist (half := true) simple toPruned ?_
    intro d size
    exact free (size.trans three)
  obtain ⟨rank, increases⟩ := successorClassRows_exists_increasing_rank pruned prunedSimple
    (fun diff => removeOppositeIntersections_unique simple free ((by decide : 2 ≤ 3).trans three) diff) prunedFree sinkOf rowSink
  exact regularization_list_output_average_half_of_increasing_repair paths kept simple free
    (fun i => (toKept i).trans (toPruned i)) rank (fun {_ _ _} => increases)
    hn hp dense long massFloor

/-- The arbitrary-cutoff successor-class repair also gives distinct
nonempty witnesses from distinct nonempty input. -/
theorem regularization_literal_output_average_half_of_successor_classes {n p k r : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) k) (three : 3 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (sinkOf : Fin n → Fin n) (rowSink : Fin p → Fin n)
    (massFloor : (∑ i, (paths i).length) ≤ r *
      (∑ i, (successorClassRows (removeOppositeIntersections paths) sinkOf rowSink i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) k ∧ M ≤ (7056 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, valid, allowed, retain, upper, caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half := true) (retention := 392 * r) paths distinct nonempty simple free
      ((by decide : 2 ≤ 3).trans three) hn hp dense
      (fun long => regularization_list_output_average_half_of_successor_classes
        paths simple free three hn hp dense long sinkOf rowSink massFloor)
  rw [show 18 * (392 * r) = 7056 * r by ring] at retain
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, valid i⟩, allowed, retain, upper, caps⟩

/-- A strict comparison rank rules out precedence cycles of every length. -/
theorem noShortPrecedenceCycle_of_increasing_rank {n p cutoff : ℕ} {R : Type*} [LinearOrder R]
    {paths : Fin p → List (Fin n)} (rank : Fin n → R)
    (increases : ∀ {i x y}, Before paths i x y → rank x < rank y) :
    NoShortPrecedenceCycle paths cutoff := by
  classical
  have edgeIncreases {x y : Fin n} (step : Edge (pathPrecedenceGraph paths) x y) : rank x < rank y := by
    have witnessed : ∃ i, Before paths i x y := by
      simpa [Edge, pathPrecedenceGraph] using step
    obtain ⟨i, before⟩ := witnessed
    exact increases before
  have reachMonotone {j : ℕ} {x y : Fin n} (walk : x ∈ reachIn (pathPrecedenceGraph paths) y j) :
      rank x ≤ rank y := by
    induction j generalizing x with
    | zero =>
      have same : x = y := by simpa [reachIn] using walk
      exact same ▸ le_rfl
    | succ j ih =>
      rcases reachIn_succ.mp walk with short | ⟨z, step, tail⟩
      · exact ih short
      · exact (edgeIncreases step).le.trans (ih tail)
  intro x y edge reverse
  exact (edgeIncreases edge).not_ge (reachMonotone reverse)

/-- An increasing repair can keep the starting-average caps in either
bridge mode when it retains at least seventeen eighteenths of the mass. -/
theorem regularization_list_frozen_of_increasing_repair {n p k : ℕ} {half : Bool}
    {R : Type*} [LinearOrder R] (paths kept : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (free : localOrderAdmissible half k paths)
    (sub : ∀ i, (kept i).Sublist (paths i)) (rank : Fin n → R)
    (increases : ∀ {i x y}, Before kept i x y → rank x < rank y)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length)
    (retain : 17 * (∑ i, (paths i).length) ≤ 18 * (∑ i, (kept i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 32 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_after_short_cycle_deletions paths kept simple free sub
    (noShortPrecedenceCycle_of_increasing_rank rank (fun {_ _ _} => increases))
    hn hp dense long retain

end OnlineReachabilityPreservers
