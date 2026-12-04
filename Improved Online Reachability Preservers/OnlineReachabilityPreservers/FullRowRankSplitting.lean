import OnlineReachabilityPreservers.LocalAverageCleaning
import OnlineReachabilityPreservers.LocalFrozenLowMass

/-! Row-dependent rankings allow consecutive width splits in full mode. -/

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

/-- Each row has its own ranks, increasing on that row and weakly
decreasing on steps of every other row. -/
def HasRowRanks {I V : Type*} [DecidableEq V] (paths : I → List V) : Prop :=
  ∃ rank : I → V → ℕ,
    (∀ ⦃i x y⦄, Before paths i x y → rank i x < rank i y) ∧
    (∀ ⦃i j x y⦄, j ≠ i → Before paths j x y → rank i y ≤ rank i x)

/-- One forward comparison licensed by a row other than the chosen one. -/
def OtherRowStep {I V : Type*} [DecidableEq V] (paths : I → List V) (i : I) (x y : V) : Prop :=
  ∃ j, j ≠ i ∧ Before paths j x y

/-- Ranks exist exactly when a forward comparison on a row cannot be
matched by an arbitrary comparison walk on its other rows. -/
theorem hasRowRanks_iff_no_forward_other_row_walk {I V : Type*} [DecidableEq V]
    (paths : I → List V) :
    HasRowRanks paths ↔ ∀ ⦃i x y⦄, Before paths i x y →
      ¬ Relation.ReflTransGen (OtherRowStep paths i) x y := by
  classical
  constructor
  · rintro ⟨rank, ordered, outside⟩ i x y step walk
    have anti : rank i y ≤ rank i x := by
      clear step
      induction walk with
      | refl => exact le_rfl
      | tail _ edge earlier =>
        obtain ⟨j, different, compare⟩ := edge
        exact (outside different compare).trans earlier
    exact (ordered step).not_ge anti
  · intro noWalk
    let reachable (i : I) (x : V) :=
      (paths i).toFinset.filter fun y => Relation.ReflTransGen (OtherRowStep paths i) x y
    let rank (i : I) (x : V) := (reachable i x).sup (fun y => (paths i).idxOf y)
    have atVertex {i x} (on : x ∈ paths i) : rank i x = (paths i).idxOf x := by
      apply le_antisymm
      · apply Finset.sup_le
        intro y onY
        obtain ⟨inside, walk⟩ := Finset.mem_filter.mp onY
        exact Nat.le_of_not_gt fun lt => noWalk ⟨on, List.mem_toFinset.mp inside, lt⟩ walk
      · have present : x ∈ reachable i x :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr on, Relation.ReflTransGen.refl⟩
        exact Finset.le_sup (f := fun y => (paths i).idxOf y) present
    refine ⟨rank, ?_, ?_⟩
    · intro i x y step
      rw [atVertex step.1, atVertex step.2.1]
      exact step.2.2
    · intro i j x y different step
      apply Finset.sup_mono
      intro z reachableFromY
      obtain ⟨on, walk⟩ := Finset.mem_filter.mp reachableFromY
      exact Finset.mem_filter.mpr
        ⟨on, (Relation.ReflTransGen.single ⟨j, different, step⟩).trans walk⟩

/-- The rank threshold of the river's first vertex cannot be crossed
by comparisons in other parents or in separated pieces of that parent. -/
theorem fullFree_of_row_rank_split {I J V : Type*} [DecidableEq V]
    (paths : I → List V) (pieces : J → List V) (parent : J → I) (rank : I → V → ℕ)
    (ordered : ∀ ⦃i x y⦄, Before paths i x y → rank i x < rank i y)
    (outside : ∀ ⦃i j x y⦄, j ≠ i → Before paths j x y → rank i y ≤ rank i x)
    (project : ∀ ⦃i x y⦄, Before pieces i x y → Before paths (parent i) x y)
    (separated : ∀ ⦃a b x u v⦄, a ≠ b → parent a = parent b → x ∈ pieces a →
      Before pieces b u v → rank (parent a) u ≤ rank (parent a) x → rank (parent a) v ≤ rank (parent a) x)
    (cutoff : ℕ) : BridgeFree (Before pieces) cutoff := by
  intro size _
  refine ⟨fun bridge => ?_⟩
  let river := bridge.river
  let start := bridge.vertex 0
  let threshold := rank (parent river) start
  let flag (i : Fin (size+2)) : ℕ :=
    if rank (parent river) (bridge.vertex i) ≤ threshold then 0 else 1
  have monotone : Antitone flag := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    dsimp only [flag]
    by_cases source : rank (parent river) (bridge.vertex i.castSucc) ≤ threshold
    · have target : rank (parent river) (bridge.vertex i.succ) ≤ threshold := by
        by_cases same : parent river = parent (bridge.arc i)
        · exact separated (bridge.river_ne_arc i) same bridge.riverStep.1 (bridge.arcStep i) source
        · exact (outside (Ne.symm same) (project (bridge.arcStep i))).trans source
      simp only [ite_eq_left source, ite_eq_left target, le_refl]
    · simp only [ite_eq_right source]
      split <;> omega
  have finish : flag (Fin.last (size+1)) = 1 := by
    change (if rank (parent river) (bridge.vertex (Fin.last (size+1))) ≤ threshold then 0 else 1) = 1
    exact ite_eq_right (not_le_of_gt (ordered (project bridge.riverStep)))
  have initial : flag 0 = 0 := ite_eq_left (le_refl _)
  have invalid := monotone (Fin.zero_le (Fin.last (size+1)))
  rw [finish, initial] at invalid
  omega

theorem HasRowRanks.fullFree {I V : Type*} [DecidableEq V] {paths : I → List V}
    (ranked : HasRowRanks paths) (k : ℕ) : BridgeFree (Before paths) k := by
  obtain ⟨rank, ordered, outside⟩ := ranked
  refine fullFree_of_row_rank_split paths paths id rank (@ordered) (@outside) ?_ ?_ k
  · intro i x y step
    exact step
  · intro a b x u v different same
    exact (different same).elim

section
variable {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]

omit [LinearOrder I] [Fintype I] in
/-- Splitting a rankable row into consecutive blocks preserves full
bridge exclusion at every cutoff. -/
theorem splitListPaths_fullFree_of_row_ranks (paths : I → List V)
    (simple : ∀ i, (paths i).Nodup) (ranked : HasRowRanks paths) (width cutoff : ℕ) :
    BridgeFree (Before (splitListPaths paths width)) cutoff := by
  obtain ⟨rank, ordered, outside⟩ := ranked
  apply fullFree_of_row_rank_split paths (splitListPaths paths width) (·.fst) rank
    (@ordered) (@outside) ?_ ?_
  · intro i x y step
    exact listBefore_of_sublist (paths := fun j : ListBlockIndex paths width => paths j.fst)
      (simple i.fst) List.filter_sublist step
  · rintro ⟨a, ia⟩ ⟨b, ib⟩ x u v different same atX compare capped
    change a = b at same
    subst b
    obtain ⟨onX, blockX⟩ := mem_localPathBlock.mp atX
    obtain ⟨onU, blockU⟩ := mem_localPathBlock.mp compare.1
    obtain ⟨onV, blockV⟩ := mem_localPathBlock.mp compare.2.1
    have differentIndex : (ia : ℕ) ≠ ib := fun eq => different (by cases Fin.ext eq; rfl)
    have earlier : (paths a).idxOf u < (paths a).idxOf x := by
      have unequal : (paths a).idxOf u ≠ (paths a).idxOf x := by
        intro eq
        rw [← blockU, ← blockX, eq] at differentIndex
        exact differentIndex rfl
      by_contra! reverse
      exact (ordered (show Before paths a x u from ⟨onX,onU,lt_of_le_of_ne reverse (Ne.symm unequal)⟩)).not_ge capped
    have earlyBlock : (ib : ℕ) < ia := by
      have h := Nat.div_le_div_right (c := width) earlier.le
      exact lt_of_le_of_ne (blockU ▸ blockX ▸ h) differentIndex.symm
    have vEarly : (paths a).idxOf v < (paths a).idxOf x := by
      by_contra! reverse
      have h := Nat.div_le_div_right (c := width) reverse
      exact earlyBlock.not_ge (blockV ▸ blockX ▸ h)
    exact (ordered (show Before paths a v x from ⟨onV,onX,vEarly⟩)).le

end

section
variable {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]

omit [Fintype V] in
theorem splitListVertices_hasRowRanks {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (ranked : HasRowRanks paths) (width : ℕ) :
    HasRowRanks (splitListVertices paths width) := by
  obtain ⟨rank, ordered, outside⟩ := ranked
  refine ⟨fun i v => rank i v.fst, ?_, ?_⟩
  · intro i x y step
    exact ordered (splitListVertices_step (simple i) step)
  · intro i j x y different step
    exact outside different (splitListVertices_step (simple j) step)

omit [Fintype V] in
/-- Each rank certificate remains valid after splitting labels, then
prohibits a full bridge after consecutive splitting of the rows. -/
theorem listRegularizedPaths_fullFree_of_row_ranks (paths : I → List V)
    (simple : ∀ i, (paths i).Nodup) (ranked : HasRowRanks paths) (D L k : ℕ) :
    BridgeFree (Before (listRegularizedPaths paths D L)) k :=
  splitListPaths_fullFree_of_row_ranks _ (fun i => splitListVertices_simple paths D i (simple i))
    (splitListVertices_hasRowRanks simple ranked D) L k

end

/-- A support restriction inherits the rank of each original row. -/
theorem HasRowRanks.restrictListPaths {I V : Type*} [LinearOrder I] [LinearOrder V]
    {paths : I → List V} (ranked : HasRowRanks paths) (simple : ∀ i, (paths i).Nodup)
    (A : Finset V) (B : Finset I) : HasRowRanks (restrictListPaths paths A B) := by
  obtain ⟨rank, ordered, outside⟩ := ranked
  refine ⟨fun i v => rank i.val v.val, ?_, ?_⟩
  · intro i x y step
    exact ordered (restrictListPaths_step (simple i.val) step)
  · intro i j x y distinct step
    exact outside (fun same => distinct (Subtype.ext same)) (restrictListPaths_step (simple j.val) step)

open Finset

/-- Row-specific ranks allow the usual frozen-cap argument to keep a
constant fraction at the input cutoff. -/
theorem regularization_list_frozen_full_of_row_ranks {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (ranked : HasRowRanks paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
      M ≤ 32*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_of_seven_eighths_mass (half := false) paths paths simple simple
    (ranked.fullFree k).halfFree two hn hp dense long le_rfl (fun _ => by omega)
    (listRegularizedPaths_fullFree_of_row_ranks paths simple ranked _ _ k)

/-- At output averages the same certificate applies to every rectangle
used by the existing cleaning argument. -/
theorem regularization_list_output_average_full_of_row_ranks {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (ranked : HasRowRanks paths) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
      M ≤ 392*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  refine regularization_list_output_average_of_rectangle_splits
    (M := ∑ i, (paths i).length) paths simple false ?_ hn hp dense long (by omega) le_rfl
  intro A B D L
  let rows : B → List A := restrictListPaths paths A B
  have simpleRows (i : B) : (rows i).Nodup := restrictListPath_nodup (simple i.val) A
  have rowRanks : HasRowRanks rows := HasRowRanks.restrictListPaths ranked simple A B
  change BridgeFree (Before (listRegularizedPaths rows D L)) k
  exact listRegularizedPaths_fullFree_of_row_ranks rows simpleRows rowRanks D L k

namespace SourceAudit

/-- The original splitting example fails the stronger rank criterion
because its comparison walk reuses the original long row. -/
theorem splitExample_no_row_ranks : ¬ HasRowRanks splitExample := by
  intro ranked
  have absence := (hasRowRanks_iff_no_forward_other_row_walk splitExample).mp ranked
  have river : Before splitExample 2 2 1 := by
    unfold BeforeIn
    decide
  have first : OtherRowStep splitExample 2 2 3 := ⟨0, by decide, by
    unfold BeforeIn
    decide⟩
  have middle : OtherRowStep splitExample 2 3 0 := ⟨1, by decide, by
    unfold BeforeIn
    decide⟩
  have last : OtherRowStep splitExample 2 0 1 := ⟨0, by decide, by
    unfold BeforeIn
    decide⟩
  exact absence river (((Relation.ReflTransGen.single first).tail middle).tail last)

end SourceAudit

end OnlineReachabilityPreservers
