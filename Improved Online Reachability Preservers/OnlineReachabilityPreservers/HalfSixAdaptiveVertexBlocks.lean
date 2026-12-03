import OnlineReachabilityPreservers.HalfSixShiftedVertexBlocks

/-! Consecutive degree blocks with independently chosen boundaries. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- A boundary at index `t` starts a new block at occurrence `t`. -/
def degreeBlockAt (cuts : Finset ℕ) (r : ℕ) : ℕ :=
  (cuts.filter fun t => t ≤ r).card

theorem degreeBlockAt_mono (cuts : Finset ℕ) : Monotone (degreeBlockAt cuts) := by
  intro r a h
  exact card_le_card fun _ on =>
    mem_filter.mpr ⟨(mem_filter.mp on).1, (mem_filter.mp on).2.trans h⟩

/-- Ordered occurrences use the same block exactly when there is no
boundary strictly after the first and at most the second. -/
theorem degreeBlockAt_eq_iff {cuts : Finset ℕ} {r a : ℕ} (ordered : r ≤ a) :
    degreeBlockAt cuts r = degreeBlockAt cuts a ↔ Disjoint cuts (Ioc r a) := by
  have included : (cuts.filter fun t => t ≤ r) ⊆ cuts.filter fun t => t ≤ a :=
    fun t on => mem_filter.mpr ⟨(mem_filter.mp on).1, (mem_filter.mp on).2.trans ordered⟩
  constructor
  · intro same
    have eq := eq_of_subset_of_card_le included same.ge
    apply Finset.disjoint_left.mpr
    intro t on between
    have tIn : t ∈ cuts.filter fun t => t ≤ a :=
      mem_filter.mpr ⟨on,(mem_Ioc.mp between).2⟩
    have tLow : t ∈ cuts.filter fun t => t ≤ r := eq.symm ▸ tIn
    exact (not_le_of_gt (mem_Ioc.mp between).1) (mem_filter.mp tLow).2
  · intro noCut
    apply le_antisymm (card_le_card included)
    apply card_le_card
    intro t on
    obtain ⟨mem, hi⟩ := mem_filter.mp on
    exact mem_filter.mpr ⟨mem, le_of_not_gt
      (fun low => Finset.disjoint_left.mp noCut mem (mem_Ioc.mpr ⟨low,hi⟩))⟩

section
variable {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]

/-- Split the occurrences at each vertex at its chosen boundaries. -/
def cutListVertexPaths (paths : I → List V) (cuts : V → Finset ℕ) (i : I) : List (V × ℕ) :=
  rankedListVertexPaths paths (fun j v => degreeBlockAt (cuts v) (listVertexArrivalRank paths j v)) i

/-- A local condition on the three terminal intervals. A backward pattern
is harmless if a required join is cut, or if its two terminal copies
are kept together. -/
def HalfSixTerminalBoundariesSafe (paths : I → List V) (cuts : V → Finset ℕ) : Prop :=
  ∀ v (p : HalfSixTerminalPattern paths v), p.cycle 2 < p.cycle 0 →
    let r := listVertexArrivalRank paths p.triangle.river v
    let a := listVertexArrivalRank paths (p.triangle.arc 1) v
    let incoming := listVertexArrivalRank paths (p.cycle 2) v
    let outgoing := listVertexArrivalRank paths (p.cycle 0) v
    ¬Disjoint (cuts v) (Ioc incoming r) ∨
    ¬Disjoint (cuts v) (Ioc (min a outgoing) (max a outgoing)) ∨
    Disjoint (cuts v) (Ioc r a)

/-- The boundary test suffices to preserve half-six exclusion. -/
theorem cutListVertexPaths_halfFree_six_of_terminal_boundaries {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (cuts : V → Finset ℕ) (guard : HalfSixTerminalBoundariesSafe paths cuts) :
    HalfBridgeFree (Before (cutListVertexPaths paths cuts)) 6 := by
  apply rankedListVertexPaths_halfFree_six_of_terminal_joins simple free (fun {_ _ _ _} => unique)
    (fun i v => degreeBlockAt (cuts v) (listVertexArrivalRank paths i v))
    (fun _ _ _ h => degreeBlockAt_mono _ (predecessor_count_mono _ h))
  intro v p back earlyJoin lateJoin
  have early := predecessor_count_mono (occurrences (fun i => (paths i).toFinset) v) p.earlier.le
  let a := listVertexArrivalRank paths (p.triangle.arc 1) v
  let outgoing := listVertexArrivalRank paths (p.cycle 0) v
  have late : Disjoint (cuts v) (Ioc (min a outgoing) (max a outgoing)) := by
    by_cases ordered : a ≤ outgoing
    · rw [min_eq_left ordered, max_eq_right ordered]
      exact (degreeBlockAt_eq_iff ordered).mp lateJoin
    · have order := le_of_not_ge ordered
      rw [min_eq_right order, max_eq_left order]
      exact (degreeBlockAt_eq_iff order).mp lateJoin.symm
  rcases guard v p back with cutEarly | cutLate | keeps
  · exact (cutEarly ((degreeBlockAt_eq_iff early).mp earlyJoin)).elim
  · exact (cutLate late).elim
  · exact ((degreeBlockAt_eq_iff (predecessor_count_mono _
      (le_of_not_gt (free (by decide) p.triangle)))).mpr keeps).symm

/-- Every interval of length `D` between occupied indices has a cut.
This is enough to enforce the upper degree cap after splitting. -/
theorem cutListVertexPaths_degree_le (paths : I → List V) (cuts : V → Finset ℕ) (D : ℕ)
    (spacing : ∀ v r, r+D < (occurrences (fun i => (paths i).toFinset) v).card →
      ¬Disjoint (cuts v) (Ioc r (r+D))) (w : V × ℕ) :
    (occurrences (fun i => (cutListVertexPaths paths cuts i).toFinset) w).card ≤ D := by
  classical
  obtain ⟨v,k⟩ := w
  let copies := occurrences (fun i => (cutListVertexPaths paths cuts i).toFinset) (v,k)
  let rank (i : I) := listVertexArrivalRank paths i v
  let occupied := copies.image rank
  have evidence {r : ℕ} (on : r ∈ occupied) :
      r < (occurrences (fun i => (paths i).toFinset) v).card ∧ degreeBlockAt (cuts v) r = k := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp on
    have inCopy : (v,k) ∈ cutListVertexPaths paths cuts i :=
      List.mem_toFinset.mp ((mem_occurrences (marks := fun j : I =>
        (cutListVertexPaths paths cuts j).toFinset)).mp hi)
    obtain ⟨seen, same⟩ := mem_rankedListVertexPaths.mp inCopy
    exact ⟨listVertexArrivalRank_lt_degree seen, same⟩
  have cardEq : occupied.card = copies.card := by
    apply card_image_of_injOn
    apply (predecessor_count_injective (occurrences (fun j => (paths j).toFinset) v)).mono
    intro i on
    have present : (v,k) ∈ cutListVertexPaths paths cuts i :=
      List.mem_toFinset.mp ((mem_occurrences (marks := fun j : I =>
        (cutListVertexPaths paths cuts j).toFinset)).mp on)
    exact mem_occurrences.mpr (List.mem_toFinset.mpr (mem_rankedListVertexPaths.mp present).1)
  change copies.card ≤ D
  rw [← cardEq]
  by_cases empty : occupied.Nonempty
  · let low := occupied.min' empty
    have lowOn : low ∈ occupied := min'_mem _ _
    have included : occupied ⊆ Ico low (low+D) := by
      intro r on
      have lower : low ≤ r := min'_le _ _ on
      apply mem_Ico.mpr
      refine ⟨lower, ?_⟩
      by_contra! tooFar
      have same := (evidence lowOn).2.trans (evidence on).2.symm
      have close : degreeBlockAt (cuts v) low = degreeBlockAt (cuts v) (low+D) :=
        le_antisymm (degreeBlockAt_mono _ (Nat.le_add_right _ _))
          ((degreeBlockAt_mono _ tooFar).trans same.ge)
      exact spacing v low (tooFar.trans_lt (evidence on).1)
        ((degreeBlockAt_eq_iff (Nat.le_add_right _ _)).mp close)
    exact (card_le_card included).trans_eq (by simp)
  · simp [not_nonempty_iff_eq_empty.mp empty]

/-- Charge at most one copy per used vertex plus one per chosen cut. -/
theorem cutListVertexPaths_support_le (paths : I → List V) (cuts : V → Finset ℕ) :
    let used := univ.biUnion fun i => (paths i).toFinset
    (univ.biUnion fun i => (cutListVertexPaths paths cuts i).toFinset).card ≤
      used.card + ∑ v ∈ used, (cuts v).card := by
  classical
  let used : Finset V := univ.biUnion fun i => (paths i).toFinset
  let labels (v : V) := (range ((cuts v).card+1)).image fun k => (v,k)
  have included : (univ.biUnion fun i => (cutListVertexPaths paths cuts i).toFinset) ⊆
      used.biUnion labels := by
    intro x on
    obtain ⟨v,k⟩ := x
    obtain ⟨i, _, inRow⟩ := mem_biUnion.mp on
    obtain ⟨seen, rank⟩ := mem_rankedListVertexPaths.mp
      (show (v,k) ∈ cutListVertexPaths paths cuts i from List.mem_toFinset.mp inRow)
    have kFit : k < (cuts v).card+1 := by
      rw [← rank]
      exact Nat.lt_succ_of_le (card_filter_le _ _)
    exact mem_biUnion.mpr ⟨v, mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr seen⟩,
      mem_image.mpr ⟨k, mem_range.mpr kFit, rfl⟩⟩
  calc
    _ ≤ (used.biUnion labels).card := card_le_card included
    _ ≤ ∑ v ∈ used, ((cuts v).card+1) :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le.trans_eq (card_range _))
    _ = _ := by simp [sum_add_distrib, Nat.add_comm, used]

end

/-- When the lengths already satisfy the original upper cap, a
budgeted adaptive partition gives the original-average half-six caps. -/
theorem regularization_list_frozen_half_six_of_terminal_boundaries {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length) (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (cuts : Fin n → Finset ℕ)
    (spacing : let D := 4*(∑ j, (paths j).length)/n
      ∀ v r, r+D < (occurrences (fun i => (paths i).toFinset) v).card →
        ¬Disjoint (cuts v) (Ioc r (r+D)))
    (budget : let used := univ.biUnion fun i => (paths i).toFinset
      used.card + ∑ v ∈ used, (cuts v).card ≤ n)
    (guard : HalfSixTerminalBoundariesSafe paths cuts) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 2*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let copies := cutListVertexPaths paths cuts
  have copiedSimple (i : Fin p) : (copies i).Nodup :=
    (simple i).map (fun _ _ eq => congrArg Prod.fst eq)
  have length (i : Fin p) : (copies i).length = (paths i).length := List.length_map _
  have mass : (∑ i, (copies i).length) = M := sum_congr rfl fun i _ => length i
  have cappedLength : ∀ i, (copies i).length ≤ 4*(∑ j, (copies j).length)/p := by
    intro i
    rw [length i, mass]
    exact lengthCap i
  have cappedDegree : ∀ v, (occurrences (fun i => (copies i).toFinset) v).card ≤ 4*(∑ j, (copies j).length)/n := by
    intro v
    rw [mass]
    exact cutListVertexPaths_degree_le paths cuts D spacing v
  have result := regularization_list_frozen_half_six_of_fitting_rows copies copiedSimple
    (cutListVertexPaths_halfFree_six_of_terminal_boundaries simple free (fun {_ _ _ _} => unique) cuts guard)
    hn hp (mass.symm ▸ dense) (mass.symm ▸ long) cappedLength cappedDegree
    ((cutListVertexPaths_support_le paths cuts).trans budget)
  simpa only [mass] using result

/-- The adaptive criterion gives the same original caps for distinct
nonempty input and output, with the distinct-family retention factor. -/
theorem regularization_literal_frozen_half_six_of_terminal_boundaries {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (cuts : Fin n → Finset ℕ)
    (spacing : let D := 4*(∑ j, (paths j).length)/n
      ∀ v r, r+D < (occurrences (fun i => (paths i).toFinset) v).card →
        ¬Disjoint (cuts v) (Ioc r (r+D)))
    (budget : let used := univ.biUnion fun i => (paths i).toFinset
      used.card + ∑ v ∈ used, (cuts v).card ≤ n)
    (guard : HalfSixTerminalBoundariesSafe paths cuts) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ 8*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,rows,injective,nonempty,rowsSimple,safe,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 8) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => by
        obtain ⟨v,vFit,q,qFit,rows,simple,safe,retained,upper,caps⟩ :=
          regularization_list_frozen_half_six_of_terminal_boundaries paths
            (fun i => (valid i).2) free (fun {_ _ _ _} => unique) hn hp dense long lengthCap
            cuts spacing budget guard
        exact ⟨v,vFit,q,qFit,rows,simple,safe,retained.trans (by omega),upper,caps⟩)
  exact ⟨v,vFit,q,qFit,rows,injective,fun i => ⟨nonempty i,rowsSimple i⟩,safe,lower,upper,caps⟩

namespace SourceAudit

private def shiftOnlyTerminal (offset : ℕ) (v : Fin 9) : ℕ := if v = 0 then offset else 0

private instance (offset : ℕ) (r : Fin 12) (x y : Fin 9 × ℕ) :
    Decidable (BeforeIn (shiftedListVertexPaths doubleTerminalRows 4 (shiftOnlyTerminal offset)) r x y) := by
  unfold BeforeIn
  infer_instance

private def doubleTerminalBridgeA (s : Fin 3) :
    Bridge (BeforeIn (shiftedListVertexPaths doubleTerminalRows 4 (shiftOnlyTerminal s.val))) 4 where
  vertex := ![(1,0),(2,0),(0,1),(3,0),(4,0),(0,0)]
  arc := ![4,5,6,7,0]
  river := 1
  distinctVertices := fun {_ _} => (by decide +kernel : ∀ i j : Fin 6,
    (![ (1,0),(2,0),(0,1),(3,0),(4,0),(0,0)] : Fin 6 → Fin 9 × ℕ) i =
      ![(1,0),(2,0),(0,1),(3,0),(4,0),(0,0)] j → i=j) _ _
  distinctArcs := fun {_ _} => (by decide +kernel : ∀ i j : Fin 5,
    (![4,5,6,7,0] : Fin 5 → Fin 12) i = ![4,5,6,7,0] j → i=j) _ _
  river_ne_arc := by decide +kernel
  riverStep := by fin_cases s <;> decide +kernel
  arcStep i := by fin_cases s <;> fin_cases i <;> decide +kernel

private def doubleTerminalBridgeB :
    Bridge (BeforeIn (shiftedListVertexPaths doubleTerminalRows 4 (shiftOnlyTerminal 3))) 4 where
  vertex := ![(5,0),(6,0),(0,2),(7,0),(8,0),(0,1)]
  arc := ![8,9,10,11,2]
  river := 3
  distinctVertices := fun {_ _} => (by decide +kernel : ∀ i j : Fin 6,
    (![(5,0),(6,0),(0,2),(7,0),(8,0),(0,1)] : Fin 6 → Fin 9 × ℕ) i =
      ![(5,0),(6,0),(0,2),(7,0),(8,0),(0,1)] j → i=j) _ _
  distinctArcs := fun {_ _} => (by decide +kernel : ∀ i j : Fin 5,
    (![8,9,10,11,2] : Fin 5 → Fin 12) i = ![8,9,10,11,2] j → i=j) _ _
  river_ne_arc := by decide +kernel
  riverStep := by decide +kernel
  arcStep := by decide +kernel

/-- With untouched low-degree vertices, no width-four phase at the
common terminal keeps this family half-six-free. -/
theorem doubleTerminalRows_no_width_four_shift (s : ℕ) (fit : s < 4) :
    ¬ HalfBridgeFree (BeforeIn (shiftedListVertexPaths doubleTerminalRows 4 (shiftOnlyTerminal s))) 6 := by
  intro free
  by_cases small : s < 3
  · let label : Fin 3 := ⟨s,small⟩
    exact free (by decide) (doubleTerminalBridgeA label) (by decide : (0 : Fin 12) < 1)
  · have same : s = 3 := by omega
    subst s
    exact free (by decide) doubleTerminalBridgeB (by decide : (2 : Fin 12) < 3)

private def doubleTerminalAdaptiveLabel (v : Fin 11) : Fin 9 × ℕ :=
  ![(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(0,1),(0,2)] v

theorem doubleTerminalAdaptiveRows_consecutive (i : Fin 12) :
    (doubleTerminalAdaptiveRows i).map doubleTerminalAdaptiveLabel =
      cutListVertexPaths doubleTerminalRows (fun v => if v = 0 then {3, 5} else ∅) i := by
  fin_cases i <;> decide +kernel

/-- Two adaptive boundaries at the terminal keep all twenty-four
incidences with eleven labels and satisfy the caps at budgets 24 and 12. -/
theorem doubleTerminalAdaptiveRows_within_caps :
    (11 : ℕ) ≤ 24 ∧ Function.Injective doubleTerminalAdaptiveRows ∧
      (∀ i, doubleTerminalAdaptiveRows i ≠ [] ∧ (doubleTerminalAdaptiveRows i).Nodup) ∧
      (∑ i, (doubleTerminalAdaptiveRows i).length) = 24 ∧
      (∑ i, (doubleTerminalAdaptiveRows i).length) = ∑ i, (doubleTerminalRows i).length ∧
      HalfBridgeFree (Before doubleTerminalAdaptiveRows) 6 ∧
      frozenListCaps 24 12 24 doubleTerminalAdaptiveRows := by
  have rowsInj : Function.Injective doubleTerminalAdaptiveRows := by
    intro i j same
    exact (by decide +kernel : ∀ i j : Fin 12,
      doubleTerminalAdaptiveRows i = doubleTerminalAdaptiveRows j → i = j) i j same
  refine ⟨by decide, rowsInj, by decide +kernel, by decide +kernel, by decide +kernel,
    doubleTerminalAdaptiveRows_halfFree 6, ?_⟩
  have degrees : ∀ v : Fin 11,
      1 ≤ (occurrences (fun i => (doubleTerminalAdaptiveRows i).toFinset) v).card ∧
        (occurrences (fun i => (doubleTerminalAdaptiveRows i).toFinset) v).card ≤ 4 := by
    decide +kernel
  have lengths : ∀ i : Fin 12, (doubleTerminalAdaptiveRows i).length = 2 := by
    decide +kernel
  constructor
  · intro v
    obtain ⟨lower, upper⟩ := degrees v
    constructor
    · norm_num
      have one : (1 : ℝ) ≤ (occurrences (fun i => (doubleTerminalAdaptiveRows i).toFinset) v).card := by
        exact_mod_cast lower
      exact (by norm_num : (1/4 : ℝ) ≤ 1).trans one
    · norm_num
      exact_mod_cast upper
  · intro i
    rw [lengths]
    norm_num

end SourceAudit

end OnlineReachabilityPreservers
