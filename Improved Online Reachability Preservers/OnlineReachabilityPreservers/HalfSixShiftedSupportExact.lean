import OnlineReachabilityPreservers.HalfSixShiftedVertexBlocks

/-! Minimize the active vertex support over admissible shifts. -/

namespace OnlineReachabilityPreservers

open Finset

private theorem image_predecessor_counts {I : Type*} [LinearOrder I] (rows : Finset I) :
    rows.image (fun i => (predecessors rows i).card) = range rows.card := by
  apply eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    apply mem_range.mpr
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun eq => ?_⟩
    have impossible : i ∈ predecessors rows i := eq.symm ▸ hi
    have both : i ∈ rows ∧ i < i := by simpa only [predecessors, mem_filter] using impossible
    exact (lt_irrefl i) both.2
  · rw [card_range, card_image_of_injOn (predecessor_count_injective rows)]

private theorem image_shifted_ranks {D d s : ℕ} (positive : 0 < D) (nonempty : 0 < d) (fit : s < D) :
    (range d).image (fun r => (r+s)/D) = range ((d-1+s)/D+1) := by
  apply Subset.antisymm
  · intro k on
    obtain ⟨r, hr, rfl⟩ := mem_image.mp on
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.add_le_add_right (by have bound := mem_range.mp hr; omega : r ≤ d-1) _)))
  · intro k on
    have bound := (Nat.le_div_iff_mul_le positive).mp (Nat.le_of_lt_succ (mem_range.mp on))
    by_cases zero : k = 0
    · exact mem_image.mpr ⟨0, mem_range.mpr nonempty, by simp [zero, Nat.div_eq_of_lt fit]⟩
    let r := k*D-s
    have big : D ≤ k*D := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right D (Nat.pos_of_ne_zero zero)
    have index : r+s = k*D := by dsimp [r]; omega
    exact mem_image.mpr ⟨r, mem_range.mpr (by omega), by rw [index, Nat.mul_div_cancel _ positive]⟩

/-- Count the active shifted copies without charging empty block slots. -/
theorem shiftedListVertexPaths_support_exact {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]
    (paths : I → List V) {D : ℕ} (positive : 0 < D) (shift : V → ℕ) (fits : ∀ v, shift v < D) :
    let active := univ.biUnion fun i => (paths i).toFinset
    let deg (v : V) := (occurrences (fun i => (paths i).toFinset) v).card
    (univ.biUnion fun i => (shiftedListVertexPaths paths D shift i).toFinset).card =
      ∑ v ∈ active, ((deg v - 1 + shift v) / D + 1) := by
  classical
  let active : Finset V := univ.biUnion fun i => (paths i).toFinset
  let rows (v : V) := occurrences (fun i => (paths i).toFinset) v
  let blocks (v : V) := range (((rows v).card - 1 + shift v) / D + 1)
  let labels (v : V) := (blocks v).image fun k => (v,k)
  have supported {v : V} (on : v ∈ active) : 0 < (rows v).card := by
    obtain ⟨i, _, present⟩ := mem_biUnion.mp on
    exact card_pos.mpr ⟨i, mem_occurrences.mpr present⟩
  have perVertex {v : V} (on : v ∈ active) :
      ((rows v).image (fun i => (listVertexArrivalRank paths i v + shift v)/D)) = blocks v := by
    change _ = range (((rows v).card - 1 + shift v) / D + 1)
    rw [← image_shifted_ranks positive (supported on) (fits v), ← image_predecessor_counts (rows v), image_image]
    rfl
  have supports :
      (univ.biUnion fun i => (shiftedListVertexPaths paths D shift i).toFinset) = active.biUnion labels := by
    ext val
    obtain ⟨v,k⟩ := val
    constructor
    · intro mem
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp mem
      obtain ⟨present, rank⟩ := mem_shiftedListVertexPaths.mp (List.mem_toFinset.mp hi)
      have on : v ∈ active := mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr present⟩
      have idx : k ∈ blocks v := by
        rw [← perVertex on]
        exact mem_image.mpr ⟨i, mem_occurrences.mpr (List.mem_toFinset.mpr present), rank⟩
      exact mem_biUnion.mpr ⟨v, on, mem_image.mpr ⟨k, idx, rfl⟩⟩
    · intro mem
      obtain ⟨a, aIn, aMem⟩ := mem_biUnion.mp mem
      obtain ⟨k', kIn, equality⟩ := mem_image.mp aMem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj equality
      rw [← perVertex aIn] at kIn
      obtain ⟨i, iIn, rank⟩ := mem_image.mp kIn
      exact mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr (mem_shiftedListVertexPaths.mpr
        ⟨List.mem_toFinset.mp ((mem_occurrences (marks := fun j : I => (paths j).toFinset)).mp iIn), rank⟩)⟩
  have apart : (active : Set V).PairwiseDisjoint labels := by
    intro v _ w _ ne
    apply Finset.disjoint_left.mpr
    intro pair hv hw
    obtain ⟨_, _, rfl⟩ := mem_image.mp hv
    obtain ⟨_, _, eq⟩ := mem_image.mp hw
    exact ne (congrArg Prod.fst eq).symm
  change (univ.biUnion fun i => (shiftedListVertexPaths paths D shift i).toFinset).card = _
  rw [supports, card_biUnion apart]
  refine sum_congr rfl fun v _ => ?_
  rw [show labels v = (blocks v).image (fun k => (v,k)) from rfl,
    card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)]
  exact card_range _

/-- Sum the ordinary active block counts, with one extra block exactly
at vertices whose admissible shifts all advance the last block. -/
def minimumShiftedVertexSupport {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]
    (paths : I → List V) (D : ℕ) (allowed : V → Finset ℕ) : ℕ :=
  ∑ v ∈ univ.biUnion (fun i => (paths i).toFinset),
    let last := (occurrences (fun i => (paths i).toFinset) v).card - 1
    last/D + 1 + if (allowed v ∩ range (D - last%D)).Nonempty then 0 else 1

/-- Independent per-vertex choices attain the minimum number of active
copies over the prescribed sets of permissible offsets. -/
theorem exists_minimum_shifted_vertex_support {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]
    (paths : I → List V) {D : ℕ} (positive : 0 < D) (allowed : V → Finset ℕ)
    (fits : ∀ v, allowed v ⊆ range D)
    (possible : ∀ v ∈ univ.biUnion (fun i => (paths i).toFinset), (allowed v).Nonempty) :
    let used := univ.biUnion (fun i => (paths i).toFinset)
    let support (s) := (univ.biUnion fun i => (shiftedListVertexPaths paths D s i).toFinset).card
    ∃ shift : V → ℕ, (∀ v, shift v < D) ∧ (∀ v ∈ used, shift v ∈ allowed v) ∧
      support shift = minimumShiftedVertexSupport paths D allowed ∧
      ∀ other : V → ℕ, (∀ v, other v < D) → (∀ v ∈ used, other v ∈ allowed v) →
        support shift ≤ support other := by
  classical
  let used : Finset V := univ.biUnion (fun i => (paths i).toFinset)
  let last (v : V) := (occurrences (fun i => (paths i).toFinset) v).card - 1
  let cheap (v : V) := allowed v ∩ range (D - last v % D)
  have select (v : V) : ∃ s < D, v ∈ used →
      s ∈ allowed v ∧ ((cheap v).Nonempty → s ∈ cheap v) := by
    by_cases on : v ∈ used
    · by_cases room : (cheap v).Nonempty
      · obtain ⟨s, hs⟩ := room
        have hAllowed := (mem_inter.mp hs).1
        exact ⟨s, mem_range.mp (fits v hAllowed), fun _ => ⟨hAllowed, fun _ => hs⟩⟩
      · obtain ⟨s, hs⟩ := possible v on
        exact ⟨s, mem_range.mp (fits v hs), fun _ => ⟨hs, fun contrary => (room contrary).elim⟩⟩
    · exact ⟨0, positive, fun contradiction => (on contradiction).elim⟩
  choose shift fit chosen using select
  have allowedChosen (v : V) (on : v ∈ used) := (chosen v on).1
  have localCost {v : V} {s : ℕ} (hs : s < D) :
      (last v+s)/D+1 = last v/D+1+if s < D-last v%D then 0 else 1 := by
    rw [shifted_last_block_count positive hs]
    omega
  have formula : (univ.biUnion fun i => (shiftedListVertexPaths paths D shift i).toFinset).card =
      minimumShiftedVertexSupport paths D allowed := by
    rw [shiftedListVertexPaths_support_exact paths positive shift fit, minimumShiftedVertexSupport]
    apply sum_congr rfl
    intro v on
    change (last v+shift v)/D+1 = last v/D+1+if (cheap v).Nonempty then 0 else 1
    rw [localCost (fit v)]
    congr 1
    have iff : shift v < D-last v%D ↔ (cheap v).Nonempty := by
      refine ⟨fun small => ⟨shift v, mem_inter.mpr ⟨allowedChosen v on, mem_range.mpr small⟩⟩, ?_⟩
      exact fun available => mem_range.mp (mem_inter.mp ((chosen v on).2 available)).2
    by_cases room : (cheap v).Nonempty
    · simp [room, iff.mpr room]
    · have notSmall : ¬ shift v < D-last v%D := fun small => room (iff.mp small)
      simp [room,notSmall]
  refine ⟨shift, fit, allowedChosen, formula, fun other otherFit otherAllowed => ?_⟩
  change (univ.biUnion fun i => (shiftedListVertexPaths paths D shift i).toFinset).card ≤
    (univ.biUnion fun i => (shiftedListVertexPaths paths D other i).toFinset).card
  rw [formula, shiftedListVertexPaths_support_exact paths positive other otherFit, minimumShiftedVertexSupport]
  apply sum_le_sum
  intro v on
  change last v/D+1+(if (cheap v).Nonempty then 0 else 1) ≤ (last v+other v)/D+1
  rw [localCost (otherFit v)]
  by_cases room : (cheap v).Nonempty
  · simp [room]
  · have outside : ¬ other v < D-last v%D := fun small =>
      room ⟨other v, mem_inter.mpr ⟨otherAllowed v on, mem_range.mpr small⟩⟩
    simp [room,outside]

/-- Shifts that keep all the backward terminal pairs together. -/
noncomputable def backwardTerminalKeepingShifts {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]
    (paths : I → List V) (v : V) (D : ℕ) : Finset ℕ :=
  range D \ backwardTerminalForbiddenShifts paths v D

local notation "Before" => SourceAudit.BeforeIn

private theorem terminal_interval_bounds {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]
    {paths : I → List V} (free : HalfBridgeFree (Before paths) 6) (v : V)
    {pair : ℕ × ℕ} (member : pair ∈ backwardTerminalRankIntervals paths v) :
    pair.1 ≤ pair.2 ∧ pair.2 < (occurrences (fun j => (paths j).toFinset) v).card := by
  classical
  obtain ⟨rows, on, rfl⟩ := mem_image.mp member
  obtain ⟨p, _, r, a⟩ := (mem_filter.mp on).2
  dsimp only
  rw [r,a]
  have bound := predecessor_count_mono (occurrences (fun j => (paths j).toFinset) v)
    (le_of_not_gt (free (by decide) p.triangle))
  have present : v ∈ paths (p.triangle.arc 1) :=
    (congrArg (fun x => x ∈ paths (p.triangle.arc 1)) p.terminal).mp (p.triangle.arcStep 1).2.1
  let arrivals := occurrences (fun j => (paths j).toFinset) v
  have included : listVertexArrivalRank paths (p.triangle.arc 1) v ∈ arrivals.image
      (fun i => (predecessors arrivals i).card) :=
    mem_image.mpr ⟨p.triangle.arc 1, mem_occurrences.mpr (List.mem_toFinset.mpr present), rfl⟩
  rw [image_predecessor_counts] at included
  exact ⟨bound, mem_range.mp included⟩

/-- Under the pair-keeping certificate, the budget test can use the
minimum active support over the allowed shifts. -/
theorem exists_minimum_shiftedListVertexPaths_halfFree_six {I V : Type*}
    [LinearOrder I] [Fintype I] [DecidableEq V]
    {paths : I → List V} (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    {D : ℕ} (positive : 0 < D)
    (room : ∀ v, D < (occurrences (fun i => (paths i).toFinset) v).card →
      (backwardTerminalForbiddenShifts paths v D).card < D) :
    let allowed (v) := backwardTerminalKeepingShifts paths v D
    let used := univ.biUnion (fun i => (paths i).toFinset)
    let support (s) := (univ.biUnion fun i => (shiftedListVertexPaths paths D s i).toFinset).card
    ∃ shift : V → ℕ, (∀ v, shift v < D) ∧ (∀ v ∈ used, shift v ∈ allowed v) ∧
      support shift = minimumShiftedVertexSupport paths D allowed ∧
      HalfBridgeFree (Before (shiftedListVertexPaths paths D shift)) 6 ∧
      ∀ other : V → ℕ, (∀ v, other v < D) → (∀ v ∈ used, other v ∈ allowed v) →
        support shift ≤ support other := by
  classical
  let allowed (v) := backwardTerminalKeepingShifts paths v D
  have ordered (v : V) : ∀ pair ∈ backwardTerminalRankIntervals paths v, pair.1 ≤ pair.2 :=
    fun _ on => (terminal_interval_bounds free v on).1
  have possible (v : V) : (allowed v).Nonempty := by
    by_cases low : (occurrences (fun i => (paths i).toFinset) v).card ≤ D
    · have keep : ∀ pair ∈ backwardTerminalRankIntervals paths v,
          (pair.1+0)/D = (pair.2+0)/D := by
        intro pair on
        obtain ⟨order, high⟩ := terminal_interval_bounds free v on
        have hi := high.trans_le low
        simp only [Nat.add_zero, Nat.div_eq_of_lt (lt_of_le_of_lt order hi), Nat.div_eq_of_lt hi]
      have outside := (block_shift_keeps_intervals_iff (backwardTerminalRankIntervals paths v)
        Prod.fst Prod.snd positive (ordered v) positive).mp keep
      exact ⟨0, mem_sdiff.mpr ⟨mem_range.mpr positive, outside⟩⟩
    · have smaller : (backwardTerminalForbiddenShifts paths v D).card < (range D).card := by
        simpa only [card_range] using room v (Nat.lt_of_not_ge low)
      obtain ⟨s, hs, outside⟩ := exists_mem_notMem_of_card_lt_card smaller
      exact ⟨s, mem_sdiff.mpr ⟨hs,outside⟩⟩
  obtain ⟨shift, fits, selected, count, optimal⟩ :=
    exists_minimum_shifted_vertex_support paths positive allowed (fun _ => sdiff_subset)
      (fun v _ => possible v)
  refine ⟨shift, fits, selected, count, ?_, optimal⟩
  apply shiftedListVertexPaths_halfFree_six_of_terminal_pairs simple free (fun {_ _ _ _} => unique)
  intro v p back
  have present : v ∈ paths p.triangle.river :=
    (congrArg (fun x => x ∈ paths p.triangle.river) p.terminal).mp p.triangle.riverStep.2.1
  have root := selected v (mem_biUnion.mpr ⟨p.triangle.river, mem_univ _, List.mem_toFinset.mpr present⟩)
  have keep := (block_shift_keeps_intervals_iff (backwardTerminalRankIntervals paths v)
    Prod.fst Prod.snd positive (ordered v) (fits v)).mpr (mem_sdiff.mp root).2
  exact keep _ (mem_image.mpr ⟨(p.triangle.river, p.triangle.arc 1),
    mem_filter.mpr ⟨mem_univ _, p, back, rfl, rfl⟩, rfl⟩)

/-- Use the exact minimum support over pair-keeping phases at the
starting degree width, then peel at the original averages. -/
theorem regularization_list_frozen_half_six_of_minimum_shifted_support {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (room : let D := 4*(∑ i, (paths i).length)/n
      ∀ v, D < (occurrences (fun i => (paths i).toFinset) v).card →
        (backwardTerminalForbiddenShifts paths v D).card < D)
    (budget : let D := 4*(∑ i, (paths i).length)/n
      minimumShiftedVertexSupport paths D (fun v => backwardTerminalKeepingShifts paths v D) ≤ n) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 2*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  have Dpos : 0 < 4*(∑ i, (paths i).length)/n := Nat.div_pos (by omega) hn
  obtain ⟨shift, _, _, count, safe, _⟩ := exists_minimum_shiftedListVertexPaths_halfFree_six
    simple free (fun {_ _ _ _} => unique) Dpos room
  exact regularization_list_frozen_half_six_of_fitting_vertex_shift paths simple shift hn hp dense long
    lengthCap safe (count.trans_le budget)

/-- The same minimum-support criterion applies to distinct nonempty input. -/
theorem regularization_literal_frozen_half_six_of_minimum_shifted_support {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (room : let D := 4*(∑ i, (paths i).length)/n
      ∀ v, D < (occurrences (fun i => (paths i).toFinset) v).card →
        (backwardTerminalForbiddenShifts paths v D).card < D)
    (budget : let D := 4*(∑ i, (paths i).length)/n
      minimumShiftedVertexSupport paths D (fun v => backwardTerminalKeepingShifts paths v D) ≤ n) :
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
          regularization_list_frozen_half_six_of_minimum_shifted_support paths
            (fun i => (valid i).2) free (fun {_ _ _ _} => unique) hn hp dense long lengthCap room budget
        exact ⟨v,vFit,q,qFit,rows,simple,safe,retained.trans (by omega),upper,caps⟩)
  exact ⟨v,vFit,q,qFit,rows,injective,fun i => ⟨nonempty i,rowsSimple i⟩,safe,lower,upper,caps⟩

namespace SourceAudit

private theorem uniqueTerminalRows_rank_intervals (v : Fin 16) :
    backwardTerminalRankIntervals uniqueTerminalRows v =
      if v = 2 then {(1,4)} else ∅ := by
  classical
  apply Subset.antisymm
  · intro pair on
    obtain ⟨rows, existsPattern, rfl⟩ := mem_image.mp on
    obtain ⟨pattern, _, r, a⟩ := (mem_filter.mp existsPattern).2
    obtain ⟨terminal, river, arc⟩ := uniqueTerminalRows_terminal_pattern_pair pattern
    rw [r,a,river,arc,terminal]
    decide +kernel
  · intro pair on
    split at on
    · rename_i root
      obtain rfl := mem_singleton.mp on
      subst v
      obtain ⟨pattern, backward, _⟩ := uniqueTerminalRows_terminal_block_widths.1
      obtain ⟨_, river, arc⟩ := uniqueTerminalRows_terminal_pattern_pair pattern
      refine mem_image.mpr ⟨(pattern.triangle.river, pattern.triangle.arc 1),
        mem_filter.mpr ⟨mem_univ _, pattern, backward, rfl, rfl⟩, ?_⟩
      dsimp only
      rw [river,arc]
      decide +kernel
    · exact (notMem_empty _ on).elim

/-- The minimum pair-keeping support is nine at width four and eight at
width five. At width five a twelve-label budget fits the exact count
even though the earlier uniform support charge exceeds that budget. -/
theorem uniqueTerminalRows_minimum_shifted_support :
    minimumShiftedVertexSupport uniqueTerminalRows 4
        (fun v => backwardTerminalKeepingShifts uniqueTerminalRows v 4) = 9 ∧
    minimumShiftedVertexSupport uniqueTerminalRows 5
        (fun v => backwardTerminalKeepingShifts uniqueTerminalRows v 5) = 8 ∧
    5 * 12 < 5 * (univ.biUnion fun i => (uniqueTerminalRows i).toFinset).card +
      2 * (∑ i, (uniqueTerminalRows i).length) := by
  have allowed (D : ℕ) (v : Fin 16) :
      backwardTerminalKeepingShifts uniqueTerminalRows v D =
        range D \ (((if v = 2 then {(1,4)} else ∅ : Finset (ℕ × ℕ)).biUnion
          fun pair => Ioc pair.1 pair.2).image (shiftAtBoundary D)) := by
    unfold backwardTerminalKeepingShifts backwardTerminalForbiddenShifts
    rw [uniqueTerminalRows_rank_intervals]
  simp only [minimumShiftedVertexSupport, allowed]
  decide +kernel

end SourceAudit

end OnlineReachabilityPreservers
