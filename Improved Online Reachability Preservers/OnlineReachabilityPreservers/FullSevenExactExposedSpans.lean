import OnlineReachabilityPreservers.FullSevenExposedTriangleSpans

/-! Exact exposure under unique intersections and protection of short rank intervals. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [DecidableEq V]

/-- The unique common label belongs to every closing comparison for this pair. -/
theorem CyclicTriangleClosingStep.shared_endpoint {paths : I → List V}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {i j : I} {x y label : V} (step : CyclicTriangleClosingStep paths i j x y)
    (onFirst : label ∈ paths i) (onSecond : label ∈ paths j) :
    label = x ∨ label = y := by
  obtain ⟨different, closes, k, z, _, _, steps⟩ := step
  rcases steps with ⟨neighbor, _⟩ | ⟨_, neighbor⟩
  · exact Or.inr (unique different onFirst onSecond closes.2.1 neighbor.1)
  · exact Or.inl (unique different onFirst onSecond closes.1 neighbor.2.1)

private theorem CyclicTriangleClosingStep.exists_shared_label {paths : I → List V}
    {i j : I} {x y : V} (step : CyclicTriangleClosingStep paths i j x y) :
    ∃ label, label ∈ paths i ∧ label ∈ paths j := by
  obtain ⟨_, closes, k, z, _, _, steps⟩ := step
  rcases steps with ⟨neighbor, _⟩ | ⟨_, neighbor⟩
  · exact ⟨y, closes.2.1, neighbor.1⟩
  · exact ⟨x, closes.1, neighbor.2.1⟩

variable [LinearOrder I] [Fintype I]

private theorem exposed_cyclic_triangle_of_div_ne {paths : I → List V}
    (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    {L : ℕ} (positive : 0 < L) (offset : I → Fin L) {i j : I} {x y : V}
    (long : L < (paths i).length)
    (step : CyclicTriangleClosingStep paths i j x y)
    (separate : ((paths i).idxOf x + (offset i).val)/L ≠ ((paths i).idxOf y + (offset i).val)/L) :
    ExposedCyclicTriangleRowPair paths
      (packedPathPiece indexes (shiftedRankCuts (fun i => (paths i).length) offset)) (·.fst) i j := by
  let len (i : I) := (paths i).length
  let cuts := shiftedRankCuts len offset
  have onX := step.2.1.1
  have onY := step.2.1.2.1
  let blockX : PackedBlockIndex cuts := ⟨i, ⟨_, packedPathBlock_bound indexes cuts onX⟩⟩
  let blockY : PackedBlockIndex cuts := ⟨i, ⟨_, packedPathBlock_bound indexes cuts onY⟩⟩
  refine ⟨x, y, step, blockX, blockY, ?_, rfl, rfl, ?_, ?_⟩
  · intro together
    have sameBlock : packedPathBlock indexes cuts i x = packedPathBlock indexes cuts i y := by
      change blockX.snd.val = blockY.snd.val
      exact congrArg (fun block : PackedBlockIndex cuts => block.snd.val) together
    rw [packedPathBlock_mem indexes cuts onX, packedPathBlock_mem indexes cuts onY] at sameBlock
    have rankOrder : indexes.rank i ⟨x,onX⟩ ≤ indexes.rank i ⟨y,onY⟩ := by
      change (indexes.rank i ⟨x,onX⟩).val ≤ (indexes.rank i ⟨y,onY⟩).val
      simpa only [ordered] using step.2.1.2.2.le
    exact separate (by simpa only [ordered] using
      (rankBlock_shifted_eq_iff_equal_div len positive offset long rankOrder).mp sameBlock)
  · exact (mem_packedPathPiece indexes cuts _ _).mpr ⟨onX, rfl⟩
  · exact (mem_packedPathPiece indexes cuts _ _).mpr ⟨onY, rfl⟩

private theorem crossed_cyclic_triangle_spans_subset_exposed {paths : I → List V}
    (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {L : ℕ} (positive : 0 < L) (offset : I → Fin L) :
    ((cyclicTriangleOriginalRowPairs paths).filter (fun pair => L < (paths pair.1).length)).filter (fun pair =>
      (cyclicTriangleRowLower paths pair+(offset pair.1).val)/L ≠
      (cyclicTriangleRowUpper paths pair+(offset pair.1).val)/L) ⊆
    exposedCyclicTriangleRowPairs paths
      (packedPathPiece indexes (shiftedRankCuts (fun i => (paths i).length) offset)) (·.fst) := by
  classical
  rintro ⟨i,j⟩ inside
  obtain ⟨present,crosses⟩ := mem_filter.mp inside
  obtain ⟨original,long⟩ := mem_filter.mp present
  refine mem_filter.mpr ⟨original, ?_⟩
  obtain ⟨ne, k, ki, kj, x, y, z, closes, returns⟩ := (mem_filter.mp original).2
  let firstStep : CyclicTriangleClosingStep paths i j x y := ⟨ne, closes, k, z, ki, kj, returns⟩
  obtain ⟨label, onFirst, onSecond⟩ := firstStep.exists_shared_label
  by_contra absent
  let block (position : ℕ) := (position+(offset i).val)/L
  have sameForStep {a b : V} (step : CyclicTriangleClosingStep paths i j a b) :
      block ((paths i).idxOf a) = block ((paths i).idxOf b) := by
    by_contra split
    exact absent (exposed_cyclic_triangle_of_div_ne indexes ordered positive offset long step split)
  have allAt (rank : ℕ) (inRanks : rank ∈ cyclicTriangleRowPositions paths i j) :
      block rank = block ((paths i).idxOf label) := by
    obtain ⟨v,vSupport,rfl⟩ := mem_image.mp inRanks
    obtain ⟨_,a,b,step,eq⟩ := mem_filter.mp vSupport
    have same := sameForStep step
    rcases eq with rfl | rfl <;>
      rcases step.shared_endpoint (@unique) onFirst onSecond with rfl | rfl
    · rfl
    · exact same
    · exact same.symm
    · rfl
  have nonempty : (cyclicTriangleRowPositions paths i j).Nonempty :=
    ⟨_, mem_image.mpr ⟨x, mem_filter.mpr ⟨List.mem_toFinset.mpr closes.1, x, y, firstStep, Or.inl rfl⟩, rfl⟩⟩
  apply crosses
  unfold cyclicTriangleRowLower cyclicTriangleRowUpper
  dsimp only
  rw [dite_eq_left nonempty, dite_eq_left nonempty]
  exact (allAt _ (min'_mem _ _)).trans (allAt _ (max'_mem _ _)).symm

/-- Under unique intersections the rank envelope crosses a shifted
boundary exactly when a closing comparison is actually split. -/
theorem exposed_cyclic_triangle_rows_eq_crossed {paths : I → List V}
    (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {L : ℕ} (positive : 0 < L) (offset : I → Fin L) :
    exposedCyclicTriangleRowPairs paths
        (packedPathPiece indexes (shiftedRankCuts (fun i => (paths i).length) offset)) (·.fst) =
      ((cyclicTriangleOriginalRowPairs paths).filter (fun pair => L < (paths pair.1).length)).filter
        (fun pair => (cyclicTriangleRowLower paths pair+(offset pair.1).val)/L ≠
          (cyclicTriangleRowUpper paths pair+(offset pair.1).val)/L) :=
  le_antisymm (exposed_cyclic_triangle_rows_subset_crossed indexes ordered positive offset)
    (crossed_cyclic_triangle_spans_subset_exposed indexes ordered (@unique) positive offset)

private theorem exists_shifted_offset_without_crossing {L a b : ℕ}
    (positive : 0 < L) (ordered : a ≤ b) (short : b-a < L) :
    ∃ offset : Fin L, (a+offset.val)/L = (b+offset.val)/L := by
  obtain ⟨offset, bound⟩ := exists_shifted_offset_with_crossing_bound positive
    ({()} : Finset Unit) (fun _ => a) (fun _ => b) (fun _ _ => ordered)
  refine ⟨offset, ?_⟩
  by_contra split
  simp [split] at bound
  omega

/-- Contacts whose closing spans lie in a common short interval on a
given row can all be kept together using a single row offset. -/
theorem exists_shifted_offsets_exposing_only_exceptional_pairs {paths : I → List V}
    (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    {L : ℕ} (positive : 0 < L) (exceptions : Finset (I × I)) (lo hi : I → ℕ)
    (short : ∀ i, lo i ≤ hi i ∧ hi i-lo i < L)
    (fits : ∀ pair ∈ cyclicTriangleOriginalRowPairs paths, L < (paths pair.1).length →
      pair ∉ exceptions →
      lo pair.1 ≤ cyclicTriangleRowLower paths pair ∧ cyclicTriangleRowUpper paths pair ≤ hi pair.1) :
    ∃ offset : I → Fin L, exposedCyclicTriangleRowPairs paths
      (packedPathPiece indexes (shiftedRankCuts (fun i => (paths i).length) offset)) (·.fst) ⊆ exceptions := by
  classical
  have chooseOffset (i : I) :=
    exists_shifted_offset_without_crossing positive (short i).1 (short i).2
  choose offset intact using chooseOffset
  refine ⟨offset, ?_⟩
  intro pair exposed
  obtain ⟨present, split⟩ := mem_filter.mp
    (exposed_cyclic_triangle_rows_subset_crossed indexes ordered positive offset exposed)
  obtain ⟨original, long⟩ := mem_filter.mp present
  by_contra notExceptional
  obtain ⟨lower, upper⟩ := fits pair original long notExceptional
  have left := Nat.div_le_div_right (c := L) (Nat.add_le_add_right lower (offset pair.1).val)
  have right := Nat.div_le_div_right (c := L) (Nat.add_le_add_right upper (offset pair.1).val)
  have middle := Nat.div_le_div_right (c := L)
    (Nat.add_le_add_right (cyclicTriangleRowLower_le_upper paths pair) (offset pair.1).val)
  exact split (Nat.le_antisymm middle (right.trans ((intact pair.1).ge.trans left)))

/-- A short interval per long row protects all closing comparisons
except for an explicitly bounded set of ordered row pairs. -/
def HasSmallTriangleSpanExceptions {n p : ℕ} (paths : Fin p → List (Fin n)) : Prop :=
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  ∃ (exceptions : Finset (Fin p × Fin p)) (lo hi : Fin p → ℕ),
    5*exceptions.card ≤ M ∧
    (∀ i, lo i ≤ hi i ∧ hi i-lo i < L) ∧
    ∀ pair ∈ cyclicTriangleOriginalRowPairs paths, L < (paths pair.1).length →
      pair ∉ exceptions →
      lo pair.1 ≤ cyclicTriangleRowLower paths pair ∧ cyclicTriangleRowUpper paths pair ≤ hi pair.1

/-- Protecting the nonexceptional spans leaves at most M/5 exposed
pairs to repair and gives a frozen cutoff-seven witness of mass M/104. -/
theorem regularization_list_frozen_full_seven_of_small_triangle_span_exceptions {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (spanExceptions : 8*max n p < (∑ i, (paths i).length) → HasSmallTriangleSpanExceptions paths) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_full_seven_of_shifted_exposed_pair_budget
    paths simple (@unique) free hn hp dense long
  dsimp only
  intro high
  obtain ⟨exceptions, lo, hi, cost, short, fits⟩ := spanExceptions high
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  have positive := (four_average_width hp long).1
  obtain ⟨offset, caught⟩ :=
    exists_shifted_offsets_exposing_only_exceptional_pairs indexes (fun _ _ => rfl)
      positive exceptions lo hi short fits
  exact ⟨offset, (Nat.mul_le_mul_left 5 (card_le_card caught)).trans cost⟩

/-- The same protected intervals give a distinct nonempty witness at
the original averages for literal paths. -/
theorem regularization_literal_frozen_full_seven_of_small_triangle_span_exceptions {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (spanExceptions : 8*max n p < (∑ i, (paths i).length) → HasSmallTriangleSpanExceptions paths) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_small_triangle_span_exceptions
        paths simple (@unique) free hn hp dense long spanExceptions

end OnlineReachabilityPreservers
