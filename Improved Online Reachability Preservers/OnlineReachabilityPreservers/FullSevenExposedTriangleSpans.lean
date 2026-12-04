import OnlineReachabilityPreservers.FullSevenRepeatContacts
import OnlineReachabilityPreservers.FullSevenShiftedRankCuts

/-! Use independent shifts to expose fewer cyclic row pairs at cutoff seven. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

variable {I J V : Type*} [DecidableEq V]

/-- The original rank positions spanned by possible closing
comparisons of a specified ordered row pair. -/
noncomputable def cyclicTriangleRowPositions (paths : I → List V) (i j : I) : Finset ℕ := by
  classical
  exact ((paths i).toFinset.filter fun v =>
    ∃ x y, CyclicTriangleClosingStep paths i j x y ∧ (v = x ∨ v = y)).image (paths i).idxOf

noncomputable def cyclicTriangleRowLower (paths : I → List V) (pair : I × I) : ℕ := by
  classical
  let ranks := cyclicTriangleRowPositions paths pair.1 pair.2
  exact if someRank : ranks.Nonempty then ranks.min' someRank else 0

noncomputable def cyclicTriangleRowUpper (paths : I → List V) (pair : I × I) : ℕ := by
  classical
  let ranks := cyclicTriangleRowPositions paths pair.1 pair.2
  exact if someRank : ranks.Nonempty then ranks.max' someRank else 0

theorem cyclicTriangleRowLower_le_upper (paths : I → List V) (pair : I × I) :
    cyclicTriangleRowLower paths pair ≤ cyclicTriangleRowUpper paths pair := by
  classical
  unfold cyclicTriangleRowLower cyclicTriangleRowUpper
  dsimp only
  split_ifs with someRank
  · exact le_max' _ _ (min'_mem _ _)
  · exact le_rfl

theorem cyclicTriangleClosingStep_within {paths : I → List V} {i j : I} {x y : V}
    (step : CyclicTriangleClosingStep paths i j x y) :
    cyclicTriangleRowLower paths (i,j) ≤ (paths i).idxOf x ∧
      (paths i).idxOf y ≤ cyclicTriangleRowUpper paths (i,j) := by
  classical
  have left : (paths i).idxOf x ∈ cyclicTriangleRowPositions paths i j :=
    mem_image.mpr ⟨x, mem_filter.mpr ⟨List.mem_toFinset.mpr step.2.1.1, x, y, step, Or.inl rfl⟩, rfl⟩
  have right : (paths i).idxOf y ∈ cyclicTriangleRowPositions paths i j :=
    mem_image.mpr ⟨y, mem_filter.mpr ⟨List.mem_toFinset.mpr step.2.1.2.1, x, y, step, Or.inr rfl⟩, rfl⟩
  have someRank : (cyclicTriangleRowPositions paths i j).Nonempty := ⟨_, left⟩
  unfold cyclicTriangleRowLower cyclicTriangleRowUpper
  dsimp only
  rw [dite_eq_left someRank, dite_eq_left someRank]
  exact ⟨min'_le _ _ left, le_max' _ _ right⟩

/-- The width-truncated rank spans of cyclic row pairs whose first
row is longer than the width limit. Short rows have no cuts. -/
noncomputable def cyclicTriangleSpanCharge [Fintype I] (paths : I → List V) (L : ℕ) : ℕ :=
  ∑ pair ∈ (cyclicTriangleOriginalRowPairs paths).filter (fun pair => L < (paths pair.1).length),
    min L (cyclicTriangleRowUpper paths pair - cyclicTriangleRowLower paths pair)

section Packed

variable [LinearOrder I] [Fintype I]

/-- If a shifted cut separates two positions, its row is overlong
and their shifted quotients differ. -/
theorem divided_rank_ne_of_distinct_shifted_pieces {paths : I → List V}
    (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    {L : ℕ} (positive : 0 < L) (offset : I → Fin L)
    {a b : PackedBlockIndex (shiftedRankCuts (fun i => (paths i).length) offset)}
    (distinct : a ≠ b) (same : a.fst = b.fst)
    {x y} (onX : x ∈ packedPathPiece indexes _ a) (onY : y ∈ packedPathPiece indexes _ b)
    (forward : Before paths a.fst x y) :
    L < (paths a.fst).length ∧
      ((paths a.fst).idxOf x+(offset a.fst).val)/L ≠
        ((paths a.fst).idxOf y+(offset a.fst).val)/L := by
  let len (i : I) := (paths i).length
  let cuts := shiftedRankCuts len offset
  rcases a with ⟨i, r⟩
  rcases b with ⟨j, s⟩
  change i = j at same
  subst j
  obtain ⟨xOn, xTag⟩ := (mem_packedPathPiece indexes cuts _ x).mp onX
  obtain ⟨yOn, yTag⟩ := (mem_packedPathPiece indexes cuts _ y).mp onY
  let xPos := indexes.rank i ⟨x, xOn⟩
  let yPos := indexes.rank i ⟨y, yOn⟩
  rw [packedPathBlock_mem indexes cuts xOn] at xTag
  rw [packedPathBlock_mem indexes cuts yOn] at yTag
  have tagsNe : rankBlock len cuts i xPos ≠ rankBlock len cuts i yPos := by
    intro equal
    have eq : r = s := Fin.ext (xTag.symm.trans (equal.trans yTag))
    exact distinct (by cases eq; rfl)
  have long : L < len i := by
    by_contra! short
    have emptyTags (t : Fin (len i)) : rankBlock len cuts i t = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c on
      obtain ⟨inCuts, same, _⟩ := mem_filter.mp on
      have tooLong := (mem_filter.mp inCuts).2.1
      exact (same ▸ tooLong).not_ge short
    exact tagsNe ((emptyTags xPos).trans (emptyTags yPos).symm)
  have order : xPos ≤ yPos := by
    change xPos.val ≤ yPos.val
    simpa only [xPos, yPos, ordered] using forward.2.2.le
  refine ⟨long, ?_⟩
  intro equal
  apply tagsNe
  apply (rankBlock_shifted_eq_iff_equal_div len positive offset long order).mpr
  simpa only [xPos, yPos, ordered] using equal

/-- The exposed cyclic row pairs are among the original span intervals
crossed by the selected shifted cuts. -/
theorem exposed_cyclic_triangle_rows_subset_crossed {paths : I → List V}
    (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    {L : ℕ} (positive : 0 < L) (offset : I → Fin L) :
    exposedCyclicTriangleRowPairs paths
        (packedPathPiece indexes (shiftedRankCuts (fun i => (paths i).length) offset)) (·.fst) ⊆
      ((cyclicTriangleOriginalRowPairs paths).filter (fun pair => L < (paths pair.1).length)).filter (fun pair =>
        (cyclicTriangleRowLower paths pair+(offset pair.1).val)/L ≠
        (cyclicTriangleRowUpper paths pair+(offset pair.1).val)/L) := by
  classical
  intro pair inside
  obtain ⟨original, x, y, step, a, b, different, ha, hb, ax, by'⟩ := mem_filter.mp inside
  change a.fst = pair.1 at ha
  change b.fst = pair.1 at hb
  have stepOnA : Before paths a.fst x y := by rw [ha]; exact step.2.1
  obtain ⟨long, split⟩ := divided_rank_ne_of_distinct_shifted_pieces indexes ordered positive offset different
    (ha.trans hb.symm) ax by' stepOnA
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨original, ?_⟩, ?_⟩
  · simpa only [ha] using long
  have splitOnPair : ((paths pair.1).idxOf x+(offset pair.1).val)/L ≠
      ((paths pair.1).idxOf y+(offset pair.1).val)/L := by
    simpa only [ha] using split
  obtain ⟨low, high⟩ := cyclicTriangleClosingStep_within step
  have first := Nat.div_le_div_right (c := L) (Nat.add_le_add_right low (offset pair.1).val)
  have middle := Nat.div_le_div_right (c := L)
    (Nat.add_le_add_right step.2.1.2.2.le (offset pair.1).val)
  have last := Nat.div_le_div_right (c := L) (Nat.add_le_add_right high (offset pair.1).val)
  intro equal
  exact splitOnPair (Nat.le_antisymm middle (last.trans (equal.ge.trans first)))

/-- Some shifted partition exposes only the number of cyclic contacts allowed
by the sum of the original, width-truncated spans. -/
theorem exists_shifted_cuts_with_exposed_count_le {paths : I → List V}
    (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    {L : ℕ} (positive : 0 < L) :
    ∃ offset : I → Fin L,
      L*(exposedCyclicTriangleRowPairs paths
        (packedPathPiece indexes (shiftedRankCuts (fun i => (paths i).length) offset)) (·.fst)).card ≤
        cyclicTriangleSpanCharge paths L := by
  obtain ⟨offset, bound⟩ := exists_row_offsets_with_crossing_bound positive
    ((cyclicTriangleOriginalRowPairs paths).filter (fun pair => L < (paths pair.1).length))
    Prod.fst (cyclicTriangleRowLower paths)
    (cyclicTriangleRowUpper paths) (fun pair _ => cyclicTriangleRowLower_le_upper paths pair)
  refine ⟨offset, le_trans (Nat.mul_le_mul_left L (card_le_card ?_)) bound⟩
  exact exposed_cyclic_triangle_rows_subset_crossed indexes ordered positive offset

end Packed

/-- A choice of shifted cuts exposing at most M/5 cyclic row pairs
supplies the occupied deletion budget for frozen regularization. -/
theorem regularization_list_frozen_full_seven_of_shifted_exposed_pair_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (small : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → ∃ offset : Fin p → Fin L,
        5*(exposedCyclicTriangleRowPairs paths
          (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique))
            (shiftedRankCuts (fun i => (paths i).length) offset)) (·.fst)).card ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,legal,cleanFree,keep,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free.halfFree (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,legal,cleanFree,by omega,upper,caps⟩
  have enough : 8*p ≤ M := by
    have largest := Nat.le_max_right n p
    omega
  have positive : 0 < L := (four_average_width hp long).1
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  obtain ⟨offset, count⟩ := small (Nat.lt_of_not_ge low)
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  have contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes (fun _ _ => rfl) cuts
  obtain ⟨deleted, occupied, hits, cost⟩ :=
    exists_six_step_hit_mask_of_exposed_cyclic_triangle_row_pairs contiguous simple (@unique) free
  have budget : (pieceIncidences (packedPathPiece indexes cuts) univ ∩ deleted).card ≤ M/5 := by
    rw [inter_eq_right.mpr occupied]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
    simpa only [Nat.mul_comm] using (Nat.mul_le_mul_left 5 cost).trans count
  exact regularization_list_frozen_full_seven_of_six_step_hit_mask paths simple (@unique) free hn hp dense long
    cuts (shiftedRankCuts_frozen_budget (fun i => (paths i).length) hp enough offset)
    (packedPathPiece_shifted_length simple indexes positive offset) deleted hits budget

/-- The shifted rank spans supply the deletion budget for frozen
cutoff-seven regularization when five times the charge is at most LM. -/
theorem regularization_list_frozen_full_seven_of_small_triangle_span_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 5*cyclicTriangleSpanCharge paths L ≤ L*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_full_seven_of_shifted_exposed_pair_budget
    paths simple (@unique) free hn hp dense long
  dsimp only
  intro high
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  have positive : 0 < L := (four_average_width hp long).1
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  obtain ⟨offset, count⟩ := exists_shifted_cuts_with_exposed_count_le indexes (fun _ _ => rfl) positive
  refine ⟨offset, Nat.le_of_mul_le_mul_left ?_ positive⟩
  rw [← mul_assoc, Nat.mul_comm L 5, mul_assoc]
  exact (Nat.mul_le_mul_left 5 count).trans (span high)

/-- The same span charge gives a distinct nonempty witness at the
original averages for literal input paths. -/
theorem regularization_literal_frozen_full_seven_of_small_triangle_span_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 5*cyclicTriangleSpanCharge paths L ≤ L*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_small_triangle_span_charge
        paths simple (@unique) free hn hp dense long span

end OnlineReachabilityPreservers
