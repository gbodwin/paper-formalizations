import OnlineReachabilityPreservers.HalfSixTwoAxisPhases

/-! Exact support budgets for safely shifted arrival ranks. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical

variable {I V : Type*} [LinearOrder I] [Fintype I] [Fintype V] [DecidableEq V]
local notation "Before" => SourceAudit.BeforeIn

/-- The copy count of a vertex at an offset below the block width. -/
def shiftedVertexCopyCount (degree D shift : ℕ) : ℕ :=
  if degree = 0 then 0 else (degree-1+shift)/D+1

omit [Fintype V] in
private theorem exists_row_of_arrival_rank (paths : I → List V) (v : V)
    {rank : ℕ} (within : rank < (occurrences (fun i => (paths i).toFinset) v).card) :
    ∃ i, v ∈ paths i ∧ listVertexArrivalRank paths i v = rank := by
  let rows := occurrences (fun i => (paths i).toFinset) v
  let ranks := rows.image (fun i => listVertexArrivalRank paths i v)
  have fits : ranks ⊆ range rows.card := by
    intro r on
    obtain ⟨i,hi,rfl⟩ := mem_image.mp on
    exact mem_range.mpr (listVertexArrivalRank_lt_degree (List.mem_toFinset.mp ((mem_occurrences (marks := fun j => (paths j).toFinset)).mp hi)))
  have same := eq_of_subset_of_card_le fits (by
    change (range rows.card).card ≤ (rows.image (fun i => (predecessors rows i).card)).card
    rw [card_range,card_image_of_injOn (predecessor_count_injective rows)])
  obtain ⟨i,hi,eq⟩ := mem_image.mp (same.symm ▸ mem_range.mpr within)
  exact ⟨i,List.mem_toFinset.mp ((mem_occurrences (marks := fun j => (paths j).toFinset)).mp hi),eq⟩

private theorem exists_shifted_rank {degree D s k : ℕ} (positive : 0 < D) (fit : s < D)
    (occupied : k < shiftedVertexCopyCount degree D s) :
    ∃ rank < degree, (rank+s)/D = k := by
  have nonempty : degree ≠ 0 := by intro h; simp [shiftedVertexCopyCount,h] at occupied
  have h : k ≤ (degree-1+s)/D := by simpa [shiftedVertexCopyCount,nonempty] using occupied
  have last := (Nat.le_div_iff_mul_le positive).mp h
  refine ⟨k*D-s,by omega,?_⟩
  by_cases early : k*D ≤ s
  · have zero : k = 0 := by
      by_contra nz
      have big := Nat.mul_le_mul_right D (show 1 ≤ k by omega)
      omega
    rw [Nat.sub_eq_zero_of_le early,Nat.zero_add,Nat.div_eq_of_lt fit,zero]
  · rw [Nat.sub_add_cancel (Nat.le_of_not_ge early),Nat.mul_div_cancel _ positive]

/-- Every occupied copy index from zero through the last shifted
arrival rank occurs. Vertices of degree zero contribute no labels. -/
theorem shiftedListVertexPaths_occupied_count_eq_sum (paths : I → List V)
    {D : ℕ} (positive : 0 < D) (shift : V → Fin D) :
    (univ.biUnion fun i => (shiftedListVertexPaths paths D (fun v => (shift v).val) i).toFinset).card =
      ∑ v, shiftedVertexCopyCount (occurrences (fun i => (paths i).toFinset) v).card D (shift v).val := by
  let degree (v : V) := (occurrences (fun i => (paths i).toFinset) v).card
  let count (v : V) := shiftedVertexCopyCount (degree v) D (shift v).val
  let labels (v : V) := (range (count v)).image fun k => (v,k)
  have support : (univ.biUnion fun i => (shiftedListVertexPaths paths D (fun v => (shift v).val) i).toFinset) =
      univ.biUnion labels := by
    ext ⟨v,k⟩
    constructor
    · intro on
      obtain ⟨i,_,mem⟩ := mem_biUnion.mp on
      obtain ⟨original,block⟩ := mem_shiftedListVertexPaths.mp (List.mem_toFinset.mp mem)
      have rankFit : listVertexArrivalRank paths i v < degree v := listVertexArrivalRank_lt_degree original
      have nonempty : degree v ≠ 0 := by omega
      have fits : k < count v := by
        rw [← block]
        simp only [count,shiftedVertexCopyCount,ite_eq_right nonempty]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.add_le_add_right (by omega) _))
      exact mem_biUnion.mpr ⟨v,mem_univ _,mem_image.mpr ⟨k,mem_range.mpr fits,rfl⟩⟩
    · intro on
      obtain ⟨u,_,hu⟩ := mem_biUnion.mp on
      obtain ⟨j,hi,eq⟩ := mem_image.mp hu
      have eu : u = v := congrArg Prod.fst eq
      have ej : j = k := congrArg Prod.snd eq
      subst u
      subst j
      obtain ⟨rank,within,block⟩ := exists_shifted_rank positive (shift v).isLt (mem_range.mp hi)
      obtain ⟨i,on,arrives⟩ := exists_row_of_arrival_rank paths v within
      exact mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr
        (mem_shiftedListVertexPaths.mpr ⟨on,arrives.symm ▸ block⟩)⟩
  rw [support,card_biUnion]
  · apply sum_congr rfl
    intro v _
    have injective : Function.Injective (fun k : ℕ => (v,k)) := fun _ _ eq => congrArg Prod.snd eq
    exact (card_image_of_injective _ injective).trans (card_range _)
  · intro v _ w _ different
    apply disjoint_left.mpr
    intro entry hv hw
    obtain ⟨_,_,ev⟩ := mem_image.mp hv
    obtain ⟨_,_,ew⟩ := mem_image.mp hw
    exact different (congrArg Prod.fst (ev.trans ew.symm))

/-- The normalized vertex shifts that either interrupt a join of a
backward terminal pattern or keep its two triangle incidences together. -/
noncomputable def halfSixTerminalSafeOffsets (paths : I → List V) (v : V) (D : ℕ) : Finset (Fin D) :=
  univ.filter fun s =>
    let block (i : I) := (listVertexArrivalRank paths i v+s.val)/D
    ∀ terminal : HalfSixTerminalPattern paths v, terminal.cycle 2 < terminal.cycle 0 →
      block (terminal.cycle 2) = block terminal.triangle.river →
      block (terminal.triangle.arc 1) = block (terminal.cycle 0) →
      block (terminal.triangle.arc 1) = block terminal.triangle.river

omit [Fintype V] in
/-- The local test has exactly the two joins at the repeated terminal. -/
theorem mem_halfSixTerminalSafeOffsets_iff {paths : I → List V} {v : V} {D : ℕ} {s : Fin D} :
    s ∈ halfSixTerminalSafeOffsets paths v D ↔
      let block (i : I) := (listVertexArrivalRank paths i v+s.val)/D
      ∀ terminal : HalfSixTerminalPattern paths v, terminal.cycle 2 < terminal.cycle 0 →
        block (terminal.cycle 2) = block terminal.triangle.river →
        block (terminal.triangle.arc 1) = block (terminal.cycle 0) →
        block (terminal.triangle.arc 1) = block terminal.triangle.river := by
  simp [halfSixTerminalSafeOffsets,mem_filter]

omit [Fintype V] in
/-- The local tests preserve half-six exclusion for simple rows
with pairwise unique intersections. -/
theorem shiftedListVertexPaths_halfFree_six_of_terminal_safe_offsets {paths : I → List V} {D : ℕ}
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (shift : V → Fin D) (allowed : ∀ v, shift v ∈ halfSixTerminalSafeOffsets paths v D) :
    HalfBridgeFree (Before (shiftedListVertexPaths paths D (fun v => (shift v).val))) 6 := by
  let rank (i : I) (v : V) := (listVertexArrivalRank paths i v+(shift v).val)/D
  have ordered (v : V) : Monotone (fun i => rank i v) := fun _ _ order =>
    Nat.div_le_div_right (Nat.add_le_add_right (predecessor_count_mono _ order) _)
  exact rankedListVertexPaths_halfFree_six_of_terminal_joins simple half
    (fun {i j x y} => @unique i j x y) rank ordered
    (fun v => mem_halfSixTerminalSafeOffsets_iff.mp (allowed v))

/-- Every feasible coordinate can use its least allowable offset
without increasing the number of occupied vertex copies. -/
theorem halfSix_least_terminal_offsets_minimize_support (paths : I → List V) {D : ℕ}
    (positive : 0 < D) (room : ∀ v, (halfSixTerminalSafeOffsets paths v D).Nonempty) :
    let shift (v : V) := (halfSixTerminalSafeOffsets paths v D).min' (room v)
    (∀ v, shift v ∈ halfSixTerminalSafeOffsets paths v D) ∧
      ∀ other : V → Fin D, (∀ v, other v ∈ halfSixTerminalSafeOffsets paths v D) →
        (univ.biUnion fun i => (shiftedListVertexPaths paths D (fun v => (shift v).val) i).toFinset).card ≤
          (univ.biUnion fun i => (shiftedListVertexPaths paths D (fun v => (other v).val) i).toFinset).card := by
  dsimp only
  refine ⟨fun v => min'_mem _ _,fun other allowable => ?_⟩
  rw [shiftedListVertexPaths_occupied_count_eq_sum paths positive,
    shiftedListVertexPaths_occupied_count_eq_sum paths positive]
  apply sum_le_sum
  intro v _
  have earlier := min'_le _ _ (allowable v)
  simp only [shiftedVertexCopyCount]
  split
  · exact le_rfl
  · exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.add_le_add_left earlier _))

/-- A normalized vertex split that uses the local terminal tests
fits the budget exactly when the least allowable offsets do. -/
theorem halfSix_terminal_vertex_budget_iff (paths : I → List V) {D n : ℕ} (positive : 0 < D) :
    (∃ shift : V → Fin D, (∀ v, shift v ∈ halfSixTerminalSafeOffsets paths v D) ∧
      (univ.biUnion fun i => (shiftedListVertexPaths paths D (fun v => (shift v).val) i).toFinset).card ≤ n) ↔
      ∃ room : ∀ v, (halfSixTerminalSafeOffsets paths v D).Nonempty,
        (∑ v, shiftedVertexCopyCount (occurrences (fun i => (paths i).toFinset) v).card D
          ((halfSixTerminalSafeOffsets paths v D).min' (room v)).val) ≤ n := by
  constructor
  · rintro ⟨shift,allowed,budget⟩
    have room : ∀ v, (halfSixTerminalSafeOffsets paths v D).Nonempty := fun v => ⟨shift v,allowed v⟩
    refine ⟨room,?_⟩
    rw [← shiftedListVertexPaths_occupied_count_eq_sum paths positive
      (fun v => (halfSixTerminalSafeOffsets paths v D).min' (room v))]
    exact ((halfSix_least_terminal_offsets_minimize_support paths positive room).2 shift allowed).trans budget
  · rintro ⟨room,budget⟩
    refine ⟨fun v => (halfSixTerminalSafeOffsets paths v D).min' (room v),fun v => min'_mem _ _,?_⟩
    rw [shiftedListVertexPaths_occupied_count_eq_sum paths positive]
    exact budget

/-- A normalized offset adds at most one occupied copy of a vertex. -/
theorem shiftedVertexCopyCount_eq_base_add {degree D : ℕ} (positive : 0 < D) (s : Fin D) :
    shiftedVertexCopyCount degree D s.val = shiftedVertexCopyCount degree D 0 +
      if 0 < degree ∧ D-(degree-1)%D ≤ s.val then 1 else 0 := by
  by_cases empty : degree = 0
  · simp [empty,shiftedVertexCopyCount]
  simp only [shiftedVertexCopyCount,ite_eq_right empty,Nat.add_zero]
  rw [shifted_last_block_count positive s.isLt]
  have present := Nat.pos_of_ne_zero empty
  by_cases extra : D-(degree-1)%D ≤ s.val
  · simp [extra,not_lt_of_ge extra,present]
  · simp [extra,lt_of_not_ge extra]

/-- The extra occupied labels at the least allowable phases are
exactly the vertices whose allowable phases all require an extra
final block. -/
theorem halfSix_least_terminal_copy_count_eq_base_add_forced (paths : I → List V) {D : ℕ}
    (positive : 0 < D) (room : ∀ v, (halfSixTerminalSafeOffsets paths v D).Nonempty) :
    let degree (v : V) := (occurrences (fun i => (paths i).toFinset) v).card
    let shift (v : V) := (halfSixTerminalSafeOffsets paths v D).min' (room v)
    (∑ v, shiftedVertexCopyCount (degree v) D (shift v).val) =
      (∑ v, shiftedVertexCopyCount (degree v) D 0) +
        (univ.filter fun v => 0 < degree v ∧ ∀ s ∈ halfSixTerminalSafeOffsets paths v D,
          D-(degree v-1)%D ≤ s.val).card := by
  dsimp only
  simp_rw [shiftedVertexCopyCount_eq_base_add positive]
  rw [sum_add_distrib,card_filter]
  congr 1
  apply sum_congr rfl
  intro v _
  congr 1
  apply propext
  apply and_congr_right
  intro _
  constructor
  · intro least s allowed
    exact least.trans (min'_le _ _ allowed)
  · intro every
    exact every _ (min'_mem _ _)

/-- The local terminal and exact occupied-label tests suffice before
fitting the masked row phases. -/
theorem regularization_list_output_average_half_six_of_local_terminal_and_surviving_row_phases
    {n p r D L retention : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (shift : Fin n → Fin D) (positiveD : 0 < D) (positiveL : 0 < L) (retentionPos : 0 < retention)
    (allowed : ∀ v, shift v ∈ halfSixTerminalSafeOffsets paths v D)
    (labels : (∑ v, shiftedVertexCopyCount (occurrences (fun i => (paths i).toFinset) v).card
      D (shift v).val) ≤ n)
    (nonempty : (halfSixSurvivingPhaseAssignments (indexedShiftedVertexRows paths D (fun v => (shift v).val)) L p).Nonempty)
    (chargeBudget : let M := ∑ i, (paths i).length
      let rows := indexedShiftedVertexRows paths D (fun v => (shift v).val)
      (M:ℚ)+(retention:ℚ)*(𝔼 offset ∈ halfSixSurvivingPhaseAssignments rows L p,
        (halfSixSurvivingPhaseCharge rows D offset : ℚ)) ≤ (retention*M : ℕ)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have safe := shiftedListVertexPaths_halfFree_six_of_terminal_safe_offsets simple half
    (fun {i j x y} => @unique i j x y) shift allowed
  exact regularization_list_output_average_half_six_of_safe_copies_and_surviving_row_phases
    paths simple (fun v => (shift v).val) positiveD positiveL retentionPos safe
    (by rw [shiftedListVertexPaths_occupied_count_eq_sum paths positiveD shift]; exact labels)
    nonempty chargeBudget

/-- The local terminal and surviving row phases also give distinct
nonempty rows. -/
theorem regularization_literal_output_average_half_six_of_local_terminal_and_surviving_row_phases
    {n p r D L retention : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (shift : Fin n → Fin D) (positiveD : 0 < D) (positiveL : 0 < L) (retentionPos : 0 < retention)
    (hn : 0 < n) (hp : 0 < p)
    (vertexMass : n ≤ ∑ i, (paths i).length) (dense : p ≤ ∑ i, (paths i).length) (pCap : p ≤ n^2)
    (allowed : ∀ v, shift v ∈ halfSixTerminalSafeOffsets paths v D)
    (labels : (∑ v, shiftedVertexCopyCount (occurrences (fun i => (paths i).toFinset) v).card
      D (shift v).val) ≤ n)
    (nonempty : (halfSixSurvivingPhaseAssignments (indexedShiftedVertexRows paths D (fun v => (shift v).val)) L p).Nonempty)
    (chargeBudget : let M := ∑ i, (paths i).length
      let rows := indexedShiftedVertexRows paths D (fun v => (shift v).val)
      (M:ℚ)+(retention:ℚ)*(𝔼 offset ∈ halfSixSurvivingPhaseAssignments rows L p,
        (halfSixSurvivingPhaseCharge rows D offset : ℚ)) ≤ (retention*M : ℕ)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*retention)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := retention) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_local_terminal_and_surviving_row_phases paths simple
        half (fun {i j x y} => @unique i j x y) shift positiveD positiveL retentionPos
        allowed labels nonempty chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

namespace SourceAudit

/-- A terminal join can be broken at width three even though
no width-three phase can keep the terminal pair together. -/
theorem uniqueTerminalRows_local_width_three_shifts :
    (∃ shift : Fin 16 → Fin 3,
      (∀ v, shift v ∈ halfSixTerminalSafeOffsets uniqueTerminalRows v 3) ∧
        (univ.biUnion fun i =>
          (shiftedListVertexPaths uniqueTerminalRows 3 (fun v => (shift v).val) i).toFinset).card = 9 ∧
        HalfBridgeFree (Before (shiftedListVertexPaths uniqueTerminalRows 3 (fun v => (shift v).val))) 6) ∧
      ¬ ∃ s : Fin 3, ∀ terminal : HalfSixTerminalPattern uniqueTerminalRows 2,
        terminal.cycle 2 < terminal.cycle 0 →
        (listVertexArrivalRank uniqueTerminalRows terminal.triangle.river 2+s.val)/3 =
          (listVertexArrivalRank uniqueTerminalRows (terminal.triangle.arc 1) 2+s.val)/3 := by
  let shift (v : Fin 16) : Fin 3 := if v = 2 then 1 else 0
  have allowed (v : Fin 16) : shift v ∈ halfSixTerminalSafeOffsets uniqueTerminalRows v 3 := by
    apply mem_halfSixTerminalSafeOffsets_iff.mpr
    dsimp only
    intro terminal _ _ last
    obtain ⟨atTerminal,_,prefixRow⟩ := uniqueTerminalRows_terminal_pattern_pair terminal
    obtain ⟨out,_,_⟩ := uniqueTerminalRows_terminal_pattern_cycle terminal
    rw [prefixRow,out,atTerminal] at last
    exact ((by decide +kernel : ¬ (listVertexArrivalRank uniqueTerminalRows 5 2+(shift 2).val)/3 =
      (listVertexArrivalRank uniqueTerminalRows 6 2+(shift 2).val)/3) last).elim
  refine ⟨⟨shift,allowed,?_,?_⟩,?_⟩
  · rw [shiftedListVertexPaths_occupied_count_eq_sum uniqueTerminalRows (by decide) shift]
    decide +kernel
  · exact shiftedListVertexPaths_halfFree_six_of_terminal_safe_offsets
      (fun i => (uniqueTerminalRows_widths.2.1 i).2) (uniqueTerminalRows_halfFree 6)
      (fun {_ _ _ _} => uniqueTerminalRows_unique) shift allowed
  · rintro ⟨s,keeps⟩
    obtain ⟨terminal,back,_⟩ := uniqueTerminalRows_terminal_block_widths.1
    have pair := keeps terminal back
    obtain ⟨_,river,prefixRow⟩ := uniqueTerminalRows_terminal_pattern_pair terminal
    rw [river,prefixRow] at pair
    exact (by decide +kernel : ∀ t : Fin 3,
      (listVertexArrivalRank uniqueTerminalRows 1 2+t.val)/3 ≠
        (listVertexArrivalRank uniqueTerminalRows 5 2+t.val)/3) s pair

end SourceAudit

end OnlineReachabilityPreservers
