import OnlineReachabilityPreservers.HalfSixRelevantTerminalPairs

/-! The cycle-side incidences of half-six interval patterns. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- One incidence on each arc of a directed comparison triangle suffices
to destroy it. Use the start of each comparison. -/
def DirectedRowTriangle.startIncidences {n p : ℕ} {paths : Fin p → List (Fin n)}
    (cycle : DirectedRowTriangle paths) : Finset (Fin p × Fin n) :=
  univ.image fun i => (cycle.row i, cycle.vertex i)

private theorem cycle_starts_card {n p : ℕ} {paths : Fin p → List (Fin n)}
    (cycle : DirectedRowTriangle paths) : cycle.startIncidences.card = 3 := by
  unfold DirectedRowTriangle.startIncidences
  rw [card_image_of_injective]
  · simp
  · intro i j equal
    exact cycle.distinctRows (congrArg Prod.fst equal)

/-- Keep only cycles that participate in the precise interval tests. -/
def IsHalfSixRelevantCycle {n p : ℕ} {paths : Fin p → List (Fin n)}
    (cycle : DirectedRowTriangle paths) : Prop :=
  (∃ (v : Fin n) (pattern : HalfSixTerminalPattern paths v),
    DirectedRowTriangle.ofTerminalPattern pattern = cycle ∧ pattern.cycle 2 < pattern.cycle 0) ∨
  (∃ (b : Bridge (Before paths) 1) (j : Fin 3),
    b.UsesReturnInterval (cycle.row j) (cycle.vertex j) (cycle.vertex (j + 1)))

noncomputable def halfSixRelevantCycleStarts {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Finset (Finset (Fin p × Fin n)) := by
  classical
  exact univ.filter fun support => ∃ cycle : DirectedRowTriangle paths,
    IsHalfSixRelevantCycle cycle ∧ support = cycle.startIncidences

private theorem cycle_start_hits_give_interval_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (deleted : Finset (Fin p × Fin n))
    (hits : ∀ cells ∈ halfSixRelevantCycleStarts paths, (cells ∩ deleted).Nonempty) :
    HalfSixIntervalTriangleIncidenceCover paths deleted := by
  classical
  have blocked {cycle : DirectedRowTriangle paths} (relevant : IsHalfSixRelevantCycle cycle) :
      ¬ cycle.AvoidsDeletedIncidences deleted := by
    intro allKept
    obtain ⟨cell, hit⟩ := hits cycle.startIncidences
      (mem_filter.mpr ⟨mem_univ _, cycle, relevant, rfl⟩)
    obtain ⟨within, erased⟩ := mem_inter.mp hit
    obtain ⟨i, _, rfl⟩ := mem_image.mp within
    exact (allKept i).1 erased
  exact ⟨fun v pattern earlier survival => blocked (Or.inl ⟨v, pattern, rfl, earlier⟩) survival.2,
    fun b cycle j uses survival => blocked (Or.inr ⟨b, j, uses⟩) survival.2⟩

private theorem cycle_start_set_supported {n p : ℕ} {paths : Fin p → List (Fin n)}
    {cells : Finset (Fin p × Fin n)} (on : cells ∈ halfSixRelevantCycleStarts paths) :
    cells ⊆ pieceIncidences paths univ := by
  classical
  obtain ⟨cycle, _, rfl⟩ := (mem_filter.mp on).2
  intro cell within
  obtain ⟨i, _, rfl⟩ := mem_image.mp within
  exact mem_pieceIncidences.mpr ⟨mem_univ _, (cycle.step i).1⟩

private theorem terminal_pair_set_supported {n p : ℕ} {paths : Fin p → List (Fin n)}
    {cells : Finset (Fin p × Fin n)} (on : cells ∈ halfSixRelevantTerminalPairs paths) :
    cells ⊆ pieceIncidences paths univ := by
  classical
  obtain ⟨b, _, rfl⟩ := (mem_filter.mp on).2
  intro cell within
  change cell ∈ {(b.river, b.vertex 2), (b.arc 1, b.vertex 2)} at within
  rcases mem_insert.mp within with rfl | within
  · exact mem_pieceIncidences.mpr ⟨mem_univ _, b.riverStep.2.1⟩
  obtain rfl := mem_singleton.mp within
  exact mem_pieceIncidences.mpr ⟨mem_univ _, (b.arcStep 1).2.1⟩

private theorem cycle_start_sets_card {n p : ℕ} {paths : Fin p → List (Fin n)}
    {cells : Finset (Fin p × Fin n)} (on : cells ∈ halfSixRelevantCycleStarts paths) :
    cells.card = 3 := by
  classical
  obtain ⟨cycle, _, rfl⟩ := (mem_filter.mp on).2
  exact cycle_starts_card cycle

private theorem relevant_terminal_sets_card {n p : ℕ} {paths : Fin p → List (Fin n)}
    {cells : Finset (Fin p × Fin n)} (on : cells ∈ halfSixRelevantTerminalPairs paths) :
    cells.card = 2 := by
  classical
  obtain ⟨b, _, rfl⟩ := (mem_filter.mp on).2
  exact card_pair (fun equal => b.river_ne_arc 1 (congrArg Prod.fst equal))

/-- A packing bound on the cycle side pays at most three deleted
incidences per pairwise disjoint triangle-start set. -/
theorem exists_halfSixInterval_cover_of_relevant_cycle_start_packing {n p B : ℕ}
    (paths : Fin p → List (Fin n))
    (bound : ∀ packing ⊆ halfSixRelevantCycleStarts paths,
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ B) :
    ∃ deleted ⊆ pieceIncidences paths univ,
      HalfSixIntervalTriangleIncidenceCover paths deleted ∧ deleted.card ≤ 3 * B := by
  classical
  obtain ⟨packing, inside, apart, _, hits, cost⟩ := exists_maximum_disjoint_pattern_packing
    (halfSixRelevantCycleStarts paths) 3
    (fun _ on => card_pos.mp (by rw [cycle_start_sets_card on]; decide))
    (fun _ on => (cycle_start_sets_card on).le)
  refine ⟨packing.biUnion id, ?_, cycle_start_hits_give_interval_cover paths _ hits,
    cost.trans (Nat.mul_le_mul_left _ (bound packing inside apart))⟩
  intro cell erased
  obtain ⟨support, packed, within⟩ := mem_biUnion.mp erased
  exact cycle_start_set_supported (inside packed) within

/-- Failure of the indexed output-average bound forces a large overlap
between a terminal-pair packing and a cycle-start packing. Their common
incidences play both roles in the pruned family. -/
theorem exists_halfSix_common_role_support_of_no_output_average_cleaning {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (noClean : let M := ∑ i, (paths i).length
      ¬ ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
        M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        listOutputAverageCaps clean) :
    let M := ∑ i, (paths i).length
    let pruned := removeOppositeIntersections paths
    let K := ∑ i, (pruned i).length
    ∃ terminals ⊆ halfSixRelevantTerminalPairs pruned,
      ∃ cycles ⊆ halfSixRelevantCycleStarts pruned,
        (terminals : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id ∧
        (cycles : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id ∧
        r * K < 2 * M + r * (terminals.biUnion id ∩ cycles.biUnion id).card := by
  classical
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let K := ∑ i, (pruned i).length
  let support := pieceIncidences pruned univ
  have supportCard : support.card = K :=
    pieceIncidences_card (fun i => (removeOppositeIntersections_sublist paths i).nodup (simple i)) univ
  have large (family : Finset (Finset (Fin p × Fin n))) (width : ℕ)
      (supported : ∀ s ∈ family, s ⊆ support)
      (nonempty : ∀ s ∈ family, s.Nonempty) (bounded : ∀ s ∈ family, s.card ≤ width)
      (valid : ∀ deleted, (∀ s ∈ family, (s ∩ deleted).Nonempty) →
        HalfSixIntervalTriangleIncidenceCover pruned deleted) :
      ∃ packing ⊆ family, (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id ∧
        packing.biUnion id ⊆ support ∧ r * K < M + r * (packing.biUnion id).card := by
    obtain ⟨packing, inside, apart, _, hits, _⟩ :=
      exists_maximum_disjoint_pattern_packing family width nonempty bounded
    have occupied : packing.biUnion id ⊆ support := by
      intro cell on
      obtain ⟨set, packed, present⟩ := mem_biUnion.mp on
      exact supported set (inside packed) present
    refine ⟨packing, inside, apart, occupied, ?_⟩
    by_contra! paid
    apply noClean
    apply regularization_list_output_average_half_six_of_interval_triangle_cover
      paths simple free hn hp dense long (packing.biUnion id) (valid _ hits)
    dsimp only
    rw [inter_eq_right.mpr occupied]
    exact paid
  obtain ⟨terminals, termSub, termApart, termCells, termLarge⟩ :=
    large (halfSixRelevantTerminalPairs pruned) 2 (fun _ => terminal_pair_set_supported)
      (fun _ on => card_pos.mp (by rw [relevant_terminal_sets_card on]; decide))
      (fun _ on => (relevant_terminal_sets_card on).le)
      (halfSixIntervalTriangleIncidenceCover_of_hits_relevantTerminalPairs pruned)
  obtain ⟨cycles, cycleSub, cycleApart, cycleCells, cycleLarge⟩ :=
    large (halfSixRelevantCycleStarts pruned) 3 (fun _ => cycle_start_set_supported)
      (fun _ on => card_pos.mp (by rw [cycle_start_sets_card on]; decide))
      (fun _ on => (cycle_start_sets_card on).le) (cycle_start_hits_give_interval_cover pruned)
  have unionFits := Nat.mul_le_mul_left r (card_le_card (union_subset termCells cycleCells))
  have exactCount : r * (terminals.biUnion id).card + r * (cycles.biUnion id).card =
      r * (terminals.biUnion id ∪ cycles.biUnion id).card +
        r * (terminals.biUnion id ∩ cycles.biUnion id).card := by
    simpa only [Nat.mul_add] using congrArg (r * ·) (card_union_add_card_inter
      (terminals.biUnion id) (cycles.biUnion id)).symm
  rw [supportCard] at unionFits
  refine ⟨terminals, termSub, cycles, cycleSub, termApart, cycleApart, ?_⟩
  change r * K < 2 * M + r * (terminals.biUnion id ∩ cycles.biUnion id).card
  omega

end OnlineReachabilityPreservers
