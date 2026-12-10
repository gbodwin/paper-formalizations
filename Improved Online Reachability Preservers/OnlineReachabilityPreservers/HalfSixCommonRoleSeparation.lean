import OnlineReachabilityPreservers.HalfSixRelevantCycleStarts

/-! Interval patterns cannot pair two witnesses that share a terminal-start incidence. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem Bridge.no_returnInterval_at_terminal_endpoint {I V : Type*} [DecidableEq V]
    {paths : I → List V} (b : Bridge (Before paths) 1) {row : I} {x y : V}
    (rowTerminal : row = b.river ∨ row = b.arc 1)
    (endpoint : x = b.vertex 2 ∨ y = b.vertex 2) :
    ¬ b.UsesReturnInterval row x y := by
  intro interval
  rcases interval with ⟨a, arc, first, last⟩ | ⟨river, _, first, last⟩
  · rcases rowTerminal with eq | eq
    · exact b.river_ne_arc a (eq.symm.trans arc.symm)
    · have index : a = 1 := b.distinctArcs (arc.trans eq)
      subst a
      rcases endpoint with rfl | rfl
      · have forward := (b.arcStep (1 : Fin 2)).2.2
        change (paths (b.arc 1)).idxOf (b.vertex 1) <
          (paths (b.arc 1)).idxOf (b.vertex 2) at forward
        rw [eq] at first
        exact forward.asymm first.2.2
      · exact listBefore_ne last rfl
  · rcases endpoint with rfl | rfl
    · exact listBefore_ne first rfl
    · exact listBefore_ne last rfl

/-- If a bridge and a cycle share a terminal-start incidence in a
unique-intersection family, they have no occupied return interval on a
shared row. The first detour row cannot occur in the cycle. The only
other shared comparisons can meet the terminal at an endpoint. -/
theorem no_shared_returnInterval_of_common_terminal_start
    {I V : Type*} [DecidableEq V] {paths : I → List V}
    (unique : ∀ {a b x y}, a ≠ b → x ∈ paths a → x ∈ paths b →
      y ∈ paths a → y ∈ paths b → x = y)
    (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths) (i : Fin 3)
    (sameTerminal : cycle.vertex i = b.vertex 2)
    (shared : cycle.row i = b.river ∨ cycle.row i = b.arc 1)
    (j : Fin 3) : ¬ b.UsesReturnInterval (cycle.row j) (cycle.vertex j) (cycle.vertex (j+1)) := by
  let row := cycle.row i
  let next := cycle.vertex (i+1)
  have oppositeEnd : i + 2 + 1 = i := by fin_cases i <;> decide
  have nextDifferent : next ≠ b.vertex 2 :=
    fun equal => listBefore_ne (cycle.step i) (sameTerminal.trans equal.symm)
  have sharesBefore : ∃ x, x ∈ paths (b.arc 0) ∧ Before paths row x (b.vertex 2) := by
    rcases shared with same | same
    · refine ⟨b.vertex 0, (b.arcStep 0).1, ?_⟩
      change Before paths (cycle.row i) _ _
      rw [same]
      exact b.riverStep
    · refine ⟨b.vertex 1, (b.arcStep 0).2.1, ?_⟩
      change Before paths (cycle.row i) _ _
      rw [same]
      exact b.arcStep 1
  obtain ⟨x, xFirst, xBefore⟩ := sharesBefore
  have firstOther : row ≠ b.arc 0 := by
    rcases shared with same | same
    · exact fun eq => b.river_ne_arc 0 (same.symm.trans eq)
    · exact fun eq => (by decide : (1 : Fin 2) ≠ 0) (b.distinctArcs (same.symm.trans eq))
  have firstAbsent : ∀ j, cycle.row j ≠ b.arc 0 := by
    intro j eq
    have choices : j = i ∨ j = i+1 ∨ j = i+2 := by fin_cases i <;> fin_cases j <;> decide
    rcases choices with rfl | rfl | rfl
    · exact firstOther eq
    · have nextFirst : next ∈ paths (b.arc 0) := eq ▸ (cycle.step (i+1)).1
      have equal : x = next := unique firstOther xBefore.1 xFirst (cycle.step i).2.1 nextFirst
      have increasing : Before paths row (b.vertex 2) next := sameTerminal ▸ cycle.step i
      exact xBefore.2.2.asymm (equal ▸ increasing).2.2
    · have headOn := (cycle.step (i+2)).2.1
      rw [oppositeEnd, sameTerminal, eq] at headOn
      exact listBefore_ne xBefore (unique firstOther xBefore.1 xFirst xBefore.2.1 headOn)
  intro interval
  have rowTerminal : cycle.row j = b.river ∨ cycle.row j = b.arc 1 := by
    rcases interval.usesRow with eq | ⟨a, eq⟩
    · exact Or.inl eq.symm
    · fin_cases a
      · exact (firstAbsent j eq.symm).elim
      · exact Or.inr eq.symm
  have choices : j = i ∨ j = i+1 ∨ j = i+2 := by fin_cases i <;> fin_cases j <;> decide
  rcases choices with rfl | rfl | rfl
  · exact b.no_returnInterval_at_terminal_endpoint rowTerminal (Or.inl sameTerminal) interval
  · have different : row ≠ cycle.row (i+1) := by
      intro eq
      have index := cycle.distinctRows eq
      fin_cases i <;> contradiction
    have terminalThere : b.vertex 2 ∈ paths (cycle.row (i+1)) := by
      rcases rowTerminal with eq | eq
      · exact eq.symm ▸ b.riverStep.2.1
      · exact eq.symm ▸ (b.arcStep 1).2.1
    exact nextDifferent (unique different (cycle.step i).2.1 (cycle.step (i+1)).1
      xBefore.2.1 terminalThere)
  · exact b.no_returnInterval_at_terminal_endpoint rowTerminal
      (Or.inr (oppositeEnd.symm ▸ sameTerminal)) interval

/-- The exact bridge and cycle pairs tested by half-six interval repair. -/
def IsHalfSixIntervalWitnessPair {n p : ℕ} {paths : Fin p → List (Fin n)}
    (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths) : Prop :=
  (∃ (v : Fin n) (pattern : HalfSixTerminalPattern paths v),
    pattern.triangle = b ∧ DirectedRowTriangle.ofTerminalPattern pattern = cycle ∧
    pattern.cycle 2 < pattern.cycle 0) ∨
  (∃ j : Fin 3, b.UsesReturnInterval (cycle.row j) (cycle.vertex j) (cycle.vertex (j+1)))

/-- A source interval pattern has disjoint terminal and cycle-start
projections under unique row intersections. A backward terminal pattern
uses disjoint rows. A shared row interval cannot use a common terminal-start cell. -/
theorem disjoint_terminal_cycle_starts_of_interval_witness {n p : ℕ}
    {paths : Fin p → List (Fin n)}
    (unique : ∀ {a b x y}, a ≠ b → x ∈ paths a → x ∈ paths b →
      y ∈ paths a → y ∈ paths b → x = y)
    (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths)
    (relevant : IsHalfSixIntervalWitnessPair b cycle) :
    Disjoint (fullThreeTerminalPair b) cycle.startIncidences := by
  apply Finset.disjoint_left.mpr
  intro cell terminal start
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp start
  change (cycle.row i, cycle.vertex i) ∈ {(b.river, b.vertex 2), (b.arc 1, b.vertex 2)} at terminal
  have shared : (cycle.row i = b.river ∨ cycle.row i = b.arc 1) ∧ cycle.vertex i = b.vertex 2 := by
    rcases Finset.mem_insert.mp terminal with river | arc
    · exact ⟨Or.inl (congrArg Prod.fst river), congrArg Prod.snd river⟩
    · have equal := Finset.mem_singleton.mp arc
      exact ⟨Or.inr (congrArg Prod.fst equal), congrArg Prod.snd equal⟩
  rcases relevant with ⟨v, pattern, rfl, rfl, _⟩ | ⟨j, interval⟩
  · exact shared.1.elim (fun same => pattern.river_ne_cycle i same.symm)
      (fun same => pattern.arc_ne_cycle 1 i same.symm)
  · exact no_shared_returnInterval_of_common_terminal_start unique b cycle i shared.2 shared.1 j interval

/-- Project a witnessed interval pattern to two terminal incidences
and three cycle-start incidences. -/
noncomputable def halfSixProjectedIntervalSets {n p : ℕ}
    (paths : Fin p → List (Fin n)) : Finset (Finset (Fin p × Fin n)) := by
  classical
  exact univ.filter fun cells => ∃ b cycle, IsHalfSixIntervalWitnessPair (paths := paths) b cycle ∧
    cells = fullThreeTerminalPair b ∪ cycle.startIncidences

/-- The five projected incidences are all distinct under unique row
intersections. -/
theorem halfSixProjectedIntervalSets_card {n p : ℕ} {paths : Fin p → List (Fin n)}
    (unique : ∀ {a b x y}, a ≠ b → x ∈ paths a → x ∈ paths b →
      y ∈ paths a → y ∈ paths b → x = y)
    {cells : Finset (Fin p × Fin n)} (on : cells ∈ halfSixProjectedIntervalSets paths) :
    cells.card = 5 := by
  classical
  obtain ⟨b, cycle, related, rfl⟩ := (mem_filter.mp on).2
  have two : (fullThreeTerminalPair b).card = 2 :=
    card_pair (fun eq => b.river_ne_arc 1 (congrArg Prod.fst eq))
  have three : cycle.startIncidences.card = 3 := by
    unfold DirectedRowTriangle.startIncidences
    rw [card_image_of_injective]
    · simp
    · intro i j equal
      exact cycle.distinctRows (congrArg Prod.fst equal)
  rw [card_union_of_disjoint (disjoint_terminal_cycle_starts_of_interval_witness unique b cycle related), two, three]

/-- A mask hitting the five-cell projections meets the full interval
cover condition. -/
theorem halfSixIntervalTriangleIncidenceCover_of_hits_projected_sets {n p : ℕ}
    (paths : Fin p → List (Fin n)) (deleted : Finset (Fin p × Fin n))
    (hits : ∀ cells ∈ halfSixProjectedIntervalSets paths, (cells ∩ deleted).Nonempty) :
    HalfSixIntervalTriangleIncidenceCover paths deleted := by
  classical
  have blocked {b : Bridge (Before paths) 1} {cycle : DirectedRowTriangle paths}
      (related : IsHalfSixIntervalWitnessPair b cycle) :
      ¬ (b.AvoidsDeletedIncidences deleted ∧ cycle.AvoidsDeletedIncidences deleted) := by
    intro ⟨bridgeKept, cycleKept⟩
    obtain ⟨cell, hit⟩ := hits (fullThreeTerminalPair b ∪ cycle.startIncidences)
      (mem_filter.mpr ⟨mem_univ _, b, cycle, related, rfl⟩)
    obtain ⟨within, erased⟩ := mem_inter.mp hit
    rcases mem_union.mp within with terminal | start
    · exact disjoint_left.mp (disjoint_fullThreeTerminalPair_of_avoids bridgeKept) terminal erased
    · obtain ⟨i, _, rfl⟩ := mem_image.mp start
      exact (cycleKept i).1 erased
  exact ⟨fun v pattern earlier => blocked (Or.inl ⟨v, pattern, rfl, rfl, earlier⟩),
    fun b cycle j interval => blocked (Or.inr ⟨j, interval⟩)⟩

/-- A packing cap on the projected sets supplies an occupied mask at
five deleted incidences per packing member. -/
theorem exists_halfSixInterval_cover_of_projected_packing {n p B : ℕ}
    (paths : Fin p → List (Fin n))
    (unique : ∀ {a b x y}, a ≠ b → x ∈ paths a → x ∈ paths b →
      y ∈ paths a → y ∈ paths b → x = y)
    (bound : ∀ packing ⊆ halfSixProjectedIntervalSets paths,
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ B) :
    ∃ deleted ⊆ pieceIncidences paths univ,
      HalfSixIntervalTriangleIncidenceCover paths deleted ∧ deleted.card ≤ 5 * B := by
  classical
  obtain ⟨packing, inside, apart, _, hits, cost⟩ := exists_maximum_disjoint_pattern_packing
    (halfSixProjectedIntervalSets paths) 5
    (fun _ on => card_pos.mp (by rw [halfSixProjectedIntervalSets_card (fun d => unique d) on]; decide))
    (fun _ on => (halfSixProjectedIntervalSets_card (fun d => unique d) on).le)
  refine ⟨packing.biUnion id, ?_, halfSixIntervalTriangleIncidenceCover_of_hits_projected_sets paths _ hits,
    cost.trans (Nat.mul_le_mul_left _ (bound packing inside apart))⟩
  intro cell erased
  obtain ⟨support, packed, within⟩ := mem_biUnion.mp erased
  obtain ⟨b, cycle, _, rfl⟩ := (mem_filter.mp (inside packed)).2
  change cell ∈ fullThreeTerminalPair b ∪ cycle.startIncidences at within
  rcases mem_union.mp within with terminal | start
  · change cell ∈ {(b.river, b.vertex 2), (b.arc 1, b.vertex 2)} at terminal
    rcases mem_insert.mp terminal with rfl | terminal
    · exact mem_pieceIncidences.mpr ⟨mem_univ _, b.riverStep.2.1⟩
    obtain rfl := mem_singleton.mp terminal
    exact mem_pieceIncidences.mpr ⟨mem_univ _, (b.arcStep 1).2.1⟩
  · obtain ⟨i, _, rfl⟩ := mem_image.mp start
    exact mem_pieceIncidences.mpr ⟨mem_univ _, (cycle.step i).1⟩

/-- The five-cell packing criterion gives indexed output-average
cleaning after opposite pruning. -/
theorem regularization_list_output_average_half_six_of_projected_packing {n p r B : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (bound : ∀ packing ⊆ halfSixProjectedIntervalSets (removeOppositeIntersections paths),
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ B)
    (pay : (∑ i, (paths i).length) + r * (5 * B) ≤
      r * (∑ i, (removeOppositeIntersections paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨deleted, occupied, cover, cost⟩ := exists_halfSixInterval_cover_of_projected_packing _
    (fun diff => removeOppositeIntersections_unique simple free (by decide) diff) bound
  apply regularization_list_output_average_half_six_of_interval_triangle_cover
    paths simple free hn hp dense long deleted cover
  dsimp only
  rw [inter_eq_right.mpr occupied]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left r cost) _).trans pay

/-- The five-cell packing criterion also keeps distinct nonempty output. -/
theorem regularization_literal_output_average_half_six_of_projected_packing {n p r B : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (bound : ∀ packing ⊆ halfSixProjectedIntervalSets (removeOppositeIntersections paths),
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ B)
    (pay : (∑ i, (paths i).length) + r * (5 * B) ≤
      r * (∑ i, (removeOppositeIntersections paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (7056 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨deleted, occupied, cover, cost⟩ := exists_halfSixInterval_cover_of_projected_packing _
    (fun diff => removeOppositeIntersections_unique (fun i => (valid i).2) free (by decide) diff) bound
  apply regularization_literal_output_average_half_six_of_interval_triangle_cover
    paths distinct valid free hn hp dense deleted cover
  dsimp only
  rw [inter_eq_right.mpr occupied]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left r cost) _).trans pay

end OnlineReachabilityPreservers
