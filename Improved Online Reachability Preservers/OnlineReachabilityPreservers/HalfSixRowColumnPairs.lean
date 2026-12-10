import OnlineReachabilityPreservers.HalfSixCommonRoleSeparation

/-! Two-cell projections of interval obstructions within a column or row. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- A backward terminal pattern can be hit at the terminal on its river or
at the start of the terminal's outgoing cycle comparison. -/
def halfSixTerminalColumnPair {n p : ℕ} {paths : Fin p → List (Fin n)} {v : Fin n}
    (pattern : HalfSixTerminalPattern paths v) : Finset (Fin p × Fin n) :=
  {(pattern.triangle.river, v), (pattern.cycle 0, v)}

/-- Each obstruction yields an edge between two occupied incidences.
Backward terminal edges stay in one column, and return-interval edges
stay in one row. -/
def IsHalfSixRowColumnPair {n p : ℕ} (paths : Fin p → List (Fin n))
    (cells : Finset (Fin p × Fin n)) : Prop :=
  (∃ (v : Fin n) (pattern : HalfSixTerminalPattern paths v),
    pattern.cycle 2 < pattern.cycle 0 ∧ cells = halfSixTerminalColumnPair pattern) ∨
  (∃ (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths) (j : Fin 3) (i : Fin 2),
    b.arc i = cycle.row j ∧
    Before paths (cycle.row j) (cycle.vertex j) (b.vertex i.castSucc) ∧
    Before paths (cycle.row j) (b.vertex i.succ) (cycle.vertex (j + 1)) ∧
    cells = {(cycle.row j, cycle.vertex j), (cycle.row j, b.vertex i.succ)}) ∨
  (∃ (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths) (j : Fin 3),
    b.river = cycle.row j ∧
    Before paths (cycle.row j) (b.vertex 0) (cycle.vertex j) ∧
    Before paths (cycle.row j) (cycle.vertex j) (b.vertex 2) ∧
    Before paths (cycle.row j) (b.vertex 2) (cycle.vertex (j + 1)) ∧
    cells = {(cycle.row j, cycle.vertex j), (cycle.row j, b.vertex 2)})

noncomputable def halfSixRowColumnPairs {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Finset (Finset (Fin p × Fin n)) := by
  classical
  exact univ.filter (IsHalfSixRowColumnPair paths)

/-- Each projected set has exactly two cells, which share a row or a label. -/
theorem halfSixRowColumnPairs_card_and_position {n p : ℕ} {paths : Fin p → List (Fin n)}
    {cells : Finset (Fin p × Fin n)} (member : cells ∈ halfSixRowColumnPairs paths) :
    cells.card = 2 ∧ ∀ x ∈ cells, ∀ y ∈ cells, x.1 = y.1 ∨ x.2 = y.2 := by
  classical
  have positional (a b : Fin p × Fin n) (different : a ≠ b) (common : a.1 = b.1 ∨ a.2 = b.2) :
      ({a,b} : Finset _).card = 2 ∧ ∀ x ∈ ({a,b} : Finset _), ∀ y ∈ ({a,b} : Finset _),
        x.1 = y.1 ∨ x.2 = y.2 := by
    refine ⟨card_pair different, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    · exact Or.inl rfl
    · exact common
    · exact common.elim (fun eq => Or.inl eq.symm) (fun eq => Or.inr eq.symm)
    · exact Or.inl rfl
  rcases (mem_filter.mp member).2 with ⟨v, pattern, _, rfl⟩ |
    ⟨b, cycle, j, i, atRow, first, _, rfl⟩ | ⟨b, cycle, j, _, _, middle, _, rfl⟩
  · exact positional _ _ (fun eq => pattern.river_ne_cycle 0 (congrArg Prod.fst eq)) (Or.inr rfl)
  · have arc : Before paths (cycle.row j) (b.vertex i.castSucc) (b.vertex i.succ) :=
      atRow ▸ b.arcStep i
    exact positional _ _
      (fun eq => (first.2.2.trans arc.2.2).ne (congrArg ((paths (cycle.row j)).idxOf) (congrArg Prod.snd eq)))
      (Or.inl rfl)
  · exact positional _ _ (fun eq => listBefore_ne middle (congrArg Prod.snd eq)) (Or.inl rfl)

theorem halfSixRowColumnPairs_supported {n p : ℕ} {paths : Fin p → List (Fin n)}
    {cells : Finset (Fin p × Fin n)} (member : cells ∈ halfSixRowColumnPairs paths) :
    cells ⊆ pieceIncidences paths univ := by
  classical
  have pairSupported {a b : Fin p × Fin n}
      (first : a.2 ∈ paths a.1) (second : b.2 ∈ paths b.1) :
      ({a,b} : Finset _) ⊆ pieceIncidences paths univ := by
    intro cell within
    rcases mem_insert.mp within with rfl | within
    · exact mem_pieceIncidences.mpr ⟨mem_univ _, first⟩
    obtain rfl := mem_singleton.mp within
    exact mem_pieceIncidences.mpr ⟨mem_univ _, second⟩
  rcases (mem_filter.mp member).2 with ⟨v, pattern, _, rfl⟩ |
    ⟨b, cycle, j, i, atRow, _, last, rfl⟩ | ⟨b, cycle, j, _, _, middle, _, rfl⟩
  · apply pairSupported ?_ pattern.outStep.1
    exact Eq.mp (congrArg (fun x : Fin n => x ∈ paths pattern.triangle.river)
      pattern.terminal) pattern.triangle.riverStep.2.1
  · exact pairSupported (cycle.step j).1 last.1
  · exact pairSupported middle.1 middle.2.1

/-- Hitting the two-cell projections suffices for the original interval
cover. Either selected cell breaks one of the two comparisons. -/
theorem halfSixIntervalTriangleIncidenceCover_of_hits_row_column_pairs {n p : ℕ}
    (paths : Fin p → List (Fin n)) (deleted : Finset (Fin p × Fin n))
    (hits : ∀ pair ∈ halfSixRowColumnPairs paths, (pair ∩ deleted).Nonempty) :
    HalfSixIntervalTriangleIncidenceCover paths deleted := by
  classical
  have impossible {a b : Fin p × Fin n}
      (on : ({a,b} : Finset _) ∈ halfSixRowColumnPairs paths)
      (first : a ∉ deleted) (second : b ∉ deleted) : False := by
    obtain ⟨cell, chosen⟩ := hits _ on
    obtain ⟨within, erased⟩ := mem_inter.mp chosen
    rcases mem_insert.mp within with rfl | within
    · exact first erased
    obtain rfl := mem_singleton.mp within
    exact second erased
  constructor
  · intro v pattern earlier ⟨bridgeKept, cycleKept⟩
    have member : halfSixTerminalColumnPair pattern ∈ halfSixRowColumnPairs paths :=
      mem_filter.mpr ⟨mem_univ _, Or.inl ⟨v, pattern, earlier, rfl⟩⟩
    apply impossible member ?_ (cycleKept 0).1
    exact Eq.mp (congrArg (fun x : Fin n => (pattern.triangle.river, x) ∉ deleted)
      pattern.terminal) bridgeKept.1.2
  · intro b cycle j uses ⟨bridgeKept, cycleKept⟩
    rcases uses with ⟨i, row, first, last⟩ | ⟨row, first, middle, last⟩
    · exact impossible (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl
        ⟨b, cycle, j, i, row, first, last, rfl⟩)⟩) (cycleKept j).1
        (row ▸ (bridgeKept.2 i).2)
    · exact impossible (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr
        ⟨b, cycle, j, row, first, middle, last, rfl⟩)⟩) (cycleKept j).1
        (row ▸ bridgeKept.1.2)

/-- A bound on the size of a matching of row or column edges yields an
interval cover of at most twice that size. -/
theorem exists_halfSixInterval_cover_of_row_column_packing {n p B : ℕ}
    (paths : Fin p → List (Fin n))
    (bound : ∀ packing ⊆ halfSixRowColumnPairs paths,
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ B) :
    ∃ deleted ⊆ pieceIncidences paths univ,
      HalfSixIntervalTriangleIncidenceCover paths deleted ∧ deleted.card ≤ 2 * B := by
  classical
  obtain ⟨packing, inside, apart, _, hits, cost⟩ := exists_maximum_disjoint_pattern_packing
    (halfSixRowColumnPairs paths) 2
    (fun _ on => card_pos.mp (by rw [(halfSixRowColumnPairs_card_and_position on).1]; decide))
    (fun _ on => (halfSixRowColumnPairs_card_and_position on).1.le)
  refine ⟨packing.biUnion id, ?_, halfSixIntervalTriangleIncidenceCover_of_hits_row_column_pairs
    paths _ hits, cost.trans (Nat.mul_le_mul_left _ (bound packing inside apart))⟩
  intro cell erased
  obtain ⟨pair, picked, within⟩ := mem_biUnion.mp erased
  exact halfSixRowColumnPairs_supported (inside picked) within

/-- A matching bound on the projected row and column edges yields the
same output-average caps after opposite pruning. -/
theorem regularization_list_output_average_half_six_of_row_column_packing {n p r B : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (bound : ∀ packing ⊆ halfSixRowColumnPairs (removeOppositeIntersections paths),
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ B)
    (pay : (∑ i, (paths i).length) + r * (2 * B) ≤
      r * (∑ i, (removeOppositeIntersections paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨deleted, occupied, cover, cost⟩ := exists_halfSixInterval_cover_of_row_column_packing _ bound
  apply regularization_list_output_average_half_six_of_interval_triangle_cover
    paths simple free hn hp dense long deleted cover
  dsimp only
  rw [inter_eq_right.mpr occupied]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left r cost) _).trans pay

/-- The row and column packing criterion gives distinct nonempty output
from distinct nonempty input. -/
theorem regularization_literal_output_average_half_six_of_row_column_packing {n p r B : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (bound : ∀ packing ⊆ halfSixRowColumnPairs (removeOppositeIntersections paths),
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ B)
    (pay : (∑ i, (paths i).length) + r * (2 * B) ≤
      r * (∑ i, (removeOppositeIntersections paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (7056 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨deleted, occupied, cover, cost⟩ := exists_halfSixInterval_cover_of_row_column_packing _ bound
  apply regularization_literal_output_average_half_six_of_interval_triangle_cover
    paths distinct valid free hn hp dense deleted cover
  dsimp only
  rw [inter_eq_right.mpr occupied]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left r cost) _).trans pay

end OnlineReachabilityPreservers
