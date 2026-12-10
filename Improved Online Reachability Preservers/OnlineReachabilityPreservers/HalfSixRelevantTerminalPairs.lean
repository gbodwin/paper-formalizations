import OnlineReachabilityPreservers.HalfSixFullThreeRepair

/-! Terminal pairs for the full three-bridges that can spoil a half-six split. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- A full three-bridge can contribute to an interval obstruction through a
backward terminal pattern or an occupied return interval on a shared row. -/
def IsHalfSixRelevantBridge {n p : ℕ} {paths : Fin p → List (Fin n)}
    (b : Bridge (Before paths) 1) : Prop :=
  (∃ (v : Fin n) (pattern : HalfSixTerminalPattern paths v),
    pattern.triangle = b ∧ pattern.cycle 2 < pattern.cycle 0) ∨
  (∃ (cycle : DirectedRowTriangle paths) (j : Fin 3),
    b.UsesReturnInterval (cycle.row j) (cycle.vertex j) (cycle.vertex (j + 1)))

/-- These terminal pairs come from witnessed half-six interval patterns. -/
noncomputable def halfSixRelevantTerminalPairs {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Finset (Finset (Fin p × Fin n)) := by
  classical
  exact univ.filter fun pair =>
    ∃ b : Bridge (Before paths) 1, IsHalfSixRelevantBridge b ∧ pair = fullThreeTerminalPair b

/-- Hitting only the relevant terminal pairs avoids the two kinds of
half-six interval obstruction in the erased family. -/
theorem halfSixIntervalTriangleIncidenceCover_of_hits_relevantTerminalPairs {n p : ℕ}
    (paths : Fin p → List (Fin n)) (deleted : Finset (Fin p × Fin n))
    (hits : ∀ pair ∈ halfSixRelevantTerminalPairs paths, (pair ∩ deleted).Nonempty) :
    HalfSixIntervalTriangleIncidenceCover paths deleted := by
  classical
  have excludes {b : Bridge (Before paths) 1} (relevant : IsHalfSixRelevantBridge b) :
      ¬ b.AvoidsDeletedIncidences deleted := by
    intro allKept
    obtain ⟨cell, hit⟩ := hits (fullThreeTerminalPair b)
      (mem_filter.mpr ⟨mem_univ _, b, relevant, rfl⟩)
    obtain ⟨within, erased⟩ := mem_inter.mp hit
    exact disjoint_left.mp (disjoint_fullThreeTerminalPair_of_avoids allKept) within erased
  exact ⟨fun v pattern earlier survival =>
      excludes (Or.inl ⟨v, pattern, rfl, earlier⟩) survival.1,
    fun b cycle j uses survival => excludes (Or.inr ⟨cycle, j, uses⟩) survival.1⟩

/-- Relevance can only remove pairs from the full-three terminal family. -/
theorem halfSixRelevantTerminalPairs_subset {n p : ℕ} (paths : Fin p → List (Fin n)) :
    halfSixRelevantTerminalPairs paths ⊆ fullThreeTerminalPairs paths := by
  classical
  intro pair member
  obtain ⟨b, _, equal⟩ := (mem_filter.mp member).2
  exact mem_filter.mpr ⟨mem_univ _, b, equal⟩

/-- A maximum disjoint packing supplies an occupied mask at a charge of
two incidences per packing member. -/
theorem exists_halfSixInterval_cover_of_relevant_terminal_packing {n p B : ℕ}
    (paths : Fin p → List (Fin n))
    (bound : ∀ packing ⊆ halfSixRelevantTerminalPairs paths,
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ B) :
    ∃ deleted ⊆ pieceIncidences paths univ,
      HalfSixIntervalTriangleIncidenceCover paths deleted ∧ deleted.card ≤ 2 * B := by
  obtain ⟨deleted, occupied, hits, cost⟩ :=
    exists_full_three_terminal_pair_mask paths _ (halfSixRelevantTerminalPairs_subset paths) bound
  exact ⟨deleted, occupied, halfSixIntervalTriangleIncidenceCover_of_hits_relevantTerminalPairs
    paths deleted hits, cost⟩

/-- With no directed comparison triangle, even a family with full
three-bridges has no relevant terminal pairs. -/
theorem halfSixRelevantTerminalPairs_eq_empty_of_no_directed_triangle {n p : ℕ}
    (paths : Fin p → List (Fin n)) (none : IsEmpty (DirectedRowTriangle paths)) :
    halfSixRelevantTerminalPairs paths = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro pair member
  obtain ⟨b, relevant, _⟩ := (mem_filter.mp member).2
  rcases relevant with ⟨v, pattern, _⟩ | ⟨cycle, _⟩
  · exact none.false (DirectedRowTriangle.ofTerminalPattern pattern)
  · exact none.false cycle

/-- After opposite pruning, a bound on the packing of relevant terminal
pairs suffices for indexed output-average cleaning. -/
theorem regularization_list_output_average_half_six_of_relevant_terminal_packing {n p r B : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (bound : ∀ packing ⊆ halfSixRelevantTerminalPairs (removeOppositeIntersections paths),
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ B)
    (pay : (∑ i, (paths i).length) + r * (2 * B) ≤
      r * (∑ i, (removeOppositeIntersections paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨deleted, occupied, cover, cost⟩ := exists_halfSixInterval_cover_of_relevant_terminal_packing _ bound
  apply regularization_list_output_average_half_six_of_interval_triangle_cover
    paths simple free hn hp dense long deleted cover
  dsimp only
  rw [inter_eq_right.mpr occupied]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left r cost) _).trans pay

/-- The relevant terminal packing criterion also gives distinct nonempty
output from distinct nonempty input. -/
theorem regularization_literal_output_average_half_six_of_relevant_terminal_packing {n p r B : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (bound : ∀ packing ⊆ halfSixRelevantTerminalPairs (removeOppositeIntersections paths),
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ B)
    (pay : (∑ i, (paths i).length) + r * (2 * B) ≤
      r * (∑ i, (removeOppositeIntersections paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (7056 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨deleted, occupied, cover, cost⟩ := exists_halfSixInterval_cover_of_relevant_terminal_packing _ bound
  apply regularization_literal_output_average_half_six_of_interval_triangle_cover
    paths distinct valid free hn hp dense deleted cover
  dsimp only
  rw [inter_eq_right.mpr occupied]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left r cost) _).trans pay

end OnlineReachabilityPreservers
