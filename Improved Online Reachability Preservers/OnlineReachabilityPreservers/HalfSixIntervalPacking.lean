import OnlineReachabilityPreservers.HalfSixJointPatternCount
import OnlineReachabilityPreservers.HalfSixPrePruningRepair

/-! Control an interval repair by packing disjoint obstruction supports. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Any incidence cover has at least one distinct member per disjoint pattern. -/
theorem disjoint_patterns_card_le_cover {A : Type*} [DecidableEq A]
    {packing : Finset (Finset A)} (disjoint : (packing : Set (Finset A)).PairwiseDisjoint id)
    {chosen : Finset A} (hits : ∀ edge ∈ packing, (edge ∩ chosen).Nonempty) :
    packing.card ≤ chosen.card := by
  classical
  let hit (edge : packing) := (hits edge.val edge.property).choose
  have hit_mem (edge : packing) : hit edge ∈ edge.val ∩ chosen :=
    (hits edge.val edge.property).choose_spec
  let select (edge : packing) : chosen := ⟨hit edge, (mem_inter.mp (hit_mem edge)).2⟩
  have one : Function.Injective select := by
    intro a b same
    apply Subtype.ext
    by_contra apart
    have common : hit a = hit b := congrArg Subtype.val same
    exact (Finset.disjoint_left.mp (disjoint a.property b.property apart)
      (mem_inter.mp (hit_mem a)).1 (common.symm ▸ (mem_inter.mp (hit_mem b)).1))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective select one

/-- The union of a maximum disjoint packing hits the entire family. It
costs at most the maximum pattern size times the size of the packing. -/
theorem exists_maximum_disjoint_pattern_packing {A : Type*} [DecidableEq A]
    (family : Finset (Finset A)) (rank : ℕ)
    (nonempty : ∀ edge ∈ family, edge.Nonempty)
    (bounded : ∀ edge ∈ family, edge.card ≤ rank) :
    ∃ packing ⊆ family, (packing : Set (Finset A)).PairwiseDisjoint id ∧
      (∀ other ⊆ family, (other : Set (Finset A)).PairwiseDisjoint id → other.card ≤ packing.card) ∧
      (∀ edge ∈ family, (edge ∩ packing.biUnion id).Nonempty) ∧
      (packing.biUnion id).card ≤ rank * packing.card := by
  classical
  let candidates := family.powerset.filter (fun s : Finset (Finset A) =>
    (s : Set (Finset A)).PairwiseDisjoint id)
  have eligible (s : Finset (Finset A)) :
      s ∈ candidates ↔ s ⊆ family ∧ (s : Set (Finset A)).PairwiseDisjoint id := by
    simp only [candidates, mem_filter, mem_powerset]
  have empty : (∅ : Finset (Finset A)) ∈ candidates :=
    (eligible _).mpr ⟨empty_subset _, by simp⟩
  obtain ⟨packing, packed, maxCard⟩ := exists_max_image candidates Finset.card ⟨∅,empty⟩
  obtain ⟨inside, apart⟩ := (eligible _).mp packed
  have maxPacking (other : Finset (Finset A)) (sub : other ⊆ family)
      (pairwise : (other : Set (Finset A)).PairwiseDisjoint id) : other.card ≤ packing.card :=
    maxCard _ ((eligible _).mpr ⟨sub, pairwise⟩)
  refine ⟨packing, inside, apart, maxPacking, ?_, ?_⟩
  · intro edge member
    by_contra misses
    have away {f : Finset A} (on : f ∈ packing) : Disjoint edge f := by
      apply Finset.disjoint_left.mpr
      intro x a b
      exact misses ⟨x, mem_inter.mpr ⟨a, mem_biUnion.mpr ⟨f, on, b⟩⟩⟩
    have fresh : edge ∉ packing := by
      intro on
      obtain ⟨x, present⟩ := nonempty edge member
      exact Finset.disjoint_left.mp (away on) present present
    have enlarged : ((insert edge packing : Finset (Finset A)) : Set (Finset A)).PairwiseDisjoint id := by
      intro a am b bm ne
      rcases mem_insert.mp am with rfl | aIn <;> rcases mem_insert.mp bm with rfl | bIn
      · exact (ne rfl).elim
      · exact away bIn
      · exact (away aIn).symm
      · exact apart aIn bIn ne
    have count := maxPacking (insert edge packing) (insert_subset_iff.mpr ⟨member, inside⟩) enlarged
    rw [card_insert_of_notMem fresh] at count
    omega
  · calc
      _ ≤ ∑ edge ∈ packing, (id edge).card := card_biUnion_le
      _ ≤ ∑ _ ∈ packing, rank := sum_le_sum fun e on => bounded e (inside on)
      _ = _ := by simp [Nat.mul_comm]

/-- A bounded disjoint packing of interval patterns controls the first
erasure cost. No assumption on the number of mixed rectangles is needed. -/
theorem exists_halfSixInterval_cover_of_packing_bound {n p P : ℕ} (paths : Fin p → List (Fin n))
    (bounded : ∀ packing ⊆ halfSixIntervalRepairPatterns paths,
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ P) :
    ∃ deleted ⊆ pieceIncidences paths univ, HalfSixIntervalTriangleIncidenceCover paths deleted ∧
      deleted.card ≤ 12 * P := by
  obtain ⟨packing, inside, apart, _, hits, cost⟩ := exists_maximum_disjoint_pattern_packing
    (halfSixIntervalRepairPatterns paths) 12
    (fun _ on => card_pos.mp (by have h := (halfSixIntervalRepairPatterns_card_bounds on).1; omega))
    (fun _ on => (halfSixIntervalRepairPatterns_card_bounds on).2)
  exact ⟨packing.biUnion id,
    fun cell on => by
      obtain ⟨set, packed, present⟩ := mem_biUnion.mp on
      exact halfSixIntervalRepairPatterns_supported (inside packed) present,
    (hits_halfSixIntervalRepairPatterns_iff paths _).mp hits,
    cost.trans (Nat.mul_le_mul_left 12 (bounded packing inside apart))⟩


/-- Count only interval obstructions. The existing overlap-first hitting
bound needs no charge for repeated-intersection rectangles in this family. -/
theorem exists_halfSixInterval_cover_of_count {n p : ℕ} (paths : Fin p → List (Fin n)) :
    ∃ deleted ⊆ pieceIncidences paths univ, HalfSixIntervalTriangleIncidenceCover paths deleted ∧
      11 * deleted.card ≤ 5 * (halfSixIntervalRepairPatterns paths).card +
        (pieceIncidences paths univ).card := by
  obtain ⟨deleted, supported, hits, bound⟩ :=
    finite_hitting_set_card 5 (pieceIncidences paths univ) (halfSixIntervalRepairPatterns paths)
      (fun _ on => halfSixIntervalRepairPatterns_supported on)
      (fun _ on => (halfSixIntervalRepairPatterns_card_bounds on).1)
  exact ⟨deleted, supported, (hits_halfSixIntervalRepairPatterns_iff paths deleted).mp hits, bound⟩

/-- Either the count of different interval patterns or their disjoint
packing number can guarantee a first erasure of at most half the mass. -/
theorem exists_halfSixInterval_cover_of_sparse_obstructions {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (sparse : 10 * (halfSixIntervalRepairPatterns paths).card ≤ 9 * (∑ i, (paths i).length) ∨
      ∀ packing ⊆ halfSixIntervalRepairPatterns paths,
        (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id →
          24 * packing.card ≤ ∑ i, (paths i).length) :
    ∃ deleted ⊆ pieceIncidences paths univ, HalfSixIntervalTriangleIncidenceCover paths deleted ∧
      2 * deleted.card ≤ ∑ i, (paths i).length := by
  rcases sparse with count | packed
  · obtain ⟨deleted, supported, cover, loss⟩ := exists_halfSixInterval_cover_of_count paths
    rw [pieceIncidences_card simple univ] at loss
    exact ⟨deleted, supported, cover, by omega⟩
  · let P := (∑ i, (paths i).length) / 24
    have bound (packing : Finset (Finset (Fin p × Fin n))) (inside : packing ⊆ halfSixIntervalRepairPatterns paths)
        (separate : (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id) : packing.card ≤ P := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 24)).mpr
      simpa only [Nat.mul_comm] using packed packing inside separate
    obtain ⟨deleted, supported, cover, loss⟩ := exists_halfSixInterval_cover_of_packing_bound paths bound
    have scale : 24 * P ≤ ∑ i, (paths i).length := Nat.mul_div_le _ _
    exact ⟨deleted, supported, cover, by omega⟩

/-- Either interval sparsity test gives the indexed output-average
half-six witness with retention (M/1568). The packing test bounds
every disjoint packing. -/
theorem regularization_list_output_average_half_six_of_sparse_interval_obstructions {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (sparse : 10 * (halfSixIntervalRepairPatterns paths).card ≤ 9 * (∑ i, (paths i).length) ∨
      ∀ packing ⊆ halfSixIntervalRepairPatterns paths,
        (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id →
          24 * packing.card ≤ ∑ i, (paths i).length)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1568 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨deleted, supported, cover, loss⟩ := exists_halfSixInterval_cover_of_sparse_obstructions paths simple sparse
  refine regularization_list_output_average_half_six_of_pre_pruning_interval_cover (r := 4)
    paths simple free deleted cover ?_ hn hp dense long
  dsimp only
  rw [inter_eq_right.mpr supported]
  omega

/-- The same sparsity tests give distinct nonempty half-six output,
within both original budgets, with retention (M/28224). -/
theorem regularization_literal_output_average_half_six_of_sparse_interval_obstructions {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (sparse : 10 * (halfSixIntervalRepairPatterns paths).card ≤ 9 * (∑ i, (paths i).length) ∨
      ∀ packing ⊆ halfSixIntervalRepairPatterns paths,
        (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id →
          24 * packing.card ≤ ∑ i, (paths i).length)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ 28224 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨deleted, supported, cover, loss⟩ :=
    exists_halfSixInterval_cover_of_sparse_obstructions paths (fun i => (valid i).2) sparse
  refine regularization_literal_output_average_half_six_of_pre_pruning_interval_cover (r := 4)
    paths distinct valid free deleted cover ?_ hn hp dense
  dsimp only
  rw [inter_eq_right.mpr supported]
  omega

/-- An input that fails the indexed cleaning guarantee must have both
many distinct interval patterns and a large disjoint packing of them. -/
theorem halfSix_interval_obstructions_of_no_output_average_cleaning {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (noClean :
      let M := ∑ i, (paths i).length
      ¬ ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
        M ≤ 1568 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean) :
    let M := ∑ i, (paths i).length
    9 * M < 10 * (halfSixIntervalRepairPatterns paths).card ∧
      ∃ packing ⊆ halfSixIntervalRepairPatterns paths,
        (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id ∧ M < 24 * packing.card := by
  have blocked : ¬ (10 * (halfSixIntervalRepairPatterns paths).card ≤ 9 * (∑ i, (paths i).length) ∨
      ∀ packing ⊆ halfSixIntervalRepairPatterns paths,
        (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id →
          24 * packing.card ≤ ∑ i, (paths i).length) :=
    fun sparse => noClean (regularization_list_output_average_half_six_of_sparse_interval_obstructions
      paths simple sparse free hn hp dense long)
  push Not at blocked
  exact blocked

end OnlineReachabilityPreservers
