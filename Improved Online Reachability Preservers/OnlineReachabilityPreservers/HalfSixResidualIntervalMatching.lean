import OnlineReachabilityPreservers.HalfSixNearbyIntervalPairs

/-! After accounting for nearby cells, only interval obstructions
with no such pair remain in the bipartite matching bound. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sym2

/-- The pairs of bridge and cycle supports whose union contains no
occupied pair in the specified row or occurrence windows. -/
noncomputable def halfSixFarIntervalRepairPairs {n p : ℕ}
    (paths : Fin p → List (Fin n)) (R C : ℕ) :
    Finset (Finset (Fin p × Fin n) × Finset (Fin p × Fin n)) := by
  classical
  exact (halfSixIntervalRepairPairs paths).filter (fun e =>
    ¬ ∃ a b : OccupiedPathCell paths,
      a.val ∈ e.1 ∪ e.2 ∧ b.val ∈ e.1 ∪ e.2 ∧ NearbyOccupiedCells R C a b)

theorem halfSixIntervalNearbyPairs_iff_farPairs_empty {n p R C : ℕ}
    {paths : Fin p → List (Fin n)} :
    HalfSixIntervalNearbyPairs paths R C ↔ halfSixFarIntervalRepairPairs paths R C = ∅ := by
  classical
  constructor
  · intro locality
    apply eq_empty_iff_forall_notMem.mpr
    intro pair on
    obtain ⟨original, far⟩ := mem_filter.mp on
    apply far
    apply locality
    rw [halfSixIntervalRepairPatterns_eq_pair_unions]
    exact mem_image_of_mem _ original
  · intro noFar cells on
    rw [halfSixIntervalRepairPatterns_eq_pair_unions] at on
    obtain ⟨pair, original, rfl⟩ := mem_image.mp on
    by_contra missing
    have far : pair ∈ halfSixFarIntervalRepairPairs paths R C :=
      mem_filter.mpr ⟨original, missing⟩
    simp only [noFar, notMem_empty] at far

/-- The bridge-cycle support pairs whose union does not contain one
of the specified occupied-cell pairs. -/
noncomputable def halfSixUncoveredIntervalRepairPairs {n p : ℕ}
    (paths : Fin p → List (Fin n)) (initial : Finset (Sym2 (OccupiedPathCell paths))) :
    Finset (Finset (Fin p × Fin n) × Finset (Fin p × Fin n)) := by
  classical
  exact (halfSixIntervalRepairPairs paths).filter (fun e =>
    ¬ ∃ a b : OccupiedPathCell paths,
      a.val ∈ e.1 ∪ e.2 ∧ b.val ∈ e.1 ∪ e.2 ∧ a ≠ b ∧ s(a,b) ∈ initial)

theorem halfSixFarIntervalRepairPairs_eq_uncovered {n p : ℕ}
    (paths : Fin p → List (Fin n)) (R C : ℕ) :
    halfSixFarIntervalRepairPairs paths R C =
      halfSixUncoveredIntervalRepairPairs paths (nearbyOccupiedPairs paths R C) := by
  classical
  ext pair
  simp only [halfSixFarIntervalRepairPairs, halfSixUncoveredIntervalRepairPairs, mem_filter]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨a,b,inA,inB,close⟩
    exact ⟨a,b,inA,inB,close.ne,close.mem_nearbyOccupiedPairs⟩
  · rintro ⟨a,b,inA,inB,_,paired⟩
    rcases mem_nearbyOccupiedPairs_iff.mp paired with close | close
    · exact ⟨a,b,inA,inB,close⟩
    · exact ⟨b,a,inB,inA,close⟩

/-- Extend a specified family of occupied cell pairs by one pair per vertex
in a minimum cover of the remaining bipartite graph. -/
theorem exists_halfSixIntervalCellPairCover_of_uncovered_matching {n p P : ℕ}
    (paths : Fin p → List (Fin n)) (initial : Finset (Sym2 (OccupiedPathCell paths)))
    (bounded : ∀ chosen, BipartitePairMatching (halfSixUncoveredIntervalRepairPairs paths initial) chosen →
      chosen.card ≤ P) :
    ∃ edges : Finset (Sym2 (OccupiedPathCell paths)), HalfSixIntervalCellPairCover paths edges ∧
      initial ⊆ edges ∧ edges.card ≤ initial.card + P := by
  classical
  let uncovered := halfSixUncoveredIntervalRepairPairs paths initial
  obtain ⟨A, B, chosen, left, right, cover, matching, size⟩ :=
    exists_bipartite_pair_cover_and_matching uncovered
  let support := A ∪ B
  have supported (s : support) : 2 ≤ s.val.card ∧ s.val ⊆ pieceIncidences paths univ := by
    rcases mem_union.mp s.property with onA | onB
    · obtain ⟨pair, on, same⟩ := mem_image.mp (left onA)
      have original : pair ∈ halfSixIntervalRepairPairs paths := (mem_filter.mp on).1
      exact ⟨same ▸ le_trans (by decide : 2 ≤ 6) (halfSixIntervalRepairPairs_card_eq_six original).1.ge,
        same ▸ (halfSixIntervalRepairPairs_supported original).2.2.1⟩
    · obtain ⟨pair, on, same⟩ := mem_image.mp (right onB)
      have original : pair ∈ halfSixIntervalRepairPairs paths := (mem_filter.mp on).1
      exact ⟨same ▸ le_trans (by decide : 2 ≤ 6) (halfSixIntervalRepairPairs_card_eq_six original).2.ge,
        same ▸ (halfSixIntervalRepairPairs_supported original).2.2.2⟩
  have existsPair (s : support) :
      ∃ a b : OccupiedPathCell paths, a.val ∈ s.val ∧ b.val ∈ s.val ∧ a ≠ b := by
    obtain ⟨a, aMem, b, bMem, ne⟩ := one_lt_card.mp (supported s).1
    exact ⟨⟨a, (supported s).2 aMem⟩, ⟨b, (supported s).2 bMem⟩,
      aMem, bMem, fun same => ne (congrArg Subtype.val same)⟩
  choose a b pair using existsPair
  let select (s : support) := s(a s,b s)
  let extra := (univ : Finset support).image select
  refine ⟨initial ∪ extra, ?_, subset_union_left, ?_⟩
  · intro cells on
    by_cases hit : ∃ a b : OccupiedPathCell paths,
        a.val ∈ cells ∧ b.val ∈ cells ∧ a ≠ b ∧ s(a,b) ∈ initial
    · obtain ⟨x,y,insideX,insideY,ne,paired⟩ := hit
      exact ⟨x,y,insideX,insideY,ne,mem_union_left _ paired⟩
    · rw [halfSixIntervalRepairPatterns_eq_pair_unions] at on
      obtain ⟨obstruction, original, rfl⟩ := mem_image.mp on
      have remaining : obstruction ∈ uncovered := mem_filter.mpr ⟨original, hit⟩
      have add (s : support) (inCells : s.val ⊆ obstruction.1 ∪ obstruction.2) :
          ∃ x y : OccupiedPathCell paths, x.val ∈ obstruction.1 ∪ obstruction.2 ∧
            y.val ∈ obstruction.1 ∪ obstruction.2 ∧ x ≠ y ∧
              s(x,y) ∈ initial ∪ extra :=
        ⟨a s,b s,inCells (pair s).1,inCells (pair s).2.1,(pair s).2.2,
          mem_union_right _ (mem_image_of_mem select (mem_univ s))⟩
      rcases cover obstruction remaining with onA | onB
      · exact add ⟨obstruction.1,mem_union_left _ onA⟩ subset_union_left
      · exact add ⟨obstruction.2,mem_union_right _ onB⟩ subset_union_right
  · have extraCount : extra.card ≤ P := calc
      extra.card ≤ (univ : Finset support).card := card_image_le
      _ = support.card := by simp
      _ ≤ A.card + B.card := card_union_le _ _
      _ = chosen.card := size
      _ ≤ _ := bounded chosen matching
    exact (card_union_le _ _).trans (Nat.add_le_add_left extraCount _)

/-- A small matching of the pairs left after the near pairs gives a
cover of all interval obstructions by occupied pairs. -/
theorem exists_halfSixIntervalCellPairCover_of_far_matching {n p R C K : ℕ}
    (paths : Fin p → List (Fin n))
    (bounded : ∀ chosen, BipartitePairMatching (halfSixFarIntervalRepairPairs paths R C) chosen →
      chosen.card ≤ K * (pieceIncidences paths univ).card) :
    ∃ edges : Finset (Sym2 (OccupiedPathCell paths)), HalfSixIntervalCellPairCover paths edges ∧
      edges.card ≤ (R + C + K) * (pieceIncidences paths univ).card := by
  rw [halfSixFarIntervalRepairPairs_eq_uncovered] at bounded
  obtain ⟨edges,cover,_,count⟩ :=
    exists_halfSixIntervalCellPairCover_of_uncovered_matching paths (nearbyOccupiedPairs paths R C) bounded
  refine ⟨edges,cover,count.trans ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add_right (nearbyOccupiedPairs_card_le paths R C) _

local notation "Before" => SourceAudit.BeforeIn

/-- A linear matching bound on the remaining far pairs gives the
indexed output-average half-six guarantee. -/
theorem regularization_list_output_average_half_six_of_far_matching
    {n p R C K : ℕ} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (bounded : ∀ chosen, BipartitePairMatching (halfSixFarIntervalRepairPairs paths R C) chosen →
      chosen.card ≤ K * (∑ i, (paths i).length))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let r := 2 * (2 * (R + C + K) + 1)
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨edges, cover, count⟩ := exists_halfSixIntervalCellPairCover_of_far_matching paths
    (by simpa only [pieceIncidences_card simple univ] using bounded)
  exact regularization_list_output_average_half_six_of_linear_cell_pairs
    paths simple edges cover (by simpa only [pieceIncidences_card simple univ] using count)
    free hn hp dense long

/-- A linear matching bound on the remaining far pairs gives the
distinct nonempty output-average half-six guarantee. -/
theorem regularization_literal_output_average_half_six_of_far_matching
    {n p R C K : ℕ} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (bounded : ∀ chosen, BipartitePairMatching (halfSixFarIntervalRepairPairs paths R C) chosen →
      chosen.card ≤ K * (∑ i, (paths i).length))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let r := 2 * (2 * (R + C + K) + 1)
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (7056 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have simple (i : Fin p) := (valid i).2
  obtain ⟨edges, cover, count⟩ := exists_halfSixIntervalCellPairCover_of_far_matching paths
    (by simpa only [pieceIncidences_card simple univ] using bounded)
  exact regularization_literal_output_average_half_six_of_linear_cell_pairs
    paths distinct valid edges cover (by simpa only [pieceIncidences_card simple univ] using count)
    free hn hp dense

end OnlineReachabilityPreservers
