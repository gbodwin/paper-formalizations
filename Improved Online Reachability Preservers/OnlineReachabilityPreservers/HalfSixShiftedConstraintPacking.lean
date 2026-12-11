import OnlineReachabilityPreservers.HalfSixMinimumSurvivingSupportCover
import OnlineReachabilityPreservers.HalfSixIntervalPacking

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- The occupied incidences on each active shifted repair constraint.
Protected corners give pairs, and crossings with a surviving reverse
give four incidences across the two rows. -/
noncomputable def halfSixActiveShiftedConstraints {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L) : Finset (Finset (Fin r × Fin n)) :=
  let block i x := ((rows i).idxOf x+(offset i).val)/L
  let corners := univ.filter fun c : Fin r × Fin n × Fin n =>
    ThreeBridgeCornerPairOn rows c.1 c.2.1 c.2.2 ∧ block c.1 c.2.1 ≠ block c.1 c.2.2
  let opposites := univ.filter fun c : Fin r × Fin r × Fin n × Fin n =>
    c.1 ≠ c.2.1 ∧ Before rows c.1 c.2.2.1 c.2.2.2 ∧ Before rows c.2.1 c.2.2.2 c.2.2.1 ∧
      block c.1 c.2.2.1 ≠ block c.1 c.2.2.2 ∧ block c.2.1 c.2.2.2 = block c.2.1 c.2.2.1
  (corners.image fun c => {(c.1,c.2.1),(c.1,c.2.2)}) ∪
    opposites.image fun c => {(c.1,c.2.2.1),(c.1,c.2.2.2),(c.2.1,c.2.2.2),(c.2.1,c.2.2.1)}

theorem halfSixActiveShiftedConstraints_properties {n r L : ℕ}
    {rows : Fin r → List (Fin n)} {offset : Fin r → Fin L}
    {edge : Finset (Fin r × Fin n)} (on : edge ∈ halfSixActiveShiftedConstraints rows offset) :
    edge.Nonempty ∧ edge.card ≤ 4 ∧ edge ⊆ pieceIncidences rows univ := by
  have occupied (i : Fin r) (x : Fin n) (live : x ∈ rows i) : (i,x) ∈ pieceIncidences rows univ :=
    mem_pieceIncidences.mpr ⟨mem_univ _,live⟩
  rcases mem_union.mp on with corner | opposite
  · obtain ⟨⟨i,x,y⟩,inside,rfl⟩ := mem_image.mp corner
    have before := (mem_filter.mp inside).2.1.before
    refine ⟨⟨(i,x),mem_insert_self _ _⟩,?_, ?_⟩
    · exact (card_insert_le (i,x) {(i,y)}).trans (by simp)
    · intro cell member
      rcases mem_insert.mp member with rfl | last
      · exact occupied i x before.1
      · obtain rfl := mem_singleton.mp last
        exact occupied i y before.2.1
  · obtain ⟨⟨i,j,x,y⟩,inside,rfl⟩ := mem_image.mp opposite
    obtain ⟨_,forward,reverse,_,_⟩ := (mem_filter.mp inside).2
    refine ⟨⟨(i,x),mem_insert_self _ _⟩,?_,?_⟩
    · calc
        _ ≤ ({(i,y),(j,y),(j,x)} : Finset (Fin r × Fin n)).card+1 :=
          card_insert_le (i,x) {(i,y),(j,y),(j,x)}
        _ ≤ (({(j,y),(j,x)} : Finset (Fin r × Fin n)).card+1)+1 :=
          Nat.add_le_add_right (card_insert_le (i,y) {(j,y),(j,x)}) _
        _ ≤ ((({(j,x)} : Finset (Fin r × Fin n)).card+1)+1)+1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le (j,y) {(j,x)}) _) _
        _ = 4 := by simp
    · intro cell member
      simp only [mem_insert,mem_singleton] at member
      rcases member with rfl | rfl | rfl | rfl
      · exact occupied i x forward.1
      · exact occupied i y forward.2.1
      · exact occupied j y reverse.1
      · exact occupied j x reverse.2.1

/-- The shifted cover conditions are exactly the requirement to
hit each active pair or four-incidence constraint. -/
theorem halfSixJointPhaseCover_iff_hit_active_constraints {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L) (mask : Finset (Fin r × Fin n)) :
    HalfSixJointPhaseCover rows offset mask ↔ mask ⊆ pieceIncidences rows univ ∧
      ∀ edge ∈ halfSixActiveShiftedConstraints rows offset, (edge ∩ mask).Nonempty := by
  constructor
  · rintro ⟨occupied,opposites,corners⟩
    refine ⟨occupied,?_⟩
    intro edge on
    rcases mem_union.mp on with corner | opposite
    · obtain ⟨⟨i,x,y⟩,inside,rfl⟩ := mem_image.mp corner
      obtain ⟨role,cross⟩ := (mem_filter.mp inside).2
      rcases corners i x y role cross with first | second
      · exact ⟨(i,x),mem_inter.mpr ⟨by simp,first⟩⟩
      · exact ⟨(i,y),mem_inter.mpr ⟨by simp,second⟩⟩
    · obtain ⟨⟨i,j,x,y⟩,inside,rfl⟩ := mem_image.mp opposite
      obtain ⟨apart,forward,reverse,cross,live⟩ := (mem_filter.mp inside).2
      rcases opposites i j x y apart forward reverse cross live with first | second | third | fourth
      · exact ⟨(i,x),mem_inter.mpr ⟨by simp,first⟩⟩
      · exact ⟨(i,y),mem_inter.mpr ⟨by simp,second⟩⟩
      · exact ⟨(j,y),mem_inter.mpr ⟨by simp,third⟩⟩
      · exact ⟨(j,x),mem_inter.mpr ⟨by simp,fourth⟩⟩
  · rintro ⟨occupied,hits⟩
    refine ⟨occupied,?_,?_⟩
    · intro i j x y apart forward reverse cross live
      have on : ({(i,x),(i,y),(j,y),(j,x)} : Finset (Fin r × Fin n)) ∈ halfSixActiveShiftedConstraints rows offset :=
        mem_union_right _ (mem_image.mpr ⟨(i,j,x,y),
          mem_filter.mpr ⟨mem_univ _,apart,forward,reverse,cross,live⟩,rfl⟩)
      obtain ⟨cell,member⟩ := hits _ on
      obtain ⟨positions,erased⟩ := mem_inter.mp member
      simp only [mem_insert,mem_singleton] at positions
      rcases positions with rfl | rfl | rfl | rfl
      · exact Or.inl erased
      · exact Or.inr (Or.inl erased)
      · exact Or.inr (Or.inr (Or.inl erased))
      · exact Or.inr (Or.inr (Or.inr erased))
    · intro i x y role cross
      have on : ({(i,x),(i,y)} : Finset (Fin r × Fin n)) ∈ halfSixActiveShiftedConstraints rows offset :=
        mem_union_left _ (mem_image.mpr ⟨(i,x,y),mem_filter.mpr ⟨mem_univ _,role,cross⟩,rfl⟩)
      obtain ⟨cell,member⟩ := hits _ on
      obtain ⟨positions,erased⟩ := mem_inter.mp member
      rcases mem_insert.mp positions with rfl | last
      · exact Or.inl erased
      · obtain rfl := mem_singleton.mp last
        exact Or.inr erased

/-- Keep only the shifted constraints not already hit by the seed. -/
noncomputable def halfSixResidualShiftedConstraints {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L) (seed : Finset (Fin r × Fin n)) :
    Finset (Finset (Fin r × Fin n)) :=
  (halfSixActiveShiftedConstraints rows offset).filter fun edge => Disjoint edge seed

/-- A disjoint packing of residual constraints forces an extra
erasure in each packed constraint for any cover extending the seed. -/
theorem halfSixResidualPacking_card_le_new_erasures {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L) {seed mask : Finset (Fin r × Fin n)}
    (cover : HalfSixJointPhaseCover rows offset mask) (includes : seed ⊆ mask)
    {packing : Finset (Finset (Fin r × Fin n))}
    (inside : packing ⊆ halfSixResidualShiftedConstraints rows offset seed)
    (disjoint : (packing : Set (Finset (Fin r × Fin n))).PairwiseDisjoint id) :
    packing.card ≤ mask.card-seed.card := by
  rw [← card_sdiff_of_subset includes]
  apply disjoint_patterns_card_le_cover disjoint
  intro edge packed
  obtain ⟨active, away⟩ := mem_filter.mp (inside packed)
  obtain ⟨incidence, hit⟩ :=
    ((halfSixJointPhaseCover_iff_hit_active_constraints rows offset mask).mp cover).2 edge active
  obtain ⟨edgeMem, maskMem⟩ := mem_inter.mp hit
  have outside : incidence ∉ seed := fun inSeed => Finset.disjoint_left.mp away edgeMem inSeed
  exact ⟨incidence,mem_inter.mpr ⟨edgeMem,mem_sdiff.mpr ⟨maskMem,outside⟩⟩⟩

/-- A maximal disjoint packing of residual constraints extends the
seed to a cover, costing at most four incidences per packed edge. -/
theorem exists_halfSixPhaseCover_of_residual_packing {n r L B : ℕ}
    (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L) (seed : Finset (Fin r × Fin n))
    (occupied : seed ⊆ pieceIncidences rows univ)
    (bound : ∀ packing ⊆ halfSixResidualShiftedConstraints rows offset seed,
      (packing : Set (Finset (Fin r × Fin n))).PairwiseDisjoint id → packing.card ≤ B) :
    ∃ mask, HalfSixJointPhaseCover rows offset mask ∧ seed ⊆ mask ∧ mask.card ≤ seed.card+4*B := by
  let candidates := halfSixResidualShiftedConstraints rows offset seed
  have nonemptyEdge (edge) (on : edge ∈ candidates) :=
    (halfSixActiveShiftedConstraints_properties (mem_filter.mp on).1).1
  have sizeEdge (edge) (on : edge ∈ candidates) :=
    (halfSixActiveShiftedConstraints_properties (mem_filter.mp on).1).2.1
  obtain ⟨packing, inside, apart, _, covered, cost⟩ :=
    exists_maximum_disjoint_pattern_packing candidates 4 nonemptyEdge sizeEdge
  let added := packing.biUnion id
  have addedInside : added ⊆ pieceIncidences rows univ := by
    intro cell present
    obtain ⟨edge,on,contains⟩ := mem_biUnion.mp present
    exact (halfSixActiveShiftedConstraints_properties (mem_filter.mp (inside on)).1).2.2 contains
  have hits : ∀ edge ∈ halfSixActiveShiftedConstraints rows offset, (edge ∩ (seed ∪ added)).Nonempty := by
    intro edge on
    by_cases disjoint : Disjoint edge seed
    · obtain ⟨cell,present⟩ := covered _ (mem_filter.mpr ⟨on,disjoint⟩)
      exact ⟨cell, mem_inter.mpr ⟨(mem_inter.mp present).1,mem_union_right _ (mem_inter.mp present).2⟩⟩
    · obtain ⟨cell,present⟩ := not_disjoint_iff_nonempty_inter.mp disjoint
      obtain ⟨e,inSeed⟩ := mem_inter.mp present
      exact ⟨cell,mem_inter.mpr ⟨e,mem_union_left _ inSeed⟩⟩
  refine ⟨seed ∪ added,(halfSixJointPhaseCover_iff_hit_active_constraints rows offset _).mpr
    ⟨union_subset occupied addedInside,hits⟩,subset_union_left,?_⟩
  exact (card_union_le seed added).trans (Nat.add_le_add_left (cost.trans (Nat.mul_le_mul_left 4 (bound _ inside apart))) _)


private theorem halfSixRetainedBlock_mem_of_mask_subset {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L)
    {seed mask : Finset (Fin r × Fin n)} (larger : seed ⊆ mask)
    {j : ShiftedHalfSixBlockIndex rows L (fun i => (offset i).val)} {x : Fin n}
    (kept : x ∈ maskedShiftedHalfSixBlocks rows (fun i => (offset i).val) mask j) :
    x ∈ maskedShiftedHalfSixBlocks rows (fun i => (offset i).val) seed j := by
  unfold maskedShiftedHalfSixBlocks at kept ⊢
  obtain ⟨block, notErased⟩ := List.mem_filter.mp kept
  exact List.mem_filter.mpr ⟨block, decide_eq_true (fun inSeed => (of_decide_eq_true notErased) (larger inSeed))⟩

private theorem halfSixMaskedShiftedOccupied_subset {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L)
    {seed mask : Finset (Fin r × Fin n)} (larger : seed ⊆ mask) :
    maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val) mask ⊆
      maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val) seed := by
  intro j on
  have live := (mem_filter.mp on).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro gone
  apply live
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x kept
  have hit := halfSixRetainedBlock_mem_of_mask_subset rows offset larger kept
  simp [gone] at hit

/-- Extending an erasure mask can increase the adaptive charge by
at most the extra erasures. Both support fees are nonincreasing. -/
theorem halfSixAdaptiveSurvivingCharge_le_of_superset {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (offset : Fin r → Fin L)
    {seed mask : Finset (Fin r × Fin n)} (larger : seed ⊆ mask) :
    halfSixAdaptiveSurvivingCharge rows offset mask ≤
      halfSixAdaptiveSurvivingCharge rows offset seed+(mask.card-seed.card) := by
  let phase i := (offset i).val
  let after := maskedShiftedHalfSixBlocks rows (L := L) phase
  have labels :
      maskedShiftedHalfSixVertices rows (L := L) phase mask ⊆
        maskedShiftedHalfSixVertices rows (L := L) phase seed := by
    intro x on
    obtain ⟨j,_,kept⟩ := mem_biUnion.mp on
    exact mem_biUnion.mpr ⟨j,mem_univ _,List.mem_toFinset.mpr (halfSixRetainedBlock_mem_of_mask_subset rows offset larger (List.mem_toFinset.mp kept))⟩
  have blocks := halfSixMaskedShiftedOccupied_subset rows offset larger
  have degree : halfSixMaskedMaximumDegree rows offset mask ≤ halfSixMaskedMaximumDegree rows offset seed := by
    apply Finset.sup_le
    intro x _
    have included : occurrences (fun j => (after mask j).toFinset) x ⊆
        occurrences (fun j => (after seed j).toFinset) x := by
      intro j on
      have live := (mem_occurrences (marks := fun k => (after mask k).toFinset)).mp on
      exact mem_occurrences.mpr (List.mem_toFinset.mpr
        (halfSixRetainedBlock_mem_of_mask_subset rows offset larger (List.mem_toFinset.mp live)))
    exact (card_le_card included).trans (le_sup (f := fun y => (occurrences (fun j => (after seed j).toFinset) y).card)
      (mem_univ x))
  have length : halfSixMaskedMaximumLength rows offset mask ≤ halfSixMaskedMaximumLength rows offset seed := by
    apply Finset.sup_le
    intro j _
    have afterSimple (a : Finset (Fin r × Fin n)) : (after a j).Nodup :=
      (maskedShiftedHalfSixBlocks_sublist rows phase a j).nodup (List.filter_sublist.nodup (simple j.fst))
    have count : (after mask j).length ≤ (after seed j).length := by
      rw [← List.toFinset_card_of_nodup (afterSimple mask),← List.toFinset_card_of_nodup (afterSimple seed)]
      exact card_le_card fun x live => List.mem_toFinset.mpr
        (halfSixRetainedBlock_mem_of_mask_subset rows offset larger (List.mem_toFinset.mp live))
    exact count.trans (le_sup (f := fun k => (after seed k).length) (mem_univ j))
  have labelFees := Nat.mul_le_mul (Nat.div_le_div_right (c := 4) (Nat.sub_le_sub_right degree 1)) (card_le_card labels)
  have rowFees := Nat.mul_le_mul (Nat.div_le_div_right (c := 4) (Nat.sub_le_sub_right length 1)) (card_le_card blocks)
  have maskSize := card_le_card larger
  unfold halfSixAdaptiveSurvivingCharge
  dsimp only
  change
    ((halfSixMaskedMaximumDegree rows offset mask-1)/4)*(maskedShiftedHalfSixVertices rows phase mask).card ≤
      ((halfSixMaskedMaximumDegree rows offset seed-1)/4)*(maskedShiftedHalfSixVertices rows phase seed).card at labelFees
  change
    ((halfSixMaskedMaximumLength rows offset mask-1)/4)*(maskedShiftedHalfSixOccupied rows phase mask).card ≤
      ((halfSixMaskedMaximumLength rows offset seed-1)/4)*(maskedShiftedHalfSixOccupied rows phase seed).card at rowFees
  dsimp only [phase] at labelFees rowFees
  omega

/-- If the seed fits the row budget, residual packing bounds how
much more an adaptive cover can charge. -/
theorem halfSixMinimumAdaptiveFittingCharge_le_seed_and_residual_packing {n p r L B : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (offset : Fin r → Fin L) (seed : Finset (Fin r × Fin n))
    (occupied : seed ⊆ pieceIncidences rows univ)
    (fits : (maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val) seed).card ≤ p)
    (bound : ∀ packing ⊆ halfSixResidualShiftedConstraints rows offset seed,
      (packing : Set (Finset (Fin r × Fin n))).PairwiseDisjoint id → packing.card ≤ B) :
    halfSixMinimumAdaptiveFittingCharge rows p offset ≤ halfSixAdaptiveSurvivingCharge rows offset seed+4*B := by
  obtain ⟨mask,cover,larger,size⟩ := exists_halfSixPhaseCover_of_residual_packing rows offset seed occupied bound
  have afterFits : (maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val) mask).card ≤ p :=
    (card_le_card (halfSixMaskedShiftedOccupied_subset rows offset larger)).trans fits
  have cost := halfSixAdaptiveSurvivingCharge_le_of_superset rows simple offset larger
  exact (halfSixMinimumAdaptiveFittingCharge_le rows p offset cover afterFits).trans
    (cost.trans (Nat.add_le_add_left (by omega) _))

/-- Averaged residual packing bounds certify the half-six cleaner
from any fitted seed masks. -/
theorem regularization_list_output_average_half_six_of_shifted_residual_packing
    {n p r L retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (allowed : Finset (Fin r → Fin L)) (nonempty : allowed.Nonempty)
    (seeds : (Fin r → Fin L) → Finset (Fin r × Fin n)) (B : (Fin r → Fin L) → ℕ)
    (occupied : ∀ offset ∈ allowed, seeds offset ⊆ pieceIncidences rows univ)
    (fits : ∀ offset ∈ allowed,
      (maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val) (seeds offset)).card ≤ p)
    (bound : ∀ offset ∈ allowed, ∀ packing ⊆ halfSixResidualShiftedConstraints rows offset (seeds offset),
      (packing : Set (Finset (Fin r × Fin n))).PairwiseDisjoint id → packing.card ≤ B offset)
    (debit : let M := ∑ i, (rows i).length
      (M:ℚ)+(retention:ℚ)*(𝔼 offset ∈ allowed,
        ((halfSixAdaptiveSurvivingCharge rows offset (seeds offset)+4*B offset : ℕ) : ℚ)) ≤
        (retention*M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  apply regularization_list_output_average_half_six_of_minimum_adaptive_charge rows simple half allowed nonempty
  have compare :
      (𝔼 offset ∈ allowed, (halfSixMinimumAdaptiveFittingCharge rows p offset : ℚ)) ≤
        𝔼 offset ∈ allowed, ((halfSixAdaptiveSurvivingCharge rows offset (seeds offset)+4*B offset : ℕ) : ℚ) := by
    apply Finset.expect_le_expect
    intro offset on
    exact_mod_cast halfSixMinimumAdaptiveFittingCharge_le_seed_and_residual_packing rows simple offset
      (seeds offset) (occupied offset on) (fits offset on) (bound offset on)
  exact (add_le_add_right (mul_le_mul_of_nonneg_left compare (Nat.cast_nonneg retention)) _).trans debit

end OnlineReachabilityPreservers
