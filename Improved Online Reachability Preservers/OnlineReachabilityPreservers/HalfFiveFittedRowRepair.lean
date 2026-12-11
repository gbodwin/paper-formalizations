import OnlineReachabilityPreservers.FrozenRoundedWidthTrimming
import OnlineReachabilityPreservers.HalfFiveForestOverlapBlocks

/-! Combine two partner repairs and fit the degree budget when the rows already fit. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- Each opposite pair has at least two common labels, so the difference
between the two overlap charges counts the opposite row pairs. -/
theorem oppositePairOverlapPotential_eq_excess_add_pairs {V : Type*} [LinearOrder V] [Fintype V]
    {p : ℕ} (rows : Fin p → List V) :
    oppositePairOverlapPotential rows =
      oppositePairOverlapExcess rows + (orderedOppositePairs rows).card := by
  classical
  calc
    oppositePairOverlapPotential rows = ∑ a ∈ orderedOppositePairs rows,
        (((rows a.1).toFinset ∩ (rows a.2).toFinset).card - 2 + 1) := by
      unfold oppositePairOverlapPotential
      apply sum_congr rfl
      intro a on
      obtain ⟨x, _, y, compares⟩ := mem_orderedOppositePairs.mp on
      have common (z : V) (first : z ∈ rows a.1) (second : z ∈ rows a.2) :
          z ∈ (rows a.1).toFinset ∩ (rows a.2).toFinset :=
        mem_inter.mpr ⟨List.mem_toFinset.mpr first, List.mem_toFinset.mpr second⟩
      have two : 2 ≤ ((rows a.1).toFinset ∩ (rows a.2).toFinset).card := by
        rcases compares with ⟨forward, backward⟩ | ⟨forward, backward⟩
        · exact one_lt_card.mpr ⟨x, common x forward.1 backward.2.1,
            y, common y forward.2.1 backward.1, listBefore_ne forward⟩
        · exact one_lt_card.mpr ⟨x, common x backward.2.1 forward.1,
            y, common y backward.1 forward.2.1, listBefore_ne forward⟩
      change ((rows a.1).toFinset ∩ (rows a.2).toFinset).card - 1 =
        ((rows a.1).toFinset ∩ (rows a.2).toFinset).card - 2 + 1
      omega
    _ = _ := by rw [sum_add_distrib, oppositePairOverlapExcess]; simp

/-- Choose the better of the forest and overlap-excess repairs.
The opposite-pair count cancels when the two retention bounds are combined. -/
theorem exists_partner_repair_with_forest_and_overlap_credit {V : Type*} [LinearOrder V] [Fintype V]
    {p : ℕ} (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      20 * (∑ i, (rows i).length) ≤
        23 * (∑ i, (kept i).length) + 8 * oppositePairOverlapPotential rows := by
  obtain ⟨forest, subForest, uniqueForest, massForest⟩ :=
    exists_local_opposite_partner_sublists_of_branching_count rows simple
  obtain ⟨overlap, subOverlap, uniqueOverlap, massOverlap⟩ :=
    exists_partner_repair_with_overlap_excess_of_initial_potential rows simple
  have branches := multipleLaterPartnerCount_le_pairs rows free (by decide)
  have charge := oppositePairOverlapPotential_eq_excess_add_pairs rows
  rcases le_total (∑ i, (forest i).length) (∑ i, (overlap i).length) with order | order
  · exact ⟨overlap, subOverlap, uniqueOverlap, by omega⟩
  · exact ⟨forest, subForest, uniqueForest, by omega⟩

/-- Every simple half-three-free family has a partner-unique restriction
of at least twelve twenty-thirds of its incidence mass. -/
theorem exists_twelve_twenty_thirds_partner_repair {V : Type*} [LinearOrder V] [Fintype V]
    {p : ℕ} (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      12 * (∑ i, (rows i).length) ≤ 23 * (∑ i, (kept i).length) := by
  obtain ⟨kept, sub, unique, mass⟩ := exists_partner_repair_with_forest_and_overlap_credit rows simple free
  have potential := oppositePairOverlapPotential_add_nonempty_le_mass rows free
  exact ⟨kept, sub, unique, by omega⟩

/-- Restoring protected cells gives credit in the combined bound. -/
theorem exists_partner_repair_with_protected_forest_and_overlap_credit {V : Type*}
    [LinearOrder V] [Fintype V] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      12 * (∑ i, (rows i).length) + 11 * protectedIncidenceCount rows marks +
        8 * (firstOrLatestCells (unmarkedOppositeRows rows marks)).card ≤
          23 * (∑ i, (kept i).length) := by
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  have residualSimple (i : Fin p) : (residual i).Nodup := (sub i).nodup (simple i)
  have residualFree : HalfBridgeFree (Before residual) 3 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  obtain ⟨small, smallSub, unique, mass⟩ :=
    exists_partner_repair_with_forest_and_overlap_credit residual residualSimple residualFree
  have credit := oppositePairOverlapPotential_add_first_or_latest_le_mass residualSimple residualFree
  obtain ⟨kept, keptSub, allMarked, partnerUnique, original, retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  simp only [residual] at mass credit
  exact ⟨kept, keptSub, allMarked, partnerUnique, by omega⟩

/-- The combined protected and first-or-latest credit pays for fitting
both original-average budgets. -/
theorem regularization_list_frozen_half_five_of_forest_and_overlap_credit {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (marks : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (credit : 15 * (∑ i, (rows i).length) ≤ 176 * protectedIncidenceCount rows marks +
      128 * (firstOrLatestCells (unmarkedOppositeRows rows marks)).card) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 1000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_nine_sixteenths_partner_mass rows simple free hn hp dense long
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept, sub, _, unique, mass⟩ :=
    exists_partner_repair_with_protected_forest_and_overlap_credit rows simple freeThree marks matched
  exact ⟨kept, sub, unique, by omega⟩

private theorem degree_only_fit_margin {M K R a : ℕ} (positive : 0 < M)
    (lower : 14 * M ≤ 27 * K) (upper : K ≤ M) (split : R + a = K)
    (vertex : 15 * M * a ≤ K ^ 2) :
    2002 * M ≤ 4000 * R := by
  have lo : 14 * (M : ℝ) ≤ 27 * (K : ℝ) := by exact_mod_cast lower
  have hi : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast upper
  have paid : 15 * (M : ℝ) * (a : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast vertex
  have kept : (R : ℝ) + (a : ℝ) = (K : ℝ) := by exact_mod_cast split
  have comparison := mul_nonneg (sub_nonneg.mpr lo)
    (show 0 ≤ 391 * (M : ℝ) - 27 * (K : ℝ) by linarith only [hi, Nat.cast_nonneg (α := ℝ) M])
  have identity : 15 * (M : ℝ) * (K : ℝ) =
      15 * (M : ℝ) * (R : ℝ) + 15 * (M : ℝ) * (a : ℝ) := by rw [← kept]; ring
  have margin : (15 * (M : ℝ)) * ((2002 / 4000 : ℝ) * (M : ℝ)) ≤
      (15 * (M : ℝ)) * (R : ℝ) := by
    nlinarith only [comparison, paid, identity, sq_nonneg (M : ℝ)]
  have cancelled := le_of_mul_le_mul_left margin
    (show 0 < 15 * (M : ℝ) by have h : 0 < (M : ℝ) := Nat.cast_pos.mpr positive; positivity)
  exact_mod_cast (show (2002 : ℝ) * (M : ℝ) ≤ 4000 * (R : ℝ) by linarith only [cancelled])

/-- The exact degree-trim denominator allows for rounding the original
width down and for the one unused position in a completed degree block. -/
theorem packed_degree_trim_capacity {n M : ℕ} (hn : 0 < n) (dense : 8 * n ≤ M) :
    16 * M ≤ 4 * ((4 * M / n - 1) * n) + 8 * n := by
  let D := 4 * M / n
  have wide : 1 ≤ D := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have widthBudget := four_average_width_product hn (M := M)
  change 4 * M < D * n + n at widthBudget
  have split : D * n = (D - 1) * n + n := by
    rw [← Nat.succ_mul, show (D - 1).succ = D by omega]
  change 16 * M ≤ 4 * ((D - 1) * n) + 8 * n
  omega

/-- Fit the degree budget for already fitted paths and charge the frozen
lower caps using the original thresholds and the actual row count. -/
theorem regularization_list_frozen_half_five_of_packed_vertices_and_actual_row_charge {n p M retention : ℕ}
    {I : Type*} [Fintype I] [LinearOrder I]
    (rows : I → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8 * n ≤ M) (long : p ≤ M)
    (width : ∀ i, (rows i).length ≤ 4 * M / p) (room : Fintype.card I ≤ p)
    (upper : (∑ i, (rows i).length) ≤ M)
    (enough : ∀ R loss : ℕ, R + loss = ∑ i, (rows i).length →
      4 * ((4 * M / n - 1) * n) * loss ≤ (∑ i, (rows i).length) ^ 2 →
      M + retention * (((M - 1) / (4 * n)) * n + ((M - 1) / (4 * p)) * Fintype.card I) ≤ retention * R) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let D := 4 * M / n
  have nFit : n ≤ M := by omega
  have Dwide : 2 ≤ D := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have capacity := packed_degree_trim_capacity hn dense
  change 16 * M ≤ 4 * ((D - 1) * n) + 8 * n at capacity
  let copies := oppositeCohortCopiedRows rows D
  let raw := fun i => (copies i).toFinset
  have copySimple (i : I) : (copies i).Nodup :=
    List.Nodup.of_map Sigma.fst ((oppositeCohortCopiedRows_project rows D i).symm ▸ simple i)
  have copyLength (i : I) : (copies i).length = (rows i).length := by
    simpa only [List.length_map] using congrArg List.length (oppositeCohortCopiedRows_project rows D i)
  have rawMass : ∑ i, (raw i).card = ∑ i, (rows i).length :=
    sum_congr rfl (fun i _ => (List.toFinset_card_of_nodup (copySimple i)).trans (copyLength i))
  have copyFree := oppositeCohortCopiedRows_halfFive D simple free
  obtain ⟨degree, fullV, filledV, restV⟩ := oppositeCohortCopiedRows_profile D Dwide unique
  have rest : (univ \ fullV).card ≤ n := by simpa only [Fintype.card_fin] using restV
  have capacityEnough : M ≤ (D - 1) * n := by omega
  obtain ⟨A, aFit, lost, lostBound, retained⟩ := trim_full_vertex_blocks_quadratic_of_lower_bound
    raw fullV (show 0 < D - 1 by omega) filledV rest
    (rawMass.trans_le (upper.trans capacityEnough))
  let crop := restrictListPaths copies A (univ : Finset I)
  have cropSimple (i : (univ : Finset I)) : (crop i).Nodup :=
    restrictListPath_nodup (copySimple i.val) A
  have cropFree : HalfBridgeFree (Before crop) 5 :=
    restrictListPaths_halfFree copySimple copyFree A univ
  have cropLength (i : (univ : Finset I)) : (crop i).length ≤ 4 * M / p := calc
    _ = (raw i.val ∩ A).card := restrictListPath_length (copySimple i.val) A
    _ ≤ (raw i.val).card := card_le_card inter_subset_left
    _ = (rows i.val).length := (List.toFinset_card_of_nodup (copySimple i.val)).trans (copyLength i.val)
    _ ≤ _ := width i.val
  have projected : (fun i => (crop i).toFinset) = rectanglePaths raw A univ :=
    funext (restrictListPaths_toFinset copies A univ)
  have cropDegree (v : A) : (occurrences (fun i => (crop i).toFinset) v).card ≤ D := by
    rw [projected]
    exact (rectanglePaths_degree_le raw A univ v).trans (degree v.val)
  have croppedMass : (∑ i, (crop i).length) + lost = ∑ i, (rows i).length := by
    rw [← rawMass, ← retained]
    congr 1
    exact sum_congr rfl (fun i _ => (List.toFinset_card_of_nodup (cropSimple i)).symm.trans
      (congrArg card (congrFun projected i)))
  rw [rawMass] at lostBound
  have vFit : Fintype.card A ≤ n := by simpa only [Fintype.card_coe] using aFit
  have qFit : Fintype.card (univ : Finset I) ≤ p := by
    simpa only [Fintype.card_coe, card_univ] using room
  have charge : ((M - 1) / (4 * n)) * Fintype.card A +
        ((M - 1) / (4 * p)) * Fintype.card (univ : Finset I) ≤
        ((M - 1) / (4 * n)) * n + ((M - 1) / (4 * p)) * Fintype.card I := by
    rw [show Fintype.card ↥(univ : Finset I) = Fintype.card I by simp]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ vFit) _
  have paid := (Nat.add_le_add_left (Nat.mul_le_mul_left retention charge) M).trans
    (enough _ _ croppedMass lostBound)
  refine regularization_list_frozen_of_rounded_peel_rectangle (half := true) (k := 5)
    crop cropSimple cropFree hn hp nFit long cropLength cropDegree (by omega)
    univ univ (by simpa only [card_univ] using vFit) (by simpa only [card_univ] using qFit) ?_
  simp only [card_univ, inter_univ]
  apply paid.trans_eq
  congr 1
  exact sum_congr rfl fun i _ => (List.toFinset_card_of_nodup (cropSimple i)).symm

/-- Fit the degree budget for already fitted paths and charge the frozen
lower caps using the original integer peeling thresholds. -/
theorem regularization_list_frozen_half_five_of_packed_vertices_and_rounded_degree_margin {n p M retention : ℕ}
    {I : Type*} [Fintype I] [LinearOrder I]
    (rows : I → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8 * n ≤ M) (long : p ≤ M)
    (width : ∀ i, (rows i).length ≤ 4 * M / p) (room : Fintype.card I ≤ p)
    (upper : (∑ i, (rows i).length) ≤ M)
    (enough : ∀ R loss : ℕ, R + loss = ∑ i, (rows i).length →
      4 * ((4 * M / n - 1) * n) * loss ≤ (∑ i, (rows i).length) ^ 2 →
      M + retention * frozenLowerPeelCharge n p M ≤ retention * R) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  refine regularization_list_frozen_half_five_of_packed_vertices_and_actual_row_charge
    rows simple free unique hn hp dense long width room upper ?_
  intro R loss split paid
  have charge : ((M - 1) / (4 * n)) * n + ((M - 1) / (4 * p)) * Fintype.card I ≤
      frozenLowerPeelCharge n p M := by
    unfold frozenLowerPeelCharge
    rw [Nat.mul_comm n, Nat.mul_comm p]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ room) _
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left retention charge) M).trans
    (enough _ _ split paid)

/-- Fit the degree budget for already fitted paths. The mass calculation
may use the exact degree-trim denominator. -/
theorem regularization_list_frozen_half_five_of_packed_vertices_and_degree_margin {n p M retention : ℕ}
    {I : Type*} [Fintype I] [LinearOrder I]
    (rows : I → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8 * n ≤ M) (long : p ≤ M)
    (width : ∀ i, (rows i).length ≤ 4 * M / p) (room : Fintype.card I ≤ p)
    (upper : (∑ i, (rows i).length) ≤ M)
    (enough : ∀ R loss : ℕ, R + loss = ∑ i, (rows i).length →
      4 * ((4 * M / n - 1) * n) * loss ≤ (∑ i, (rows i).length) ^ 2 →
      (retention + 2) * M ≤ 2 * retention * R) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  refine regularization_list_frozen_half_five_of_packed_vertices_and_rounded_degree_margin
    rows simple free unique hn hp dense long width room upper ?_
  intro R loss split paid
  have first : 4 * (n * ((M - 1) / (4 * n))) ≤ M := calc
    _ = ((M - 1) / (4 * n)) * (4 * n) := by ring
    _ ≤ M - 1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have second : 4 * (p * ((M - 1) / (4 * p))) ≤ M := calc
    _ = ((M - 1) / (4 * p)) * (4 * p) := by ring
    _ ≤ M - 1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have bound : 2 * frozenLowerPeelCharge n p M ≤ M := by
    unfold frozenLowerPeelCharge
    omega
  have scaled := Nat.mul_le_mul_left retention bound
  have enough := enough R loss split paid
  rw [Nat.add_mul, Nat.mul_assoc] at enough
  have left : retention * (2 * frozenLowerPeelCharge n p M) =
      2 * (retention * frozenLowerPeelCharge n p M) := by ring
  rw [left] at scaled
  omega

/-- When the path pieces fit already, use only the quadratic vertex
charge before applying the two lower caps. -/
theorem regularization_list_frozen_half_five_of_packed_vertices_and_fitted_rows {n p M : ℕ}
    {I : Type*} [Fintype I] [LinearOrder I]
    (rows : I → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8 * n ≤ M) (long : p ≤ M)
    (width : ∀ i, (rows i).length ≤ 4 * M / p) (room : Fintype.card I ≤ p)
    (lower : 14 * M ≤ 27 * (∑ i, (rows i).length)) (upper : (∑ i, (rows i).length) ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  refine regularization_list_frozen_half_five_of_packed_vertices_and_degree_margin rows simple free
    unique hn hp dense long width room upper ?_
  intro R loss split paid
  have capacity := packed_degree_trim_capacity hn dense
  have denominator : 15 * M ≤ 4 * ((4 * M / n - 1) * n) := by omega
  exact degree_only_fit_margin (show 0 < M by omega) lower upper split
    ((Nat.mul_le_mul_right loss denominator).trans paid)

/-- Length-capped half-five rows fit the original budgets and caps
for arbitrary opposite overlaps. -/
theorem regularization_list_frozen_half_five_of_capped_rows {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (width : ∀ i, (rows i).length ≤ 4 * (∑ j, (rows j).length) / p) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v, vFit, q, qFit, clean, nodup, allowed, lower, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, nodup, fun _ ok bridge _ => (allowed ok).false bridge,
      by omega, upper, caps⟩
  · have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
    obtain ⟨kept, sub, unique, mass⟩ :=
      exists_twelve_twenty_thirds_partner_repair rows simple freeThree
    have nRoom : 8 * n ≤ M :=
      (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
    exact regularization_list_frozen_half_five_of_packed_vertices_and_fitted_rows kept
      (fun i => (sub i).nodup (simple i)) (localOrderAdmissible_of_sublist (half := true) simple sub free)
      unique hn hp nRoom long (fun i => (sub i).length_le.trans (width i)) (by simp)
      (by omega) (sum_le_sum fun i _ => (sub i).length_le)

/-- The length-capped criterion for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_capped_rows {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (width : ∀ i, (rows i).length ≤ 4 * (∑ j, (rows j).length) / p) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_capped_rows
        rows (fun i => (valid i).2) free hn hp dense long width)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩


end OnlineReachabilityPreservers
