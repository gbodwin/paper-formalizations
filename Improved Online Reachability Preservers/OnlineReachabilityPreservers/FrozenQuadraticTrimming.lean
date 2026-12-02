import OnlineReachabilityPreservers.LocalFrozenCleaning
import OnlineReachabilityPreservers.ReverseIntersectionCopies
import OnlineReachabilityPreservers.WidthBlockProfiles

/-! Use full blocks to fit a high-mass subsystem within both frozen budgets. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

private theorem average_width_times_budget {M q : ℕ} (positive : 0 < q) (dense : q ≤ M) :
    3 * M ≤ (4 * M / q) * q := by
  have next := four_average_width_product positive (M := M)
  omega

/-- A piece longer than half the rounded factor-four width contributes
a threshold whose original-budget capacity is at least twice the mass. -/
theorem half_average_width_capacity {M q : ℕ} (positive : 0 < q) :
    2*M ≤ ((4*M/q)/2 + 1)*q := by
  let width := 4*M/q
  let threshold := width/2 + 1
  have upper := Nat.lt_mul_div_succ (4*M) positive
  change 4*M < q*(width+1) at upper
  have halfWidth : width+1 ≤ 2*threshold := by dsimp only [threshold]; omega
  have ordered := Nat.mul_le_mul_left q halfWidth
  have equal : q*(2*threshold) = 2*(threshold*q) := by ring
  change 2*M ≤ threshold*q
  omega

private theorem large_cropped_mass {M K R lost : ℕ} (positive : 0 < M) (upper : K ≤ M)
    (enough : 9 * M ≤ 16 * K) (cropped : K ≤ R + lost) (loss : 6 * M * lost ≤ K ^ 2) :
    261 * M ≤ 512 * R := by
  have paid : 6 * M * K ≤ 6 * M * R + K ^ 2 := calc
    _ ≤ 6 * M * (R + lost) := Nat.mul_le_mul_left _ cropped
    _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add_left loss _
  have paidReal : 6 * (M : ℝ) * K ≤ 6 * (M : ℝ) * R + (K : ℝ) ^ 2 := by
    exact_mod_cast paid
  have lower : 0 ≤ 16 * (K : ℝ) - 9 * M := sub_nonneg.mpr (by exact_mod_cast enough)
  have upperReal : (K : ℝ) ≤ M := by exact_mod_cast upper
  have extent : 0 ≤ 87 * (M : ℝ) - 16 * K := by
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have clipped : 261 * (M : ℝ) * M ≤ 512 * (R : ℝ) * M := by
    nlinarith only [mul_nonneg lower extent, paidReal]
  apply (Nat.mul_le_mul_right_iff positive).mp
  exact_mod_cast clipped
/-- Crop both supports and charge each omitted block to the corresponding quadratic loss. -/
theorem trim_width_supports {V I : Type*} [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I]
    (paths : I → Finset V) (fullV : Finset V) (fullI : Finset I) {n p D L : ℕ}
    (Dpos : 0 < D) (Lpos : 0 < L)
    (vFilled : ∀ v ∈ fullV, D ≤ (occurrences paths v).card) (vRest : (univ \ fullV).card ≤ n)
    (iFilled : ∀ i ∈ fullI, L ≤ (paths i).card) (iRest : (univ \ fullI).card ≤ p)
    (vRoom : ∑ i, (paths i).card ≤ D * n) (iRoom : ∑ i, (paths i).card ≤ L * p) :
    ∃ A : Finset V, ∃ B : Finset I, ∃ lostV lostI : ℕ, A.card ≤ n ∧ B.card ≤ p ∧
      (∑ i, (paths i).card) ≤ (∑ i ∈ B, (paths i ∩ A).card) + (lostV + lostI) ∧
      4 * (D * n) * lostV ≤ (∑ i, (paths i).card) ^ 2 ∧
      4 * (L * p) * lostI ≤ (∑ i, (paths i).card) ^ 2 := by
  obtain ⟨A, va, lostV, boundV, exactV⟩ := trim_full_vertex_blocks_quadratic_of_lower_bound
    paths fullV Dpos vFilled vRest vRoom
  obtain ⟨B, ib, boundI⟩ := trim_full_weight_blocks_quadratic_of_lower_bound
    (fun i => (paths i).card) fullI Lpos iFilled iRest iRoom
  let lostI := ∑ i ∈ univ \ B, (paths i).card
  let R := ∑ i ∈ B, (paths i ∩ A).card
  have originalColumns : (∑ i ∈ (univ : Finset I), (paths i ∩ A).card) + lostV = ∑ i, (paths i).card := by
    rw [Finset.sum_subtype (univ : Finset I) (fun _ => Iff.rfl) (fun i => (paths i ∩ A).card)]
    have equal (i : (univ : Finset I)) : (rectanglePaths paths A univ i).card = (paths i.val ∩ A).card := by
      rw [← card_image_of_injective _ Subtype.val_injective]
      congr 1
      ext v
      simp only [rectanglePaths, mem_image, mem_filter, mem_attach, true_and, mem_inter]
      constructor
      · rintro ⟨w, onPath, rfl⟩
        exact ⟨onPath, w.property⟩
      · rintro ⟨onPath, allowed⟩
        exact ⟨⟨v, allowed⟩, onPath, rfl⟩
    simpa only [equal] using exactV
  have byRows : (∑ i ∈ (univ : Finset I), (paths i ∩ A).card) ≤ R + lostI := calc
    _ = (∑ i ∈ univ \ B, (paths i ∩ A).card) + R := (sum_sdiff (subset_univ B)).symm
    _ ≤ lostI + R := Nat.add_le_add_right (sum_le_sum fun i _ => card_le_card inter_subset_left) R
    _ = _ := Nat.add_comm _ _
  exact ⟨A, B, lostV, lostI, va, ib, (by omega), boundV, boundI⟩

/-- Trim capped pieces using lower thresholds for the heavy degree
and path blocks, then enforce both original lower caps. -/
theorem regularization_list_frozen_after_threshold_profile_trim_of_loss {V I : Type*}
    [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I] {half : Bool}
    {k n p M retention degreeThreshold pathThreshold : ℕ}
    (pieces : I → List V) (pieceSimple : ∀ i, (pieces i).Nodup)
    (allowed : localOrderAdmissible half k pieces)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (length : ∀ i, (pieces i).length ≤ 4*M/p)
    (degree : ∀ v, (occurrences (fun i => (pieces i).toFinset) v).card ≤ 4*M/n)
    (upper : ∑ i, (pieces i).length ≤ M)
    (fullV : Finset V) (fullI : Finset I) (degreePositive : 0 < degreeThreshold)
    (lengthPositive : 0 < pathThreshold)
    (filledV : ∀ v ∈ fullV, degreeThreshold ≤ (occurrences (fun j => (pieces j).toFinset) v).card)
    (restV : (univ \ fullV).card ≤ n)
    (filledI : ∀ i ∈ fullI, pathThreshold ≤ (pieces i).length)
    (restI : (univ \ fullI).card ≤ p)
    (vRoom : (∑ i, (pieces i).length) ≤ degreeThreshold*n)
    (iRoom : (∑ i, (pieces i).length) ≤ pathThreshold*p)
    (enough : let K := ∑ i, (pieces i).length
      ∀ R lostV lostI : ℕ, K ≤ R + (lostV + lostI) →
        4*(degreeThreshold*n)*lostV ≤ K^2 → 4*(pathThreshold*p)*lostI ≤ K^2 →
        (retention+2)*M ≤ 2*retention*R) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let D := 4*M/n
  let L := 4*M/p
  let raw := fun i => (pieces i).toFinset
  have setMass : (∑ i, (raw i).card) = ∑ i, (pieces i).length :=
    sum_congr rfl fun i _ => List.toFinset_card_of_nodup (pieceSimple i)
  obtain ⟨A, B, lostV, lostI, va, ib, kept, chargeV, chargeI⟩ :=
    trim_width_supports raw fullV fullI degreePositive lengthPositive filledV restV
      (fun i active => (filledI i active).trans_eq (List.toFinset_card_of_nodup (pieceSimple i)).symm)
      restI (setMass.trans_le vRoom) (setMass.trans_le iRoom)
  rw [setMass] at kept chargeV chargeI
  let crop := restrictListPaths pieces A B
  have cropSimple (i : B) : (crop i).Nodup := restrictListPath_nodup (pieceSimple i.val) A
  have cropAllowed : localOrderAdmissible half k crop := by
    cases half
    · exact restrictListPaths_fullFree pieceSimple allowed A B
    · exact restrictListPaths_halfFree pieceSimple allowed A B
  have cropLength (i : B) : (crop i).length ≤ L := calc
    _ = (raw i.val ∩ A).card := restrictListPath_length (pieceSimple i.val) A
    _ ≤ (raw i.val).card := card_le_card inter_subset_left
    _ = (pieces i.val).length := List.toFinset_card_of_nodup (pieceSimple i.val)
    _ ≤ L := length i.val
  have cropDegree (v : A) : (occurrences (fun i => (crop i).toFinset) v).card ≤ D := by
    have projected : (fun i => (crop i).toFinset) = rectanglePaths raw A B :=
      funext (restrictListPaths_toFinset pieces A B)
    rw [projected]
    exact (rectanglePaths_degree_le raw A B v).trans (degree v.val)
  have cropMass : (∑ i, (crop i).length) = ∑ i ∈ B, (raw i ∩ A).card := by
    rw [← Finset.sum_attach B (fun i => (raw i ∩ A).card)]
    exact sum_congr rfl fun i _ => restrictListPath_length (pieceSimple i.val) A
  have cropUpper : ∑ i, (crop i).length ≤ M := calc
    _ = ∑ i ∈ B, (raw i ∩ A).card := cropMass
    _ ≤ ∑ i ∈ B, (raw i).card := sum_le_sum fun _ _ => card_le_card inter_subset_left
    _ ≤ ∑ i, (raw i).card := sum_le_sum_of_subset (subset_univ B)
    _ ≤ M := setMass.trans_le upper
  refine regularization_list_frozen_after_caps_with_ratios_of_mass (retention := retention)
    (vNum := 1) (vDen := 1) (pNum := 1) (pDen := 1) crop cropSimple cropAllowed hn hp dense long
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ cropLength cropDegree cropUpper ?_
  · simpa only [one_mul, Fintype.card_coe] using va
  · simpa only [one_mul, Fintype.card_coe] using ib
  · simp only [one_mul, cropMass]
    exact enough _ lostV lostI kept chargeV chargeI

/-- Trim capped pieces from the full-degree and minimum-length
profiles, then enforce both original lower caps. -/
theorem regularization_list_frozen_after_packed_profile_trim_of_loss {V I : Type*}
    [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I] {half : Bool}
    {k n p M retention pathThreshold : ℕ}
    (pieces : I → List V) (pieceSimple : ∀ i, (pieces i).Nodup)
    (allowed : localOrderAdmissible half k pieces)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (length : ∀ i, (pieces i).length ≤ 4*M/p)
    (degree : ∀ v, (occurrences (fun i => (pieces i).toFinset) v).card ≤ 4*M/n)
    (upper : ∑ i, (pieces i).length ≤ M)
    (fullV : Finset V) (fullI : Finset I) (thresholdPositive : 0 < pathThreshold)
    (filledV : ∀ v ∈ fullV, (occurrences (fun j => (pieces j).toFinset) v).card = 4*M/n)
    (restV : (univ \ fullV).card ≤ n)
    (filledI : ∀ i ∈ fullI, pathThreshold ≤ (pieces i).length)
    (restI : (univ \ fullI).card ≤ p)
    (iRoom : (∑ i, (pieces i).length) ≤ pathThreshold*p)
    (enough : let K := ∑ i, (pieces i).length
      ∀ R lostV lostI : ℕ, K ≤ R + (lostV + lostI) →
        4*((4*M/n)*n)*lostV ≤ K^2 → 4*(pathThreshold*p)*lostI ≤ K^2 →
        (retention+2)*M ≤ 2*retention*R) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have degreePositive := (four_average_width hn dense).1
  have vRoom : (∑ i, (pieces i).length) ≤ (4*M/n)*n :=
    (upper.trans (by omega : M ≤ 3*M)).trans (average_width_times_budget hn dense)
  exact regularization_list_frozen_after_threshold_profile_trim_of_loss pieces pieceSimple allowed
    hn hp dense long length degree upper fullV fullI degreePositive thresholdPositive
    (fun v on => (filledV v on).ge) restV filledI restI vRoom iRoom enough

/-- Trim the two supports at the original widths, with separate quadratic
loss bounds at their actual rounded capacities. -/
theorem regularization_list_frozen_after_quadratic_width_trim_of_loss {V I : Type*}
    [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I] {half : Bool} {k n p M retention : ℕ}
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k (listRegularizedPaths paths (4 * M / n) (4 * M / p)))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (vertices : Fintype.card V ≤ n) (rows : Fintype.card I ≤ p)
    (upper : ∑ i, (paths i).length ≤ M)
    (enough : let K := ∑ i, (paths i).length
      ∀ R lostV lostI : ℕ, K ≤ R + (lostV + lostI) →
        4 * ((4 * M / n) * n) * lostV ≤ K ^ 2 →
        4 * ((4 * M / p) * p) * lostI ≤ K ^ 2 → (retention + 2) * M ≤ 2 * retention * R) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let D := 4*M/n
  let L := 4*M/p
  let pieces := listRegularizedPaths paths D L
  obtain ⟨Dpos, _, _⟩ := four_average_width hn dense
  obtain ⟨Lpos, _, _⟩ := four_average_width hp long
  change 0 < D at Dpos
  change 0 < L at Lpos
  have pieceSimple := listRegularizedPaths_simple paths simple D L
  obtain ⟨mass, length, degree⟩ := regularization_list_mass_caps paths simple D L Dpos Lpos
  obtain ⟨fullV, fullI, filledV, restV, filledI, restI⟩ :=
    listRegularizedPaths_full_block_profiles paths simple Dpos Lpos
  have iRoom : (∑ i, (pieces i).length) ≤ L*p :=
    ((mass.trans_le upper).trans (by omega : M ≤ 3*M)).trans (average_width_times_budget hp long)
  refine regularization_list_frozen_after_packed_profile_trim_of_loss pieces pieceSimple allowed
    hn hp dense long length degree (mass.trans_le upper) fullV fullI Lpos filledV
    (restV.le.trans vertices) (fun i on => (filledI i on).ge) (restI.le.trans rows) iRoom ?_
  dsimp only
  rw [mass]
  exact enough

/-- A subsystem carrying at least nine sixteenths of the original mass
can be split at the original widths and trimmed back to both budgets.
If the splits preserve the chosen bridge exclusion, frozen peeling keeps
at least one 104th of the original mass. -/
theorem regularization_list_frozen_after_quadratic_width_trim {V I : Type*}
    [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I] {half : Bool} {k n p M : ℕ}
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k (listRegularizedPaths paths (4 * M / n) (4 * M / p)))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (vertices : Fintype.card V ≤ n) (rows : Fintype.card I ≤ p)
    (upper : ∑ i, (paths i).length ≤ M) (lower : 9 * M ≤ 16 * (∑ i, (paths i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 104 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_after_quadratic_width_trim_of_loss paths simple allowed hn hp dense long
    vertices rows upper
  dsimp only
  intro R lostV lostI kept boundV boundI
  have timesV : 12 * M * lostV ≤ (∑ i, (paths i).length) ^ 2 := by
    apply le_trans _ boundV
    have scaled := Nat.mul_le_mul_right lostV (Nat.mul_le_mul_left 4 (average_width_times_budget hn dense))
    simpa only [← Nat.mul_assoc] using scaled
  have timesI : 12 * M * lostI ≤ (∑ i, (paths i).length) ^ 2 := by
    apply le_trans _ boundI
    have scaled := Nat.mul_le_mul_right lostI (Nat.mul_le_mul_left 4 (average_width_times_budget hp long))
    simpa only [← Nat.mul_assoc] using scaled
  have totalLoss : 6 * M * (lostV + lostI) ≤ (∑ i, (paths i).length) ^ 2 := by
    have scaled : 2 * (6 * M * (lostV + lostI)) ≤ 2 * (∑ i, (paths i).length) ^ 2 := calc
      _ = 12 * M * lostV + 12 * M * lostI := by ring
      _ ≤ _ := by rw [two_mul]; exact add_le_add timesV timesI
    exact (Nat.mul_le_mul_left_iff (by decide)).mp scaled
  have massBound := large_cropped_mass (hn.trans_le dense) upper lower kept totalLoss
  omega

local notation "Before" => SourceAudit.BeforeIn

private theorem restrict_all_rows_mass {V I : Type*} [LinearOrder V] [Fintype V] [Fintype I]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) (A : Finset V) :
    (∑ i : (univ : Finset I), (restrictListPaths paths A univ i).length) =
      ∑ v ∈ A, (occurrences (fun i => (paths i).toFinset) v).card := by
  let raw (i : I) := (paths i).toFinset
  calc
    _ = ∑ i : (univ : Finset I), (raw i.val ∩ A).card :=
      sum_congr rfl fun i _ => restrictListPath_length (simple i.val) A
    _ = ∑ i, (raw i ∩ A).card :=
      (Finset.sum_subtype (univ : Finset I) (fun _ => Iff.rfl) (fun i => (raw i ∩ A).card)).symm
    _ = ∑ v, (occurrences (fun i => raw i ∩ A) v).card := (sum_occurrences _).symm
    _ = ∑ v, if v ∈ A then (occurrences raw v).card else 0 := by
      apply sum_congr rfl
      intro v _
      by_cases keeps : v ∈ A <;> simp [occurrences, keeps]
    _ = _ := by
      rw [← sum_filter]
      simp only [filter_mem_eq_inter, univ_inter, raw]

/-- After copying the vertices of reverse intersections, keep the
heaviest original-budget number of occupied copies. Nine sixteenths of
the original mass suffice for the quadratic trims and frozen peeling. -/
theorem regularization_list_frozen_of_reverse_support_ratio {half : Bool} {k n p : ℕ}
    (cutoff : k = 4 ∨ (k = 6 ∧ half = false)) (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (support : 9 * (activeListVertices (splitReverseIntersections paths)).card ≤ 16 * n) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 104 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let copies := splitReverseIntersections paths
  let ordinary := activeListPaths copies
  let Z (i : activeListIndices copies) := (ordinary i).toFinset
  have three : 3 ≤ k := by rcases cutoff with rfl | ⟨rfl, _⟩ <;> decide
  have halfFree : HalfBridgeFree (Before paths) k := by
    cases half
    · exact (show BridgeFree (Before paths) k from allowed).halfFree
    · exact allowed
  have copySimple : ∀ i, (copies i).Nodup := splitReverseIntersections_simple simple
  have copyAllowed : localOrderAdmissible half k copies := by
    cases half
    · exact splitReverseIntersections_fullFree simple allowed
    · have small : k ≤ 4 := by
        rcases cutoff with rfl | ⟨_, impossible⟩
        · exact le_rfl
        · cases impossible
      exact splitReverseIntersections_halfFree simple halfFree small
  have ordinaryUnique : ∀ {a b x y}, a ≠ b → x ∈ ordinary a → x ∈ ordinary b →
      y ∈ ordinary a → y ∈ ordinary b → x = y :=
    restrictListPaths_unique (fun different => splitReverseIntersections_unique halfFree three different) _ _
  have ordinarySimple : ∀ i, (ordinary i).Nodup := activeListPaths_simple copies copySimple
  have ordinaryAllowed : localOrderAdmissible half k ordinary :=
    activeListPaths_admissible copies copySimple copyAllowed
  have mass : (∑ i, (ordinary i).length) = M := by
    rw [activeListPaths_mass copies copySimple]
    simp only [copies, splitReverseIntersections_length, M]
  obtain ⟨A, _, fits, retained⟩ := trim_weights_ratio (n := n) (a := 9) (b := 16)
    (univ : Finset (activeListVertices copies)) (fun v => (occurrences Z v).card)
      (by decide) (by simpa only [card_univ, Fintype.card_coe] using support)
  let chosen := restrictListPaths ordinary A univ
  have chosenMass : (∑ i, (chosen i).length) = ∑ v ∈ A, (occurrences Z v).card :=
    restrict_all_rows_mass ordinary ordinarySimple A
  have total : (∑ v, (occurrences Z v).card) = M := by
    rw [sum_occurrences]
    simpa only [Z, List.toFinset_card_of_nodup (ordinarySimple _)] using mass
  have keeps : 9 * M ≤ 16 * (∑ i, (chosen i).length) := by simpa only [total, chosenMass] using retained
  have upper : (∑ i, (chosen i).length) ≤ M := by
    rw [chosenMass, ← total]
    exact sum_le_sum_of_subset (subset_univ _)
  have chosenUnique : ∀ {a b x y}, a ≠ b → x ∈ chosen a → x ∈ chosen b →
      y ∈ chosen a → y ∈ chosen b → x = y :=
    restrictListPaths_unique (fun different => ordinaryUnique different) _ _
  have chosenSimple (i : (univ : Finset (activeListIndices copies))) : (chosen i).Nodup :=
    restrictListPath_nodup (ordinarySimple i.val) A
  have chosenAllowed : localOrderAdmissible half k chosen := by
    cases half
    · exact restrictListPaths_fullFree ordinarySimple ordinaryAllowed _ _
    · exact restrictListPaths_halfFree ordinarySimple ordinaryAllowed _ _
  have safe (D L : ℕ) : localOrderAdmissible half k (listRegularizedPaths chosen D L) := by
    rcases cutoff with rfl | ⟨rfl, rfl⟩
    · cases half
      · exact listRegularizedPaths_fullFree chosenSimple chosenUnique chosenAllowed D L
      · exact listRegularizedPaths_halfFree chosenSimple chosenUnique chosenAllowed D L
    · have four : BridgeFree (Before chosen) 4 := fun _ small => chosenAllowed (small.trans (by decide))
      exact regularizedSix_bridge_free chosenSimple (fun {_ _ _ _} => chosenUnique) four chosenAllowed D L
  apply regularization_list_frozen_after_quadratic_width_trim chosen chosenSimple (safe _ _)
    hn hp dense long _ _ upper keeps
  · simpa only [Fintype.card_coe] using fits
  · simpa only [Fintype.card_coe, card_univ, Fintype.card_fin] using card_le_univ (activeListIndices copies)

/-- The support-ratio criterion applies when at most seven ninths of
the vertices have an outgoing reverse partner at any of their occurrences. -/
theorem regularization_list_frozen_of_seven_ninths_reverse_vertices {half : Bool} {k n p : ℕ}
    (cutoff : k = 4 ∨ (k = 6 ∧ half = false)) (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (few : 9 * (reversePartnerVertices paths).card ≤ 7 * n) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 104 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_of_reverse_support_ratio cutoff paths simple allowed hn hp dense long
  have occupied : (activeListVertices paths).card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (activeListVertices paths)
  have copied := splitReverseIntersections_support_le paths
  omega

private theorem original_budget_width_rectangle_of_capacities {n p a b : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (vCapacity : let M := ∑ i, (paths i).length; a*M ≤ b*((4*M/n)*n))
    (pCapacity : let M := ∑ i, (paths i).length; a*M ≤ b*((4*M/p)*p)) :
    let M := ∑ i, (paths i).length
    let D := 4*M/n
    let L := 4*M/p
    let pieces := listRegularizedPaths paths D L
    ∃ A : Finset (ListVertexBlockIndex paths D), A.card ≤ n ∧
      ∃ B : Finset (ListBlockIndex (splitListVertices paths D) L), B.card ≤ p ∧
        4*a*M ≤ 4*a*(∑ i ∈ B, ((pieces i).toFinset ∩ A).card) + 2*b*M := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  let pieces := listRegularizedPaths paths D L
  let raw := fun i => (pieces i).toFinset
  have positive : 0 < M := hn.trans_le dense
  obtain ⟨dPos,_,_⟩ := four_average_width hn dense
  obtain ⟨lPos,_,_⟩ := four_average_width hp long
  obtain ⟨mass,_,_⟩ := regularization_list_mass_caps paths simple D L dPos lPos
  obtain ⟨fullV,fullI,filledV,restV,filledI,restI⟩ :=
    listRegularizedPaths_full_block_profiles paths simple dPos lPos
  have counts (i) : (raw i).card = (pieces i).length :=
    List.toFinset_card_of_nodup (listRegularizedPaths_simple paths simple D L i)
  have total : (∑ i, (raw i).card) = M := (sum_congr rfl fun i _ => counts i).trans mass
  have vRoom : (∑ i, (raw i).card) ≤ D*n :=
    total.trans_le ((by omega : M ≤ 3*M).trans (average_width_times_budget hn dense))
  have iRoom : (∑ i, (raw i).card) ≤ L*p :=
    total.trans_le ((by omega : M ≤ 3*M).trans (average_width_times_budget hp long))
  obtain ⟨A,B,lostV,lostI,vertices,rows,kept,vCharge,iCharge⟩ :=
    trim_width_supports raw fullV fullI dPos lPos (fun v member => (filledV v member).ge)
      (restV.trans (Fintype.card_fin n)).le
      (fun i member => (filledI i member).ge.trans_eq (counts i).symm)
      (restI.trans (Fintype.card_fin p)).le vRoom iRoom
  rw [total] at kept vCharge iCharge
  have oneLoss {q w loss : ℕ} (capacity : a*M ≤ b*(w*q)) (charge : 4*(w*q)*loss ≤ M^2) :
      4*a*loss ≤ b*M := by
    refine Nat.le_of_mul_le_mul_left (c := M) ?_ positive
    calc
      M*(4*a*loss) = 4*(a*M)*loss := by ring
      _ ≤ 4*(b*(w*q))*loss := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ capacity)
      _ = b*(4*(w*q)*loss) := by ring
      _ ≤ b*M^2 := Nat.mul_le_mul_left _ charge
      _ = M*(b*M) := by ring
  have vLoss := oneLoss vCapacity vCharge
  have iLoss := oneLoss pCapacity iCharge
  refine ⟨A,vertices,B,rows,?_⟩
  let R := ∑ i ∈ B, ((pieces i).toFinset ∩ A).card
  change M ≤ R + (lostV+lostI) at kept
  change 4*a*M ≤ 4*a*R + 2*b*M
  have expanded := Nat.mul_le_mul_left (4*a) kept
  rw [Nat.mul_add,Nat.mul_add] at expanded
  exact expanded.trans ((Nat.add_le_add_left (Nat.add_le_add vLoss iLoss) _).trans_eq (by ring))

/-- Before any bridge test or erasure, a rectangle of the original
size budgets keeps at least five sixths of the standard width-block mass. -/
theorem listRegularizedPaths_exists_original_budget_rectangle {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let D := 4*M/n
    let L := 4*M/p
    let pieces := listRegularizedPaths paths D L
    ∃ A : Finset (ListVertexBlockIndex paths D), A.card ≤ n ∧
      ∃ B : Finset (ListBlockIndex (splitListVertices paths D) L), B.card ≤ p ∧
        5*M ≤ 6 * ∑ i ∈ B, ((pieces i).toFinset ∩ A).card := by
  obtain ⟨A,vertices,B,rows,mass⟩ := original_budget_width_rectangle_of_capacities (a := 3) (b := 1)
    paths simple hn hp dense long (by simpa only [one_mul] using average_width_times_budget hn dense)
    (by simpa only [one_mul] using average_width_times_budget hp long)
  exact ⟨A,vertices,B,rows,by omega⟩

/-- With both original averages at least eight, the same rectangle
retains at least twenty-seven thirty-firsts of the original mass. -/
theorem listRegularizedPaths_exists_dense_original_budget_rectangle {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : 8*n ≤ ∑ i, (paths i).length) (long : 8*p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let D := 4*M/n
    let L := 4*M/p
    let pieces := listRegularizedPaths paths D L
    ∃ A : Finset (ListVertexBlockIndex paths D), A.card ≤ n ∧
      ∃ B : Finset (ListBlockIndex (splitListVertices paths D) L), B.card ≤ p ∧
        27*M ≤ 31 * ∑ i ∈ B, ((pieces i).toFinset ∩ A).card := by
  let M := ∑ i, (paths i).length
  have capacity {q : ℕ} (positive : 0 < q) (high : 8*q ≤ M) : 31*M ≤ 8*((4*M/q)*q) := by
    have rounding := four_average_width_product (M := M) positive
    omega
  obtain ⟨A,vertices,B,rows,mass⟩ := original_budget_width_rectangle_of_capacities (a := 31) (b := 8)
    paths simple hn hp (by omega) (by omega) (capacity hn dense) (capacity hp long)
  exact ⟨A,vertices,B,rows,by omega⟩

/-- The two independent quadratic loss bounds rounded down to the
integer incidence counts at the actual split widths. -/
def quadraticWidthTrimCharge (n p M K : ℕ) : ℕ :=
  K^2/(4*((4*M/n)*n)) + K^2/(4*((4*M/p)*p))

/-- If the surviving mass pays both rounded trim bounds and the two
original lower caps, it also pays the requested retention. -/
theorem regularization_list_frozen_after_quadratic_width_trim_of_charge {V I : Type*}
    [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I] {half : Bool} {k n p M retention : ℕ}
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k (listRegularizedPaths paths (4*M/n) (4*M/p)))
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M)
    (vertices : Fintype.card V≤n) (rows : Fintype.card I≤p) (upper : ∑ i, (paths i).length≤M)
    (enough : let K := ∑ i, (paths i).length
      (retention+2)*M+2*retention*quadraticWidthTrimCharge n p M K≤2*retention*K) :
    ∃ n'≤n, ∃ p'≤p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_after_quadratic_width_trim_of_loss paths simple allowed hn hp dense long
    vertices rows upper
  intro K R lostV lostI kept chargedV chargedI
  have chargePositive {q : ℕ} (positive : 0<q) (fit : q≤M) : 0<4*((4*M/q)*q) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (four_average_width positive fit).1 positive)
  have floorV : lostV≤K^2/(4*((4*M/n)*n)) :=
    (Nat.le_div_iff_mul_le (chargePositive hn dense)).2 (by simpa only [Nat.mul_comm lostV] using chargedV)
  have floorI : lostI≤K^2/(4*((4*M/p)*p)) :=
    (Nat.le_div_iff_mul_le (chargePositive hp long)).2 (by simpa only [Nat.mul_comm lostI] using chargedI)
  have charged : K≤R+quadraticWidthTrimCharge n p M K :=
    kept.trans (Nat.add_le_add_left (Nat.add_le_add floorV floorI) R)
  have scaled := Nat.mul_le_mul_left (2*retention) charged
  rw [Nat.mul_add] at scaled
  exact Nat.le_of_add_le_add_right (enough.trans scaled)

/-- The original-budget rectangle preserves all but the two integral
trim charges at the supplied starting mass and rounded widths. -/
theorem listRegularizedPaths_exists_rectangle_of_quadratic_width_charge {V I : Type*}
    [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I] {n p M : ℕ}
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M)
    (vertices : Fintype.card V≤n) (rows : Fintype.card I≤p) (upper : ∑ i, (paths i).length≤M) :
    let K := ∑ i, (paths i).length
    let D := 4*M/n
    let L := 4*M/p
    let pieces := listRegularizedPaths paths D L
    ∃ A : Finset (ListVertexBlockIndex paths D), A.card≤n ∧
      ∃ B : Finset (ListBlockIndex (splitListVertices paths D) L), B.card≤p ∧
        K≤(∑ i ∈ B, ((pieces i).toFinset ∩ A).card)+quadraticWidthTrimCharge n p M K := by
  let K := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  let pieces := listRegularizedPaths paths D L
  let marks := fun i => (pieces i).toFinset
  have dPos : 0<D := (four_average_width hn dense).1
  have lPos : 0<L := (four_average_width hp long).1
  obtain ⟨mass,_,_⟩ := regularization_list_mass_caps paths simple D L dPos lPos
  obtain ⟨fullV,fullI,filledV,restV,filledI,restI⟩ := listRegularizedPaths_full_block_profiles paths simple dPos lPos
  have counts (i) : (marks i).card=(pieces i).length :=
    List.toFinset_card_of_nodup (listRegularizedPaths_simple paths simple D L i)
  have total : (∑ i, (marks i).card)=K := (sum_congr rfl fun i _ => counts i).trans mass
  have roomV : (∑ i, (marks i).card)≤D*n :=
    total.trans_le (upper.trans ((by omega : M≤3*M).trans (average_width_times_budget hn dense)))
  have roomI : (∑ i, (marks i).card)≤L*p :=
    total.trans_le (upper.trans ((by omega : M≤3*M).trans (average_width_times_budget hp long)))
  obtain ⟨A,B,lostV,lostI,vFit,pFit,cropped,chargeV,chargeI⟩ := trim_width_supports
    marks fullV fullI dPos lPos (fun v on => (filledV v on).ge) (restV.le.trans vertices)
    (fun i on => (filledI i on).ge.trans_eq (counts i).symm) (restI.le.trans rows) roomV roomI
  rw [total] at cropped chargeV chargeI
  have floorV : lostV≤K^2/(4*(D*n)) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.mul_pos dPos hn))).2
      (by simpa only [Nat.mul_comm lostV] using chargeV)
  have floorI : lostI≤K^2/(4*(L*p)) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.mul_pos lPos hp))).2
      (by simpa only [Nat.mul_comm lostI] using chargeI)
  exact ⟨A,vFit,B,pFit,cropped.trans (Nat.add_le_add_left (Nat.add_le_add floorV floorI) _)⟩

end OnlineReachabilityPreservers
