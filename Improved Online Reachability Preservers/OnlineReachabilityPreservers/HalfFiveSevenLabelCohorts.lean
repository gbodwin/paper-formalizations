import OnlineReachabilityPreservers.HalfFiveFittedRowRepair
import OnlineReachabilityPreservers.HalfFivePackedRowCohorts
import OnlineReachabilityPreservers.HalfFiveThresholdOverlapClipping

/-! Near-full path pieces for seven-label opposite overlaps. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

private theorem seven_label_path_margin {x u y a : ℝ}
    (lo : 1 / 72 ≤ x) (hi : x ≤ 1 / 8) (upper : u ≤ 1) (sum : y + a = u)
    (repair : 256 + 127 * x ≤ 480 * u) (paid : (16 - 28 * x) * a ≤ u ^ 2) :
    14 / 27 ≤ y := by
  let k := (256 + 127 * x) / 480
  let c := 16 - 28 * x
  have lower : k ≤ u := by dsimp [k]; linarith
  have cpos : 0 < c := by dsimp [c]; linarith
  have positive : 0 ≤ c - u - k := by dsimp [c, k]; linarith
  have comparison := mul_nonneg (sub_nonneg.mpr lower) positive
  have interval := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  have endpoint : c * (14 / 27) ≤ c * k - k ^ 2 := by
    dsimp [c, k]
    nlinarith only [lo, hi, interval]
  have kept : c * u = c * y + c * a := by rw [← sum]; ring
  have enough : c * (14 / 27) ≤ c * y := by
    change c * a ≤ u ^ 2 at paid
    nlinarith only [comparison, endpoint, kept, paid]
  exact le_of_mul_le_mul_left enough cpos

private theorem seven_label_path_fit {p M K R loss cap : ℕ} (pos : 0 < M)
    (density : 8 * p ≤ M) (bounded : M ≤ 72 * p)
    (upper : K ≤ M) (split : R + loss = K) (repair : 256 * M + 127 * p ≤ 480 * K)
    (capacity : 16 * M ≤ 4 * (cap * p) + 28 * p)
    (paid : 4 * (cap * p) * loss ≤ K ^ 2) :
    14 * M ≤ 27 * R := by
  have mPos : 0 < (M : ℝ) := Nat.cast_pos.mpr pos
  have mSquare : 0 < (M : ℝ)^2 := by positivity
  have minRatio : (1 / 72 : ℝ) ≤ (p : ℝ) / M := by
    have cast : (M : ℝ) ≤ 72 * (p : ℝ) := by exact_mod_cast bounded
    exact (le_div_iff₀ mPos).mpr (by linarith)
  have maxRatio : (p : ℝ) / M ≤ 1 / 8 := by
    have cast : 8 * (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast density
    exact (div_le_iff₀ mPos).mpr (by linarith)
  have kUpper : (K : ℝ) / M ≤ 1 := (div_le_one mPos).mpr (by exact_mod_cast upper)
  have kSplit : (R : ℝ) / M + (loss : ℝ) / M = (K : ℝ) / M := by
    rw [← add_div]
    congr 1
    exact_mod_cast split
  have kLower : (256 : ℝ) + 127 * ((p : ℝ) / M) ≤ 480 * ((K : ℝ) / M) := by
    have cast : (256 : ℝ) * M + 127 * (p : ℝ) ≤ 480 * (K : ℝ) := by exact_mod_cast repair
    have normalized := (div_le_div_iff_of_pos_right mPos).mpr cast
    convert normalized using 1 <;> field_simp [mPos.ne']
  have castCap : (16 : ℝ) * M ≤ 4 * ((cap : ℝ) * p) + 28 * (p : ℝ) := by exact_mod_cast capacity
  have castPaid : (4 : ℝ) * ((cap : ℝ) * p) * (loss : ℝ) ≤ (K : ℝ)^2 := by exact_mod_cast paid
  have lossNonneg : 0 ≤ (loss : ℝ) := by positivity
  have pay : ((16 : ℝ) * M - 28 * (p : ℝ)) * (loss : ℝ) ≤ (K : ℝ)^2 := by
    exact (mul_le_mul_of_nonneg_right (by linarith : (16 : ℝ) * M - 28 * p ≤ 4 * ((cap : ℝ) * p))
      lossNonneg).trans castPaid
  have normalizedPaid : (16 - 28 * ((p : ℝ) / M)) * ((loss : ℝ) / M) ≤ ((K : ℝ) / M)^2 := by
    have normalized := (div_le_div_iff_of_pos_right mSquare).mpr pay
    convert normalized using 1 <;> field_simp [mPos.ne']
  have retained := seven_label_path_margin minRatio maxRatio kUpper kSplit kLower normalizedPaid
  have enough := (le_div_iff₀ mPos).mp retained
  exact_mod_cast (show (14 : ℝ) * M ≤ 27 * (R : ℝ) by linarith)

private theorem regularization_list_frozen_half_five_of_seven_label_path_margin {n p M : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8 * n ≤ M) (long : 8 * p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M)
    (margin : ∀ R loss cap : ℕ, R + loss = ∑ i, (rows i).length →
      16 * M ≤ 4 * (cap * p) + 28 * p → 4 * (cap * p) * loss ≤ (∑ i, (rows i).length) ^ 2 →
      14 * M ≤ 27 * R)
    (bounded : ∀ ⦃i j x⦄, OppositeAtVertex rows x i j →
      ((rows i).toFinset ∩ (rows j).toFinset).card ≤ 7) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let L := 4 * M / p
  let threshold := L - 7 + 1
  have wide : 7 ≤ L := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  obtain ⟨sizes, pieces, pieceSimple, pieceFree, pieceUnique, width, piecesMass, remainder⟩ :=
    split_half_five_of_bounded_partner_cohorts rows simple free unique (by decide) wide
      (fun {_ _ _} h => bounded h)
  let J := Σₗ i : Fin p, Fin (sizes i)
  let full : Finset J := univ.filter fun i => threshold ≤ (pieces i).length
  have rest : (univ \ full).card ≤ p := by
    have same : univ \ full = univ.filter fun i => (pieces i).length < threshold := by
      ext i
      simp [full]
    rwa [same]
  have capacity : 16 * M ≤ 4 * (threshold * p) + 28 * p := by
    have rounded := four_average_width_product hp (M := M)
    change 4 * M < L * p + p at rounded
    have widths : L + 1 = threshold + 7 := by dsimp only [threshold]; omega
    have shift : L * p + p = threshold * p + 7 * p := by
      calc
        _ = (L + 1) * p := by ring
        _ = _ := by rw [widths, Nat.add_mul]
    omega
  have piecesUpper : (∑ i : J, (pieces i).length) ≤ M := piecesMass.trans_le upper
  obtain ⟨kept, fits, trimmed⟩ := trim_full_weight_blocks_quadratic_of_lower_bound
    (fun i : J => (pieces i).length) full (show 0 < threshold by dsimp only [threshold]; omega)
    (fun i on => (mem_filter.mp on).2) rest (piecesUpper.trans (by omega))
  let selected (i : kept) := pieces i.val
  have selectedFree : HalfBridgeFree (Before selected) 5 := by
    intro k limit b earlier
    exact pieceFree limit (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ h => h)) earlier
  have selectedUnique : UniqueOppositePartnersAtVertices selected := by
    intro x i j k first second
    exact Subtype.ext (pieceUnique first second)
  have selectedMass : (∑ i, (selected i).length) + (∑ i ∈ univ \ kept, (pieces i).length) =
      ∑ i, (rows i).length := by
    change (∑ i : kept, (pieces i.val).length) + (∑ i ∈ univ \ kept, (pieces i).length) = _
    rw [← Finset.sum_subtype kept (fun _ => Iff.rfl) (fun i => (pieces i).length), ← piecesMass]
    exact (add_comm _ _).trans (sum_sdiff (subset_univ kept))
  rw [piecesMass] at trimmed
  have enough := margin _ _ _ selectedMass capacity trimmed
  exact regularization_list_frozen_half_five_of_packed_vertices_and_fitted_rows selected
    (fun i => pieceSimple i.val) selectedFree selectedUnique hn hp dense (by omega)
    (fun i => width i.val) (by simpa only [Fintype.card_coe] using fits) enough (by omega)

/-- Use the near-full path profile before trimming the degree copies. -/
theorem regularization_list_frozen_half_five_of_seven_label_cohort_margin {n p M : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8 * n ≤ M) (long : 8 * p ≤ M) (widthAverage : M ≤ 72 * p)
    (mass : 16 * M + 8 * p ≤ 30 * (∑ i, (rows i).length)) (upper : (∑ i, (rows i).length) ≤ M)
    (bounded : ∀ ⦃i j x⦄, OppositeAtVertex rows x i j →
      ((rows i).toFinset ∩ (rows j).toFinset).card ≤ 7) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  exact regularization_list_frozen_half_five_of_seven_label_path_margin rows simple free unique hn hp dense
    long upper (fun _ _ _ split cap paid =>
      seven_label_path_fit (show 0 < M by omega) long widthAverage upper split (by omega) cap paid) bounded

/-- For nonempty input with original mean row length at most 72, the
nonempty-row repair credit suffices for seven-label opposite overlaps. -/
theorem regularization_list_frozen_half_five_of_opposite_overlaps_le_seven_of_width {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (nonempty : ∀ i, rows i ≠ [])
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (widthAverage : (∑ i, (rows i).length) ≤ 72 * p)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 7) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  have long : p ≤ M := by
    calc
      p = ∑ _ : Fin p, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => List.length_pos_iff.mpr (nonempty i)
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v, vFit, q, qFit, clean, simple, allowed, retained, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, simple, fun _ ok bridge _ => (allowed ok).false bridge,
      by omega, upper, caps⟩
  · have nRoom : 8 * n ≤ M := (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
    have pRoom : 8 * p ≤ M := (Nat.mul_le_mul_left _ (le_max_right n p)).trans (le_of_lt (not_le.mp low))
    have three : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
    obtain ⟨kept, sub, unique, retained⟩ := exists_partner_repair_of_bounded_opposite_pairs_with_nonempty_credit
      rows simple three 6 bounded
    have mass : 16 * M + 8 * p ≤ 30 * (∑ i, (kept i).length) := by
      simpa [M, nonempty] using retained
    exact regularization_list_frozen_half_five_of_seven_label_cohort_margin kept
      (fun i => (sub i).nodup (simple i)) (localOrderAdmissible_of_sublist (half := true) simple sub free)
      unique hn hp nRoom pRoom widthAverage mass (sum_le_sum fun i _ => (sub i).length_le)
      (boundedOppositeOverlap_of_sublist simple sub bounded)

/-- Seven-label opposite overlaps with bounded original mean row length,
under the distinct nonempty convention. -/
theorem regularization_literal_frozen_half_five_of_opposite_overlaps_le_seven_of_width {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (widthAverage : (∑ i, (rows i).length) ≤ 72 * p)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 7) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun _ => regularization_list_frozen_half_five_of_opposite_overlaps_le_seven_of_width rows
        (fun i => (valid i).2) (fun i => (valid i).1) free hn hp dense widthAverage bounded)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

private theorem seven_label_long_mean_path_fit {p M K R loss cap : ℕ} (pos : 0 < M)
    (long : 72 * p ≤ M) (upper : K ≤ M) (split : R + loss = K)
    (repair : 447 * M ≤ 832 * K) (capacity : 16 * M ≤ 4 * (cap * p) + 28 * p)
    (paid : 4 * (cap * p) * loss ≤ K ^ 2) :
    14 * M ≤ 27 * R := by
  have denominator : 281 * M ≤ 18 * (4 * (cap * p)) := by omega
  have bound := (Nat.mul_le_mul_right loss denominator).trans
    (show 18 * (4 * (cap * p)) * loss ≤ 18 * K ^ 2 by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 18 paid)
  have posR : 0 < (M : ℝ) := Nat.cast_pos.mpr pos
  have lo : (447 : ℝ) * M ≤ 832 * (K : ℝ) := by exact_mod_cast repair
  have hi : (K : ℝ) ≤ M := by exact_mod_cast upper
  have charge : (281 : ℝ) * M * loss ≤ 18 * (K : ℝ)^2 := by exact_mod_cast bound
  have partition : (R : ℝ) + loss = K := by exact_mod_cast split
  have nonnegative : 0 ≤ 225746 * (M : ℝ) - 14976 * (K : ℝ) := by linarith
  have comparison := mul_nonneg (sub_nonneg.mpr lo) nonnegative
  have sum : (281 : ℝ) * M * K = 281 * M * R + 281 * M * loss := by rw [← partition]; ring
  have enough : (281 * (M : ℝ)) * ((14 / 27 : ℝ) * M) ≤ (281 * (M : ℝ)) * R := by
    nlinarith only [charge, comparison, sum, sq_nonneg (M : ℝ)]
  have fitted := le_of_mul_le_mul_left enough (show 0 < 281 * (M : ℝ) by positivity)
  exact_mod_cast (show (14 : ℝ) * M ≤ 27 * (R : ℝ) by linarith)

private theorem regularization_list_frozen_half_five_of_seven_label_long_mean_margin {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (longMean : 72 * p ≤ ∑ i, (rows i).length)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 7)
    (repair : ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ 447 * (∑ i, (rows i).length) ≤ 832 * (∑ i, (kept i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  have long : p ≤ M := by omega
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v, vFit, q, qFit, clean, simple, allowed, retained, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, simple, fun _ ok bridge _ => (allowed ok).false bridge,
      by omega, upper, caps⟩
  · have nRoom : 8 * n ≤ M := (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
    obtain ⟨kept, sub, unique, mass⟩ := repair
    have upper : (∑ i, (kept i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
    exact regularization_list_frozen_half_five_of_seven_label_path_margin kept
      (fun i => (sub i).nodup (simple i)) (localOrderAdmissible_of_sublist (half := true) simple sub free)
      unique hn hp nRoom (by omega) upper
      (fun _ _ _ split cap paid =>
        seven_label_long_mean_path_fit (show 0 < M by omega) longMean upper split mass cap paid)
      (boundedOppositeOverlap_of_sublist simple sub bounded)

/-- At long original mean row length, a seven-thirteenths partner repair
suffices under the seven-label overlap bound. -/
theorem regularization_list_frozen_half_five_of_seven_label_long_mean_repair {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (longMean : 72 * p ≤ ∑ i, (rows i).length)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 7)
    (repair : ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ 7 * (∑ i, (rows i).length) ≤ 13 * (∑ i, (kept i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨kept, sub, unique, mass⟩ := repair
  exact regularization_list_frozen_half_five_of_seven_label_long_mean_margin rows simple free hn hp
    dense longMean bounded ⟨kept, sub, unique, by omega⟩

/-- When every opposite pair shares at most seven labels, the overlap
above six counts exactly the pairs sharing seven labels. -/
theorem oppositePairOverlapTail_six_eq_seven_count {n p : ℕ} (rows : Fin p → List (Fin n))
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 7) :
    oppositePairOverlapTail rows 6 = ((orderedOppositePairs rows).filter fun a =>
      ((rows a.1).toFinset ∩ (rows a.2).toFinset).card = 7).card := by
  classical
  rw [oppositePairOverlapTail, card_filter]
  apply sum_congr rfl
  intro a on
  have fit := bounded a on
  change ((rows a.1).toFinset ∩ (rows a.2).toFinset).card - 6 = _
  split <;> omega

/-- Few seven-label opposite pairs suffice to regularize at the original
averages, with no upper bound on the mean row length. -/
theorem regularization_list_frozen_half_five_of_sparse_seven_label_overlaps {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (nonempty : ∀ i, rows i ≠ [])
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 7)
    (tail : 32 * oppositePairOverlapTail rows 6 ≤ (∑ i, (rows i).length) + 224 * p) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  rcases le_or_gt (∑ i, (rows i).length) (72 * p) with short | long
  · exact regularization_list_frozen_half_five_of_opposite_overlaps_le_seven_of_width rows simple
      nonempty free hn hp dense short bounded
  · apply regularization_list_frozen_half_five_of_seven_label_long_mean_margin rows simple free hn hp dense long.le bounded
    have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
    obtain ⟨kept, sub, unique, paid⟩ :=
      exists_partner_repair_of_overlap_tail_with_nonempty_credit rows simple freeThree 5
    have bound : 14 * (∑ i, (rows i).length) + 7 * p ≤
        26 * (∑ i, (kept i).length) + oppositePairOverlapTail rows 6 := by
      simpa [nonempty] using paid
    exact ⟨kept, sub, unique, by omega⟩

/-- The sparse seven-label overlap criterion with distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_sparse_seven_label_overlaps {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 7)
    (tail : 32 * oppositePairOverlapTail rows 6 ≤ (∑ i, (rows i).length) + 224 * p) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun _ => regularization_list_frozen_half_five_of_sparse_seven_label_overlaps rows
        (fun i => (valid i).2) (fun i => (valid i).1) free hn hp dense bounded tail)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

/-- A small initial overlap excess above seven allows clipping unbounded
opposite pairs while keeping all four caps at the original averages. -/
theorem regularization_list_frozen_half_five_of_seven_label_tail_clipping {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (nonempty : ∀ i, rows i ≠ [])
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length)
    (shortCredit : (∑ i, (rows i).length) ≤ 72 * p → 256 * oppositePairOverlapTail rows 7 ≤ p)
    (longCredit : 72 * p < (∑ i, (rows i).length) →
      32 * oppositePairOverlapTail rows 6 + 416 * oppositePairOverlapTail rows 7 ≤
        (∑ i, (rows i).length) + 224 * p) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  have along : p ≤ M := by
    calc
      p = ∑ _ : Fin p, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => List.length_pos_iff.mpr (nonempty i)
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v, vFit, q, qFit, clean, simple, allowed, retained, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense along low
    exact ⟨v, vFit, q, qFit, clean, simple, fun _ ok bridge _ => (allowed ok).false bridge,
      by omega, upper, caps⟩
  · have nRoom : 8*n ≤ M := (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
    have pRoom : 8*p ≤ M := (Nat.mul_le_mul_left _ (le_max_right n p)).trans (le_of_lt (not_le.mp low))
    have freeTwo : HalfBridgeFree (Before rows) 2 := fun _ h => free (h.trans (by decide))
    obtain ⟨clipped, sub, stillNonempty, fit, cost⟩ :=
      exists_sublists_capping_opposite_overlaps rows simple freeTwo (show 0 < 7 by decide)
    have clipSimple (i : Fin p) : (clipped i).Nodup := (sub i).nodup (simple i)
    have clipFree : HalfBridgeFree (Before clipped) 5 :=
      localOrderAdmissible_of_sublist (half := true) simple sub free
    have clipThree : HalfBridgeFree (Before clipped) 3 := fun _ h => clipFree (h.trans (by decide))
    have clipNonempty (i : Fin p) : clipped i ≠ [] := stillNonempty i (nonempty i)
    have clippedUpper : (∑ i, (clipped i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
    have pack (kept : Fin p → List (Fin n)) (keptSub : ∀ i, (kept i).Sublist (clipped i))
        (unique : UniqueOppositePartnersAtVertices kept)
        (margin : ∀ R loss cap : ℕ, R + loss = ∑ i, (kept i).length →
          16 * M ≤ 4 * (cap * p) + 28 * p → 4 * (cap * p) * loss ≤ (∑ i, (kept i).length)^2 → 14 * M ≤ 27 * R) :
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
          M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
          frozenListCaps n p M clean :=
      regularization_list_frozen_half_five_of_seven_label_path_margin kept
        (fun i => (keptSub i).nodup (clipSimple i))
        (localOrderAdmissible_of_sublist (half := true) clipSimple keptSub clipFree) unique hn hp nRoom pRoom
        ((sum_le_sum fun i _ => (keptSub i).length_le).trans clippedUpper) margin
        (boundedOppositeOverlap_of_sublist clipSimple keptSub fit)
    rcases le_or_gt M (72 * p) with short | long
    · obtain ⟨kept, keptSub, unique, mass⟩ :=
        exists_partner_repair_of_bounded_opposite_pairs_with_nonempty_credit clipped clipSimple clipThree 6 fit
      have widthPay : 16 * (∑ i, (clipped i).length) + 8 * p ≤ 30 * (∑ i, (kept i).length) := by
        simpa [clipNonempty] using mass
      have clipPay : 256 * oppositePairOverlapTail rows 7 ≤ p := shortCredit short
      have keptMass : 256 * M + 127 * p ≤ 480 * (∑ i, (kept i).length) := by omega
      exact pack kept keptSub unique (fun _ _ _ split capacity paid =>
        seven_label_path_fit (by omega) pRoom short
          ((sum_le_sum fun i _ => (keptSub i).length_le).trans clippedUpper)
          split keptMass capacity paid)
    · obtain ⟨kept, keptSub, unique, mass⟩ :=
        exists_partner_repair_of_overlap_tail_with_nonempty_credit clipped clipSimple clipThree 5
      have tailPay : oppositePairOverlapTail clipped 6 + oppositePairOverlapTail rows 7 ≤
          oppositePairOverlapTail rows 6 :=
        oppositePairOverlapTail_add_overflow_le_initial rows clipped simple sub (by decide) fit
      have repairPay : 14 * (∑ i, (clipped i).length) + 7 * p ≤
          26 * (∑ i, (kept i).length) + oppositePairOverlapTail clipped 6 := by
        simpa [clipNonempty] using mass
      have clipPay := longCredit long
      have keptMass : 447 * M ≤ 832 * (∑ i, (kept i).length) := by omega
      exact pack kept keptSub unique (fun _ _ _ split capacity paid =>
        seven_label_long_mean_path_fit (by omega) long.le
          ((sum_le_sum fun i _ => (keptSub i).length_le).trans clippedUpper)
          split keptMass capacity paid)

/-- The threshold clipping criterion for distinct nonempty path systems. -/
theorem regularization_literal_frozen_half_five_of_seven_label_tail_clipping {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (shortCredit : (∑ i, (rows i).length) ≤ 72 * p → 256 * oppositePairOverlapTail rows 7 ≤ p)
    (longCredit : 72 * p < (∑ i, (rows i).length) →
      32 * oppositePairOverlapTail rows 6 + 416 * oppositePairOverlapTail rows 7 ≤
        (∑ i, (rows i).length) + 224 * p) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun _ => regularization_list_frozen_half_five_of_seven_label_tail_clipping rows
        (fun i => (valid i).2) (fun i => (valid i).1) free hn hp dense shortCredit longCredit)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
