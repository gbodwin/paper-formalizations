import OnlineReachabilityPreservers.ActiveRemainderTrim
import OnlineReachabilityPreservers.HalfFiveFittedRowRepair
import OnlineReachabilityPreservers.HalfFivePackedRowCohorts
import OnlineReachabilityPreservers.HalfFiveSevenLabelBlockRepair

/-! Use only the path trim when degrees fit the original cap. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

private theorem degree_count_le_of_sublist {n p : ℕ} {rows kept : Fin p → List (Fin n)}
    (sub : ∀ i, (kept i).Sublist (rows i)) (v : Fin n) :
    (occurrences (fun i => (kept i).toFinset) v).card ≤
      (occurrences (fun i => (rows i).toFinset) v).card := by
  apply card_le_card
  intro i on
  have member := (mem_occurrences (marks := fun j => (kept j).toFinset)).mp on
  exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp member)))

private theorem near_full_path_only_margin {M K R a : ℕ} (pos : 0 < M)
    (lower : 12 * M ≤ 23 * K) (upper : K ≤ M) (split : R + a = K)
    (path : 13 * M * a ≤ K ^ 2) :
    2002 * M ≤ 4000 * R := by
  have lo : 12 * (M : ℝ) ≤ 23 * (K : ℝ) := by exact_mod_cast lower
  have hi : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast upper
  have paid : 13 * (M : ℝ) * (a : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast path
  have kept : (R : ℝ) + (a : ℝ) = (K : ℝ) := by exact_mod_cast split
  have comparison := mul_nonneg (sub_nonneg.mpr lo)
    (show 0 ≤ 287 * (M : ℝ) - 23 * (K : ℝ) by
      linarith only [hi, Nat.cast_nonneg (α := ℝ) M])
  have identity : 13 * (M : ℝ) * (K : ℝ) =
      13 * (M : ℝ) * (R : ℝ) + 13 * (M : ℝ) * (a : ℝ) := by
    rw [← kept]
    ring
  have margin : (13 * (M : ℝ)) * ((2002 / 4000 : ℝ) * (M : ℝ)) ≤
      (13 * (M : ℝ)) * (R : ℝ) := by
    nlinarith only [comparison, paid, identity, sq_nonneg (M : ℝ)]
  have cancelled := le_of_mul_le_mul_left margin (show 0 < 13 * (M : ℝ) by positivity)
  exact_mod_cast (show (2002 : ℝ) * (M : ℝ) ≤ 4000 * (R : ℝ) by linarith only [cancelled])

private theorem regularization_list_frozen_half_five_of_capped_degrees_and_active_row_profile
    {n p M threshold active : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
    (pieces : I → List (Fin n)) (pieceSimple : ∀ i, (pieces i).Nodup)
    (pieceFree : HalfBridgeFree (Before pieces) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (width : ∀ i, (pieces i).length ≤ 4 * M / p)
    (degreeCap : ∀ v, (occurrences (fun i => (pieces i).toFinset) v).card ≤ 4 * M / n)
    (piecesUpper : (∑ i, (pieces i).length) ≤ M)
    (full : Finset I) (thresholdPositive : 0 < threshold)
    (filled : ∀ i ∈ full, threshold ≤ (pieces i).length) (rest : (univ \ full).card ≤ active) (activeFit : active ≤ p)
    (pathRoom : (∑ i, (pieces i).length) ≤ threshold * p)
    (margin : ∀ R loss : ℕ, R + loss = ∑ i, (pieces i).length →
      4 * threshold * p ^ 2 * loss ≤ active * (∑ i, (pieces i).length) ^ 2 → 2002 * M ≤ 4000 * R) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  obtain ⟨kept, fits, _, trimmed⟩ := trim_full_weight_blocks_quadratic_of_active_remainders
    (fun i => (pieces i).length) full thresholdPositive activeFit filled rest pathRoom
  let selected (i : kept) := pieces i.val
  have selectedFree : HalfBridgeFree (Before selected) 5 := by
    intro k limit b earlier
    exact pieceFree limit (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ h => h)) earlier
  have selectedDegree (v : Fin n) : (occurrences (fun i => (selected i).toFinset) v).card ≤ 4 * M / n := by
    have sub : (occurrences (fun i => (selected i).toFinset) v).card ≤
        (occurrences (fun i => (pieces i).toFinset) v).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro i on
      exact (mem_occurrences (marks := fun j => (pieces j).toFinset)).mpr
        ((mem_occurrences (marks := fun j => (selected j).toFinset)).mp on)
    exact sub.trans (degreeCap v)
  have selectedMass : (∑ i, (selected i).length) + (∑ i ∈ univ \ kept, (pieces i).length) =
      ∑ i, (pieces i).length := by
    change (∑ i : kept, (pieces i.val).length) + (∑ i ∈ univ \ kept, (pieces i).length) = _
    rw [← Finset.sum_subtype kept (fun _ => Iff.rfl) (fun i => (pieces i).length)]
    exact (add_comm _ _).trans (sum_sdiff (subset_univ kept))
  have enough := margin _ _ selectedMass trimmed
  apply regularization_list_frozen_after_caps_with_ratios_of_mass (half := true) (k := 5)
    (retention := 2000) (vNum := 1) (vDen := 1) (pNum := 1) (pDen := 1)
    selected (fun i => pieceSimple i.val) selectedFree hn hp dense long
    (by decide) (by decide) (by decide) (by decide) (by simp)
    (by simpa only [one_mul, Fintype.card_coe] using fits) (fun i => width i.val) selectedDegree
    (by omega)
  simpa only [one_mul] using enough

private theorem regularization_list_frozen_half_five_of_capped_degrees_and_row_profile
    {n p M threshold : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
    (pieces : I → List (Fin n)) (pieceSimple : ∀ i, (pieces i).Nodup)
    (pieceFree : HalfBridgeFree (Before pieces) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (width : ∀ i, (pieces i).length ≤ 4 * M / p)
    (degreeCap : ∀ v, (occurrences (fun i => (pieces i).toFinset) v).card ≤ 4 * M / n)
    (piecesUpper : (∑ i, (pieces i).length) ≤ M)
    (full : Finset I) (thresholdPositive : 0 < threshold)
    (filled : ∀ i ∈ full, threshold ≤ (pieces i).length) (rest : (univ \ full).card ≤ p)
    (pathRoom : (∑ i, (pieces i).length) ≤ threshold * p)
    (margin : ∀ R loss : ℕ, R + loss = ∑ i, (pieces i).length →
      4 * (threshold * p) * loss ≤ (∑ i, (pieces i).length) ^ 2 → 2002 * M ≤ 4000 * R) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  exact regularization_list_frozen_half_five_of_capped_degrees_and_active_row_profile
    pieces pieceSimple pieceFree hn hp dense long width degreeCap piecesUpper full thresholdPositive
    filled rest (le_refl p) pathRoom (fun R loss split paid =>
      margin R loss split (Nat.le_of_mul_le_mul_left (by convert paid using 1; ring) hp))

private theorem regularization_list_frozen_half_five_of_capped_bounded_active_partner_profile {n p r M w : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M) (positive : 0 < w) (rowCount : r ≤ p)
    (cohortBudget : 4 * (w * p) ≤ 12 * M)
    (upper : (∑ i, (rows i).length) ≤ M)
    (margin : ∀ R loss cap : ℕ, R + loss = ∑ i, (rows i).length →
      16 * M ≤ 4 * (cap * p) + 4 * (w * p) →
      4 * cap * p ^ 2 * loss ≤ r * (∑ i, (rows i).length) ^ 2 → 2002 * M ≤ 4000 * R)
    (degreeCap : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4 * M / n)
    (bounded : ∀ ⦃i j x⦄, OppositeAtVertex rows x i j →
      ((rows i).toFinset ∩ (rows j).toFinset).card ≤ w) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let L := 4 * M / p
  let threshold := L - w + 1
  have wide : w ≤ L := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  obtain ⟨sizes, pieces, pieceSimple, pieceFree, _, width, piecesMass, degreeEq, remainder⟩ :=
    split_half_five_of_bounded_partner_cohorts_with_degrees rows simple free unique positive wide
      (fun {_ _ _} h => bounded h)
  let J := Σₗ i : Fin r, Fin (sizes i)
  let full : Finset J := univ.filter fun i => threshold ≤ (pieces i).length
  have rest : (univ \ full).card ≤ r := by
    have same : univ \ full = univ.filter fun i => (pieces i).length < threshold := by
      ext i
      simp [full]
    rwa [same]
  have capacity : 16 * M ≤ 4 * (threshold * p) + 4 * (w * p) := by
    have rounded := four_average_width_product hp (M := M)
    change 4 * M < L * p + p at rounded
    have widths : L + 1 = threshold + w := by dsimp only [threshold]; omega
    have shift : L * p + p = threshold * p + w * p := by
      calc
        _ = (L + 1) * p := by ring
        _ = _ := by rw [widths, Nat.add_mul]
    omega
  have piecesUpper : (∑ i : J, (pieces i).length) ≤ M := piecesMass.trans_le upper
  refine regularization_list_frozen_half_five_of_capped_degrees_and_active_row_profile
    pieces pieceSimple pieceFree hn hp dense long width
    (fun v => (degreeEq v).trans_le (degreeCap v)) piecesUpper full
    (show 0 < threshold by dsimp only [threshold]; omega) (fun i on => (mem_filter.mp on).2)
    rest rowCount (piecesUpper.trans (by omega)) ?_
  intro R loss split trimmed
  rw [piecesMass] at split trimmed
  exact margin _ _ _ split capacity trimmed

private theorem regularization_list_frozen_half_five_of_capped_bounded_partner_profile {n p M w : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M) (positive : 0 < w)
    (cohortBudget : 4 * (w * p) ≤ 12 * M)
    (upper : (∑ i, (rows i).length) ≤ M)
    (margin : ∀ R loss cap : ℕ, R + loss = ∑ i, (rows i).length →
      16 * M ≤ 4 * (cap * p) + 4 * (w * p) →
      4 * (cap * p) * loss ≤ (∑ i, (rows i).length) ^ 2 → 2002 * M ≤ 4000 * R)
    (degreeCap : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4 * M / n)
    (bounded : ∀ ⦃i j x⦄, OppositeAtVertex rows x i j →
      ((rows i).toFinset ∩ (rows j).toFinset).card ≤ w) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact regularization_list_frozen_half_five_of_capped_bounded_active_partner_profile
    rows simple free unique hn hp dense long positive (le_refl p) cohortBudget upper
    (fun R loss cap split capacity paid =>
      margin R loss cap split capacity (Nat.le_of_mul_le_mul_left (by convert paid using 1; ring) hp))
    degreeCap bounded

/-- Preserve every original vertex degree under aligned path splitting,
then pay only for trimming the paths. -/
theorem regularization_list_frozen_half_five_of_packed_rows_and_capped_degrees {n p M w : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M) (positive : 0 < w)
    (cohortBudget : 4 * (w * p) ≤ 3 * M)
    (lower : 12 * M ≤ 23 * (∑ i, (rows i).length)) (upper : (∑ i, (rows i).length) ≤ M)
    (degreeCap : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4 * M / n)
    (bounded : ∀ ⦃i j x⦄, OppositeAtVertex rows x i j →
      ((rows i).toFinset ∩ (rows j).toFinset).card ≤ w) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact regularization_list_frozen_half_five_of_capped_bounded_partner_profile
    rows simple free unique hn hp dense long positive (by omega) upper
    (fun _ loss _ split capacity paid =>
      near_full_path_only_margin (hn.trans_le dense) lower upper split
        ((Nat.mul_le_mul_right loss (show 13 * M ≤ _ by omega)).trans paid)) degreeCap bounded

/-- For degree-capped input, the twelve twenty-thirds repair fits both
budgets if the opposite overlap bound is at most three fourths of the
original mean row length. -/
theorem regularization_list_frozen_half_five_of_capped_degrees {n p w : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (positive : 0 < w) (cohortBudget : 4 * (w * p) ≤ 3 * (∑ i, (rows i).length))
    (degreeCap : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4 * (∑ i, (rows i).length) / n)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ w) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept, sub, unique, mass⟩ := exists_twelve_twenty_thirds_partner_repair rows simple freeThree
  have keptDegree (v : Fin n) : (occurrences (fun i => (kept i).toFinset) v).card ≤
      4 * (∑ i, (rows i).length) / n := (degree_count_le_of_sublist sub v).trans (degreeCap v)
  exact regularization_list_frozen_half_five_of_packed_rows_and_capped_degrees kept
    (fun i => (sub i).nodup (simple i)) (localOrderAdmissible_of_sublist (half := true) simple sub free)
    unique hn hp dense long positive cohortBudget mass (sum_le_sum fun i _ => (sub i).length_le)
    keptDegree (boundedOppositeOverlap_of_sublist simple sub bounded)

/-- The degree-capped criterion for distinct nonempty input and output. -/
theorem regularization_literal_frozen_half_five_of_capped_degrees {n p w : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (positive : 0 < w) (cohortBudget : 4 * (w * p) ≤ 3 * (∑ i, (rows i).length))
    (degreeCap : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4 * (∑ i, (rows i).length) / n)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ w) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_capped_degrees rows
        (fun i => (valid i).2) free hn hp dense long positive cohortBudget degreeCap bounded)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

/-- The path-only mass margin at a seven-thirteenths starting fraction. -/
theorem half_full_path_only_margin {M K R a : ℕ} (pos : 0 < M)
    (lower : 7 * M ≤ 13 * K) (upper : K ≤ M) (split : R + a = K)
    (path : 8 * M * a ≤ K ^ 2) :
    2002 * M ≤ 4000 * R := by
  have lo : 7 * (M : ℝ) ≤ 13 * (K : ℝ) := by exact_mod_cast lower
  have hi : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast upper
  have paid : 8 * (M : ℝ) * (a : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast path
  have kept : (R : ℝ) + (a : ℝ) = (K : ℝ) := by exact_mod_cast split
  have comparison := mul_nonneg (sub_nonneg.mpr lo)
    (show 0 ≤ 97 * (M : ℝ) - 13 * (K : ℝ) by
      linarith only [hi, Nat.cast_nonneg (α := ℝ) M])
  have identity : 8 * (M : ℝ) * (K : ℝ) =
      8 * (M : ℝ) * (R : ℝ) + 8 * (M : ℝ) * (a : ℝ) := by
    rw [← kept]
    ring
  have margin : (8 * (M : ℝ)) * ((2002 / 4000 : ℝ) * (M : ℝ)) ≤
      (8 * (M : ℝ)) * (R : ℝ) := by
    nlinarith only [comparison, paid, identity, sq_nonneg (M : ℝ)]
  have cancelled := le_of_mul_le_mul_left margin (show 0 < 8 * (M : ℝ) by positivity)
  exact_mod_cast (show (2002 : ℝ) * (M : ℝ) ≤ 4000 * (R : ℝ) by linarith only [cancelled])

/-- With the original degree cap already met, a seven-thirteenths partner
repair suffices even when individual opposite overlaps exceed the path width. -/
theorem regularization_list_frozen_half_five_of_capped_degrees_and_partner_repair {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (degreeCap : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4 * (∑ i, (rows i).length) / n)
    (repair : ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ 7 * (∑ i, (rows i).length) ≤ 13 * (∑ i, (kept i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (rows i).length
  let L := 4 * M / p
  let threshold := L / 2 + 1
  obtain ⟨kept, sub, unique, lower⟩ := repair
  have upper : (∑ i, (kept i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have keptFree := localOrderAdmissible_of_sublist (half := true) simple sub free
  have keptDegree (v : Fin n) : (occurrences (fun i => (kept i).toFinset) v).card ≤ 4 * M / n :=
    (degree_count_le_of_sublist sub v).trans (degreeCap v)
  have Lpos : 0 < L := (four_average_width hp long).1
  obtain ⟨sizes, pieces, pieceSimple, pieceFree, _, width, piecesMass, degreeEq, remainder⟩ :=
    split_of_local_opposite_partners_with_profile_and_degrees kept keptSimple keptFree unique Lpos
  let J := Σₗ i : Fin p, Fin (sizes i)
  let full : Finset J := univ.filter fun i => L / 2 < (pieces i).length
  have rest : (univ \ full).card ≤ p := by
    have same : univ \ full = univ.filter fun i => (pieces i).length ≤ L / 2 := by
      ext i
      simp [full]
    rwa [same]
  have capacity : 2 * M ≤ threshold * p := half_average_width_capacity hp
  have piecesUpper := piecesMass.trans_le upper
  refine regularization_list_frozen_half_five_of_capped_degrees_and_row_profile
    pieces pieceSimple pieceFree hn hp dense long width
    (fun v => (degreeEq v).trans_le (keptDegree v)) piecesUpper full (show 0 < threshold by omega)
    (fun i on => Nat.succ_le_of_lt (mem_filter.mp on).2) rest (piecesUpper.trans (by omega)) ?_
  intro R loss split trimmed
  rw [piecesMass] at split trimmed
  have paid : 8 * M * loss ≤ (∑ i, (kept i).length) ^ 2 := calc
    _ = 4 * (2 * M) * loss := by ring
    _ ≤ 4 * (threshold * p) * loss := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ capacity)
    _ ≤ _ := trimmed
  exact half_full_path_only_margin (hn.trans_le dense) lower upper split paid

/-- Already capped degrees and a closed partition into short or long
overlap blocks suffice with no upper bound on the long overlaps. -/
theorem regularization_list_frozen_half_five_of_capped_degrees_and_closed_overlap_blocks
    {n p : ℕ} {C : Type*} [Fintype C]
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (degreeCap : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4 * (∑ i, (rows i).length) / n)
    (block : Fin p → Fin n → C) (closed : OppositeComparisonsStayInBlocks rows block)
    (width : ∀ c,
      let piece := oppositeBlockRows rows block c
      (∀ a ∈ orderedOppositePairs piece, ((piece a.1).toFinset ∩ (piece a.2).toFinset).card ≤ 6) ∨
      (∀ a ∈ orderedOppositePairs piece, 7 ≤ ((piece a.1).toFinset ∩ (piece a.2).toFinset).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  exact regularization_list_frozen_half_five_of_capped_degrees_and_partner_repair rows simple free
    hn hp dense long degreeCap
    (exists_seven_thirteenths_partner_repair_of_short_or_long_blocks rows simple freeThree block closed width)

/-- The protected overlap charge gives another degree-capped criterion
that allows overlaps of arbitrary sizes. -/
theorem regularization_list_frozen_half_five_of_capped_degrees_and_overlap_credit {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (degreeCap : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4 * (∑ i, (rows i).length) / n)
    (marks : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (credit : 104 * oppositePairOverlapPotential (unmarkedOppositeRows rows marks) ≤
      99 * (∑ i, (rows i).length) + 39 * protectedIncidenceCount rows marks) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  exact regularization_list_frozen_half_five_of_capped_degrees_and_partner_repair rows simple free
    hn hp dense long degreeCap
    (exists_seven_thirteenths_partner_repair_of_overlap_credit rows simple freeThree marks matched credit)

/-- The degree-capped closed overlap criterion for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_capped_degrees_and_closed_overlap_blocks
    {n p : ℕ} {C : Type*} [Fintype C]
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (degreeCap : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4 * (∑ i, (rows i).length) / n)
    (block : Fin p → Fin n → C) (closed : OppositeComparisonsStayInBlocks rows block)
    (width : ∀ c,
      let piece := oppositeBlockRows rows block c
      (∀ a ∈ orderedOppositePairs piece, ((piece a.1).toFinset ∩ (piece a.2).toFinset).card ≤ 6) ∨
      (∀ a ∈ orderedOppositePairs piece, 7 ≤ ((piece a.1).toFinset ∩ (piece a.2).toFinset).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_capped_degrees_and_closed_overlap_blocks
        rows (fun i => (valid i).2) free hn hp dense long degreeCap block closed width)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

private theorem eighteen_label_remainder_margin {x h u y a : ℝ}
    (lo : 1 / 24 ≤ x) (hi : x ≤ 1 / 8) (hNonnegative : 0 ≤ h) (hBound : h ≤ 1)
    (upper : u ≤ 1) (sum : y + a = u)
    (repair : 38 + 19 * (h * x) ≤ 74 * u) (paid : (16 - 72 * x) * a ≤ h * u ^ 2) :
    2002 / 4000 ≤ y := by
  let k := (38 + 19 * (h * x)) / 74
  let kFull := (38 + 19 * x) / 74
  let c := 16 - 72 * x
  have lower : k ≤ u := by dsimp [k]; linarith
  have cpos : 0 < c := by dsimp [c]; linarith
  have kNonnegative : 0 ≤ k := by
    dsimp [k]
    positivity
  have kUpper : k ≤ 1 := lower.trans upper
  have positive : 0 ≤ c - h * (u + k) := by
    have sumUpper : u + k ≤ 2 := by linarith
    have scaled : h * (u + k) ≤ 2 := (mul_le_mul_of_nonneg_left sumUpper hNonnegative).trans (by linarith)
    dsimp [c]
    linarith
  have comparison := mul_nonneg (sub_nonneg.mpr lower) positive
  have interval := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  have endpoint : c * (2002 / 4000) ≤ c * kFull - kFull ^ 2 := by
    dsimp [c, kFull]
    nlinarith only [lo, hi, interval]
  have kFullBound : k ≤ kFull := by
    have xNonnegative : 0 ≤ x := by linarith
    have scaled := mul_le_mul_of_nonneg_right hBound xNonnegative
    dsimp [k, kFull]
    linarith
  have square := mul_self_le_mul_self kNonnegative kFullBound
  have lossBound : h * k ^ 2 ≤ h * kFull ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left square hNonnegative
  have threshold : c * (2002 / 4000) ≤ c * k - h * k ^ 2 := by
    have start := mul_le_mul_of_nonneg_left
      (show (2002 / 4000 : ℝ) ≤ 38 / 74 by norm_num) cpos.le
    have startWeighted := mul_le_mul_of_nonneg_left start (sub_nonneg.mpr hBound)
    have endWeighted := mul_le_mul_of_nonneg_left endpoint hNonnegative
    have blend : c * k = (1 - h) * (c * (38 / 74)) + h * (c * kFull) := by
      dsimp [k, kFull]
      ring
    nlinarith only [startWeighted, endWeighted, blend, lossBound]
  have kept : c * u = c * y + c * a := by rw [← sum]; ring
  have enough : c * (2002 / 4000) ≤ c * y := by
    change c * a ≤ h * u ^ 2 at paid
    nlinarith only [comparison, threshold, kept, paid]
  exact le_of_mul_le_mul_left enough cpos


private theorem eighteen_label_remainder_path_fit {p M T K R loss cap : ℕ} (pos : 0 < M) (pPos : 0 < p)
    (density : 8 * p ≤ M) (bounded : M ≤ 24 * p) (live : T ≤ p)
    (upper : K ≤ M) (split : R + loss = K) (repair : 38 * M + 19 * T ≤ 74 * K)
    (capacity : 16 * M ≤ 4 * (cap * p) + 72 * p)
    (paid : 4 * cap * p ^ 2 * loss ≤ T * K ^ 2) : 2002 * M ≤ 4000 * R := by
  have mPos : 0 < (M : ℝ) := Nat.cast_pos.mpr pos
  have pPositive : 0 < (p : ℝ) := Nat.cast_pos.mpr pPos
  have mSquare : 0 < (p : ℝ) * (M : ℝ)^2 := by positivity
  have minRatio : (1 / 24 : ℝ) ≤ (p : ℝ) / M := by
    have cast : (M : ℝ) ≤ 24 * (p : ℝ) := by exact_mod_cast bounded
    exact (le_div_iff₀ mPos).mpr (by linarith)
  have maxRatio : (p : ℝ) / M ≤ 1 / 8 := by
    have cast : 8 * (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast density
    exact (div_le_iff₀ mPos).mpr (by linarith)
  have hNonnegative : 0 ≤ (T : ℝ) / p := by positivity
  have hBound : (T : ℝ) / p ≤ 1 := (div_le_one pPositive).mpr (by exact_mod_cast live)
  have kUpper : (K : ℝ) / M ≤ 1 := (div_le_one mPos).mpr (by exact_mod_cast upper)
  have kSplit : (R : ℝ) / M + (loss : ℝ) / M = (K : ℝ) / M := by
    rw [← add_div]
    congr 1
    exact_mod_cast split
  have kLower : (38 : ℝ) + 19 * ((T : ℝ) / p * ((p : ℝ) / M)) ≤ 74 * ((K : ℝ) / M) := by
    have cast : (38 : ℝ) * M + 19 * (T : ℝ) ≤ 74 * (K : ℝ) := by exact_mod_cast repair
    have normalized := (div_le_div_iff_of_pos_right mPos).mpr cast
    convert normalized using 1 <;> field_simp [mPos.ne', pPositive.ne']
  have castCap : (16 : ℝ) * M ≤ 4 * ((cap : ℝ) * p) + 72 * (p : ℝ) := by exact_mod_cast capacity
  have castPaid : (4 : ℝ) * (cap : ℝ) * (p : ℝ)^2 * (loss : ℝ) ≤ (T : ℝ) * (K : ℝ)^2 := by
    exact_mod_cast paid
  have pay : ((16 : ℝ) * M - 72 * (p : ℝ)) * (p : ℝ) * (loss : ℝ) ≤ (T : ℝ) * (K : ℝ)^2 := by
    have shape : (4 : ℝ) * ((cap : ℝ) * p) * (p : ℝ) * loss =
        4 * (cap : ℝ) * (p : ℝ)^2 * loss := by ring
    rw [← shape] at castPaid
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : (16 : ℝ) * M - 72 * p ≤ 4 * ((cap : ℝ) * p))
        pPositive.le) (by positivity)).trans castPaid
  have normalizedPaid : (16 - 72 * ((p : ℝ) / M)) * ((loss : ℝ) / M) ≤
      ((T : ℝ) / p) * ((K : ℝ) / M)^2 := by
    have normalized := (div_le_div_iff_of_pos_right mSquare).mpr pay
    convert normalized using 1 <;> field_simp [mPos.ne', pPositive.ne']
  have retained := eighteen_label_remainder_margin minRatio maxRatio hNonnegative hBound
    kUpper kSplit kLower normalizedPaid
  have enough := (le_div_iff₀ mPos).mp retained
  exact_mod_cast (show (2002 : ℝ) * M ≤ 4000 * (R : ℝ) by linarith)

/-- The capped-degree eighteen-label bound with possibly empty input rows.
Short pieces are counted using the original nonempty rows. -/
theorem regularization_list_frozen_half_five_of_capped_degrees_and_eighteen_label_overlaps_indexed {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (degreeCap : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4 * (∑ i, (rows i).length) / n)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 18) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v, vFit, q, qFit, clean, simple, allowed, retained, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, simple, fun _ ok bridge _ => (allowed ok).false bridge,
      by omega, upper, caps⟩
  have pRoom : 8 * p ≤ M := (Nat.mul_le_mul_left _ (le_max_right n p)).trans (le_of_lt (not_le.mp low))
  by_cases longMean : 24 * p ≤ M
  · exact regularization_list_frozen_half_five_of_capped_degrees rows simple free hn hp dense long
      (show 0 < 18 by decide) (by omega) degreeCap bounded
  · classical
    let active := (univ : Finset (Fin p)).filter fun i => rows i ≠ []
    let T := active.card
    let order : Fin T ≃o active := Fintype.orderIsoFinOfCardEq _ (Fintype.card_coe _)
    let original (i : Fin T) := (order i).val
    have originalInjective : Function.Injective original := Subtype.val_injective.comp order.injective
    have tFit : T ≤ p := by simpa only [Fintype.card_fin] using card_le_univ active
    have countActive : T = ∑ i : Fin p, if rows i = [] then 0 else 1 := by
      change (univ.filter fun i => rows i ≠ []).card = _
      rw [card_filter]
      apply sum_congr rfl
      intro i _
      by_cases empty : rows i = [] <;> simp [empty]
    have three : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
    obtain ⟨kept, sub, unique, retained⟩ := exists_partner_repair_of_bounded_opposite_pairs_with_nonempty_credit
      rows simple three 17 bounded
    let live (i : Fin T) := kept (original i)
    have keptFree := localOrderAdmissible_of_sublist (half := true) simple sub free
    have liveSimple (i : Fin T) : (live i).Nodup := (sub (original i)).nodup (simple (original i))
    have liveFree : HalfBridgeFree (Before live) 5 := by
      intro k limit b earlier
      exact keptFree limit (b.mapPaths original originalInjective (fun _ _ _ h => h))
        (order.strictMono earlier)
    have liveUnique : UniqueOppositePartnersAtVertices live := by
      intro x i j k first second
      exact originalInjective (unique first second)
    have liveMass : (∑ i, (live i).length) = ∑ i, (kept i).length := by
      change (∑ i, (kept (order.toEquiv i).val).length) = _
      rw [Equiv.sum_comp order.toEquiv (fun i : active => (kept i.val).length)]
      apply (sum_attach active (fun i => (kept i).length)).trans
      apply sum_subset (subset_univ active)
      intro i _ outside
      have empty : rows i = [] := by
        by_contra nonempty
        exact outside (mem_filter.mpr ⟨mem_univ i, nonempty⟩)
      simpa [empty] using (sub i).length_le
    have liveBounded : ∀ ⦃i j x⦄, OppositeAtVertex live x i j →
        ((live i).toFinset ∩ (live j).toFinset).card ≤ 18 := by
      intro i j x opp
      exact boundedOppositeOverlap_of_sublist simple sub bounded
        (show OppositeAtVertex kept x (original i) (original j) from opp)
    have liveDegree (v : Fin n) : (occurrences (fun i => (live i).toFinset) v).card ≤ 4 * M / n := by
      have restrict : (occurrences (fun i => (live i).toFinset) v).card ≤
          (occurrences (fun i => (kept i).toFinset) v).card := by
        apply card_le_card_of_injOn original _ originalInjective.injOn
        intro i on
        exact (mem_occurrences (marks := fun j => (kept j).toFinset)).mpr
          ((mem_occurrences (marks := fun j => (live j).toFinset)).mp on)
      exact restrict.trans ((degree_count_le_of_sublist sub v).trans (degreeCap v))
    have lower : 38 * M + 19 * T ≤ 74 * (∑ i, (live i).length) := by
      rw [← countActive, ← liveMass] at retained
      exact retained
    have upper : (∑ i, (live i).length) ≤ M := by
      rw [liveMass]
      exact sum_le_sum fun i _ => (sub i).length_le
    exact regularization_list_frozen_half_five_of_capped_bounded_active_partner_profile live
      liveSimple liveFree liveUnique hn hp dense long (show 0 < 18 by decide) tFit (by omega) upper
      (fun _ _ _ split cap paid => eighteen_label_remainder_path_fit (hn.trans_le dense) hp pRoom
        (by omega) tFit upper split lower (by omega) paid)
      liveDegree liveBounded

/-- With capped original degrees, bounded opposite overlaps up to eighteen
can be packed at every original mean row length. -/
theorem regularization_list_frozen_half_five_of_capped_degrees_and_eighteen_label_overlaps {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (nonempty : ∀ i, rows i ≠ [])
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length)
    (degreeCap : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4 * (∑ i, (rows i).length) / n)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 18) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  have long : p ≤ ∑ i, (rows i).length := by
    calc
      p = ∑ _ : Fin p, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => List.length_pos_iff.mpr (nonempty i)
  exact regularization_list_frozen_half_five_of_capped_degrees_and_eighteen_label_overlaps_indexed
    rows simple free hn hp dense long degreeCap bounded

/-- Eighteen-label packing for distinct nonempty original and cleaned rows. -/
theorem regularization_literal_frozen_half_five_of_capped_degrees_and_eighteen_label_overlaps {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (degreeCap : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4 * (∑ i, (rows i).length) / n)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 18) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun _ => regularization_list_frozen_half_five_of_capped_degrees_and_eighteen_label_overlaps
        rows (fun i => (valid i).2) (fun i => (valid i).1) free hn hp dense degreeCap bounded)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
