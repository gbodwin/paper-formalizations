import OnlineReachabilityPreservers.HalfFiveFittedRowRepair
import OnlineReachabilityPreservers.HalfFivePackedRowCohorts

/-! Use only the path trim when degrees fit the original cap. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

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
  classical
  let L := 4 * M / p
  let threshold := L - w + 1
  have wide : w ≤ L := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  obtain ⟨sizes, pieces, pieceSimple, pieceFree, _, width, piecesMass, degreeEq, remainder⟩ :=
    split_half_five_of_bounded_partner_cohorts_with_degrees rows simple free unique positive wide
      (fun {_ _ _} h => bounded h)
  let J := Σₗ i : Fin p, Fin (sizes i)
  let full : Finset J := univ.filter fun i => threshold ≤ (pieces i).length
  have rest : (univ \ full).card ≤ p := by
    have same : univ \ full = univ.filter fun i => (pieces i).length < threshold := by
      ext i
      simp [full]
    rwa [same]
  have capacity : 13 * M ≤ 4 * (threshold * p) := by
    have rounded := four_average_width_product hp (M := M)
    change 4 * M < L * p + p at rounded
    have widths : L + 1 = threshold + w := by dsimp only [threshold]; omega
    have shift : L * p + p = threshold * p + w * p := by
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
  have selectedDegree (v : Fin n) : (occurrences (fun i => (selected i).toFinset) v).card ≤ 4 * M / n := by
    have sub : (occurrences (fun i => (selected i).toFinset) v).card ≤
        (occurrences (fun i => (pieces i).toFinset) v).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro i on
      exact (mem_occurrences (marks := fun j => (pieces j).toFinset)).mpr
        ((mem_occurrences (marks := fun j => (selected j).toFinset)).mp on)
    exact sub.trans ((degreeEq v).trans_le (degreeCap v))
  have selectedMass : (∑ i, (selected i).length) + (∑ i ∈ univ \ kept, (pieces i).length) =
      ∑ i, (rows i).length := by
    change (∑ i : kept, (pieces i.val).length) + (∑ i ∈ univ \ kept, (pieces i).length) = _
    rw [← Finset.sum_subtype kept (fun _ => Iff.rfl) (fun i => (pieces i).length), ← piecesMass]
    exact (add_comm _ _).trans (sum_sdiff (subset_univ kept))
  rw [piecesMass] at trimmed
  have paid := (Nat.mul_le_mul_right (∑ i ∈ univ \ kept, (pieces i).length) capacity).trans trimmed
  have enough := near_full_path_only_margin (hn.trans_le dense) lower upper selectedMass paid
  apply regularization_list_frozen_after_caps_with_ratios_of_mass (half := true) (k := 5)
    (retention := 2000) (vNum := 1) (vDen := 1) (pNum := 1) (pDen := 1)
    selected (fun i => pieceSimple i.val) selectedFree hn hp dense long
    (by decide) (by decide) (by decide) (by decide) (by simp)
    (by simpa only [one_mul, Fintype.card_coe] using fits) (fun i => width i.val) selectedDegree
    (by omega)
  simpa only [one_mul] using enough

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
      4 * (∑ i, (rows i).length) / n := by
    refine le_trans (card_le_card ?_) (degreeCap v)
    intro i on
    have member := (mem_occurrences (marks := fun j => (kept j).toFinset)).mp on
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp member)))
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

end OnlineReachabilityPreservers
