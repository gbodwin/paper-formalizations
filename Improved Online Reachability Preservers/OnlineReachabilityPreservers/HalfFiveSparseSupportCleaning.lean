import OnlineReachabilityPreservers.FrozenDegreeClipping
import OnlineReachabilityPreservers.FrozenRoundedWidthTrimming
import OnlineReachabilityPreservers.HalfFiveActiveDegreeFit

/-! Peel at the original lower caps using only the occupied copies. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- Use the actual copied-label bound for the lower-cap removal charge. -/
theorem regularization_list_frozen_half_five_of_occupied_copy_peel
    {n p M retention : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
    (rows : I → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8 * n ≤ M) (long : p ≤ M) (rowBudget : Fintype.card I ≤ p)
    (width : ∀ i, (rows i).length ≤ 4 * M / p) (upper : (∑ i, (rows i).length) ≤ M)
    (pay : let D := 4 * M / n
      ∀ used : ℕ, (D - 1) * used ≤ (D - 1) * (occupiedRowLabels rows).card + (∑ i, (rows i).length) →
        used ≤ n ∧ M + retention * (((M - 1) / (4 * n)) * used + ((M - 1) / (4 * p)) * Fintype.card I) ≤
          retention * (∑ i, (rows i).length)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let D := 4 * M / n
  let _ : DecidableEq (OppositeCohortCopy rows D) := (inferInstance : LinearOrder (OppositeCohortCopy rows D)).toDecidableEq
  have Dwide : 2 ≤ D := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  let copies := oppositeCohortCopiedRows rows D
  let A := occupiedRowLabels copies
  have copySimple (i : I) : (copies i).Nodup :=
    List.Nodup.of_map Sigma.fst ((oppositeCohortCopiedRows_project rows D i).symm ▸ simple i)
  have copyFree := oppositeCohortCopiedRows_halfFive D simple free
  have copyBounds := oppositeCohortCopiedRows_profile D Dwide unique
  have copyLen (i : I) : (copies i).length = (rows i).length := by
    simpa only [List.length_map] using congrArg List.length (oppositeCohortCopiedRows_project rows D i)
  have copyMass : (∑ i, (copies i).length) = ∑ i, (rows i).length :=
    sum_congr rfl fun i _ => copyLen i
  obtain ⟨vFit, enough⟩ := pay A.card (oppositeCohortCopiedRows_occupied_labels_bound rows simple Dwide unique)
  refine regularization_list_frozen_of_rounded_peel_rectangle (half := true) (k := 5) (retention := retention)
    copies copySimple copyFree hn hp (by omega) long (fun i => (copyLen i).trans_le (width i))
    copyBounds.1 (copyMass.trans_le upper) A univ vFit (by simpa only [card_univ] using rowBudget) ?_
  rw [card_univ]
  apply enough.trans_eq
  congr 1
  symm
  apply sum_congr rfl
  intro i _
  have within : (copies i).toFinset ⊆ A := fun _ on =>
    mem_occupiedRowLabels.mpr ⟨i, mem_occurrences.mpr on⟩
  rw [inter_eq_left.mpr within, List.toFinset_card_of_nodup (copySimple i), copyLen]

private theorem sparse_support_path_margin {M K R loss : ℕ} (positive : 0 < M)
    (lower : 12 * M ≤ 23 * K) (upper : K ≤ M) (split : R + loss = K) (pay : 8 * M * loss ≤ K ^ 2) :
    258 * M ≤ 529 * R := by
  have lo : 12 * (M : ℝ) ≤ 23 * (K : ℝ) := by exact_mod_cast lower
  have hi : (K : ℝ) ≤ M := by exact_mod_cast upper
  have paid : 8 * (M : ℝ) * (loss : ℝ) ≤ (K : ℝ)^2 := by exact_mod_cast pay
  have part : (R : ℝ) + loss = K := by exact_mod_cast split
  have comparison := mul_nonneg (sub_nonneg.mpr lo)
    (show 0 ≤ 172 * (M : ℝ) - 23 * (K : ℝ) by
      linarith only [hi, Nat.cast_nonneg (α := ℝ) M])
  have kept : 8 * (M : ℝ) * (K : ℝ) = 8 * (M : ℝ) * (R : ℝ) + 8 * (M : ℝ) * (loss : ℝ) := by
    rw [← part]
    ring
  have margin : (8 * (M : ℝ)) * ((258 / 529 : ℝ) * M) ≤ (8 * (M : ℝ)) * (R : ℝ) := by
    nlinarith only [comparison, paid, kept]
  have result := le_of_mul_le_mul_left margin (show 0 < 8 * (M : ℝ) by positivity)
  exact_mod_cast (show (258 : ℝ) * M ≤ 529 * (R : ℝ) by linarith)

private theorem sparse_support_room {n M D support used R : ℕ} (wide : 2 ≤ D)
    (capacity : 15 * M ≤ 4 * ((D - 1) * n)) (supportBound : 6 * support ≤ 5 * n)
    (massBound : 50 * R ≤ 27 * M) (copies : (D - 1) * used ≤ (D - 1) * support + R) :
    used ≤ n := by
  have base := Nat.mul_le_mul_left (D - 1) supportBound
  have mass : 6 * R ≤ (D - 1) * n := by omega
  have scaled : (D - 1) * (6 * used) ≤ (D - 1) * (6 * n) := by
    calc
      _ = 6 * ((D - 1) * used) := by ring
      _ ≤ 6 * ((D - 1) * support + R) := Nat.mul_le_mul_left _ copies
      _ ≤ _ := by
        rw [Nat.mul_add]
        have left : 6 * ((D - 1) * support) = (D - 1) * (6 * support) := by ring
        have right : (D - 1) * (6 * n) = 6 * ((D - 1) * n) := by ring
        rw [left, right]
        have baseRight : (D - 1) * (5 * n) = 5 * ((D - 1) * n) := by ring
        rw [baseRight] at base
        omega
  have unscaled := Nat.le_of_mul_le_mul_left scaled (show 0 < D - 1 by omega)
  omega

private theorem sparse_support_weighted_lower_cap_charge {n p M q D support used R s : ℕ}
    (hn : 0 < n) (rows : q ≤ p) (capacity : 15 * M ≤ 4 * ((D - 1) * n))
    (supportBound : 60 * support ≤ s * n)
    (copies : (D - 1) * used ≤ (D - 1) * support + R) :
    240 * (((M - 1) / (4 * n)) * used + ((M - 1) / (4 * p)) * q) ≤ (60 + s) * M + 16 * R := by
  let d := (M - 1) / (4 * n)
  let l := (M - 1) / (4 * p)
  have dBound : (4 * d) * n ≤ M := calc
    _ = d * (4 * n) := by ring
    _ ≤ M - 1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have lBound : (4 * l) * p ≤ M := calc
    _ = l * (4 * p) := by ring
    _ ≤ M - 1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have prices : 15 * d ≤ D - 1 := by
    have scaled : (15 * d) * (4 * n) ≤ (D - 1) * (4 * n) := by
      calc
        _ = 15 * ((4 * d) * n) := by ring
        _ ≤ 15 * M := Nat.mul_le_mul_left _ dBound
        _ ≤ 4 * ((D - 1) * n) := capacity
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right scaled (by omega)
  have excess : (15 * d) * used ≤ (15 * d) * support + R := by
    by_cases small : used ≤ support
    · exact (Nat.mul_le_mul_left _ small).trans (Nat.le_add_right _ _)
    · obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (not_le.mp small))
      rw [eq, Nat.mul_add] at copies ⊢
      have extraFits : (D - 1) * extra ≤ R := by omega
      exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ prices).trans extraFits) _
  have supportCharge : 240 * (d * support) ≤ s * M := calc
    _ = (4 * d) * (60 * support) := by ring
    _ ≤ (4 * d) * (s * n) := Nat.mul_le_mul_left _ supportBound
    _ = s * ((4 * d) * n) := by ring
    _ ≤ s * M := Nat.mul_le_mul_left _ dBound
  have degreeCharge : 240 * (d * used) ≤ s * M + 16 * R := calc
    _ = 16 * ((15 * d) * used) := by ring
    _ ≤ 16 * ((15 * d) * support + R) := Nat.mul_le_mul_left _ excess
    _ = 240 * (d * support) + 16 * R := by ring
    _ ≤ _ := Nat.add_le_add_right supportCharge _
  have rowCharge : 240 * (l * q) ≤ 60 * M := calc
    _ = 60 * ((4 * l) * q) := by ring
    _ ≤ 60 * ((4 * l) * p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ rows)
    _ ≤ _ := Nat.mul_le_mul_left _ lBound
  change 240 * (d * used + l * q) ≤ _
  rw [Nat.mul_add, Nat.add_mul]
  omega

private theorem sparse_support_weighted_retention {M R charge s retention : ℕ}
    (mass : 258 * M ≤ 529 * R) (cost : 240 * charge ≤ (60 + s) * M + 16 * R)
    (fit : 529 * (240 + retention * (60 + s)) ≤ 224 * 258 * retention) :
    M + retention * charge ≤ retention * R := by
  have enough : (240 + retention * (60 + s)) * M ≤ (224 * retention) * R := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 529 by decide)
    calc
      _ = (529 * (240 + retention * (60 + s))) * M := by ring
      _ ≤ (224 * 258 * retention) * M := Nat.mul_le_mul_right _ fit
      _ = (224 * retention) * (258 * M) := by ring
      _ ≤ (224 * retention) * (529 * R) := Nat.mul_le_mul_left _ mass
      _ = _ := by ring
  have paid := Nat.mul_le_mul_left retention cost
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 240 by decide)
  calc
    _ = 240 * M + retention * (240 * charge) := by ring
    _ ≤ 240 * M + retention * ((60 + s) * M + 16 * R) := Nat.add_le_add_left paid _
    _ = (240 + retention * (60 + s)) * M + 16 * (retention * R) := by ring
    _ ≤ (224 * retention) * R + 16 * (retention * R) := Nat.add_le_add_right enough _
    _ = _ := by ring

private theorem dense_simple_mass_gt_seventy_two {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (large : 8 * max n p < ∑ i, (rows i).length) : 72 < ∑ i, (rows i).length := by
  let M := ∑ i, (rows i).length
  have pLarge : 8 * p < M := (Nat.mul_le_mul_left _ (le_max_right n p)).trans_lt large
  have cardBound : M ≤ n * p := by
    calc
      M ≤ ∑ _ : Fin p, n := by
        apply sum_le_sum
        intro i _
        rw [← List.toFinset_card_of_nodup (simple i)]
        simpa only [Fintype.card_fin] using card_le_univ (rows i).toFinset
      _ = _ := by simp [Nat.mul_comm]
  have nine : 8 < n := Nat.lt_of_mul_lt_mul_right (pLarge.trans_le cardBound)
  omega


/-- Fit the original width and row budget, with mass measured before repair.
The frozen upper caps can use a larger mass when the input has been clipped. -/
private theorem half_five_repair_with_original_width {n p M : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hp : 0 < p) (long : p ≤ M)
    (large : 72 < M) (upper : (∑ i, (rows i).length) ≤ M) :
    ∃ q ≤ p, ∃ fitted : Fin q → List (Fin n),
      (∀ i, (fitted i).Nodup) ∧ HalfBridgeFree (Before fitted) 5 ∧
      UniqueOppositePartnersAtVertices fitted ∧ (∀ i, (fitted i).length ≤ 4 * M / p) ∧
      258 * (∑ i, (rows i).length) ≤ 529 * (∑ i, (fitted i).length) ∧
      50 * (∑ i, (fitted i).length) ≤ 27 * M ∧
      (∀ v, (occurrences (fun i => (fitted i).toFinset) v).card ≤
        (occurrences (fun i => (rows i).toFinset) v).card) := by
  let X := ∑ i, (rows i).length
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept, sub, unique, sufficient⟩ := exists_twelve_twenty_thirds_partner_repair rows simple freeThree
  let target := (12 * X + 22) / 23
  obtain ⟨shrunk, shrunkSub, shrunkUnique, shrunkMass⟩ :=
    exists_partner_unique_sublist_of_exact_mass kept (fun i => (sub i).nodup (simple i)) unique
      (S := target) (by dsimp [target]; omega)
  have shrunkToOrig (i : Fin p) : (shrunk i).Sublist (rows i) := (shrunkSub i).trans (sub i)
  have targetLower : 12 * X ≤ 23 * target := by dsimp only [target]; omega
  have targetUpper : 50 * target ≤ 27 * M := by dsimp only [target]; omega
  have shrunkUpper : (∑ i, (shrunk i).length) ≤ X := sum_le_sum fun i _ => (shrunkToOrig i).length_le
  obtain ⟨q, fits, fitted, loss, fittedSimple, fittedFree, fittedUnique, width, split, paid, degree⟩ :=
    exists_aligned_path_pieces_with_fitted_budget_and_degrees shrunk
      (fun i => (shrunkToOrig i).nodup (simple i))
      (localOrderAdmissible_of_sublist (half := true) simple shrunkToOrig free)
      shrunkUnique hp long (shrunkUpper.trans upper)
  have fittedLower : 258 * X ≤ 529 * (∑ i, (fitted i).length) := by
    by_cases positive : 0 < X
    · exact sparse_support_path_margin positive (by rwa [shrunkMass]) shrunkUpper split
        ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 upper)).trans paid)
    · omega
  have fittedUpper : 50 * (∑ i, (fitted i).length) ≤ 27 * M := by omega
  refine ⟨q, fits, fitted, fittedSimple, fittedFree, fittedUnique, width, fittedLower, fittedUpper, ?_⟩
  intro v
  apply (degree v).trans
  apply card_le_card
  intro i on
  simp only [mem_occurrences, List.mem_toFinset] at on ⊢
  exact (shrunkToOrig i).subset on

/-- Sparse occupied labels pay the lower caps, with an explicit retention test. -/
theorem regularization_list_frozen_half_five_of_weighted_occupied_support {n p s retention : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (support : 60 * (occupiedRowLabels rows).card ≤ s * n) (sBound : s ≤ 50)
    (rBound : 8 ≤ retention) (coefficient : 529 * (240 + retention * (60 + s)) ≤ 224 * 258 * retention) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v, vFit, q, qFit, clean, simple, allowed, retained, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, simple, fun _ ok bridge _ => (allowed ok).false bridge,
      retained.trans (Nat.mul_le_mul_right _ rBound), upper, caps⟩
  · have nLarge : 8 * n < M :=
      (Nat.mul_le_mul_left _ (le_max_left n p)).trans_lt (not_le.mp low)
    obtain ⟨q, fits, fitted, fittedSimple, fittedFree, fittedUnique, width, fittedLower, fittedUpper, degree⟩ :=
      half_five_repair_with_original_width rows simple free hp long
        (dense_simple_mass_gt_seventy_two rows simple (not_le.mp low)) (le_refl M)
    have fittedSupport : occupiedRowLabels fitted ⊆ occupiedRowLabels rows := by
      intro v on
      exact mem_occupiedRowLabels.mpr (Finset.card_pos.mp
        ((Finset.card_pos.mpr (mem_occupiedRowLabels.mp on)).trans_le (degree v)))
    have fittedCount : 60 * (occupiedRowLabels fitted).card ≤ s * n :=
      (Nat.mul_le_mul_left _ (card_le_card fittedSupport)).trans support
    have rowBudget : Fintype.card (Fin q) ≤ p := by simpa using fits
    refine regularization_list_frozen_half_five_of_occupied_copy_peel fitted fittedSimple fittedFree fittedUnique
      hn hp nLarge.le long rowBudget width (by omega) ?_
    dsimp only
    intro used copies
    let D := 4 * M / n
    have Dwide : 2 ≤ D := (Nat.le_div_iff_mul_le hn).mpr (by omega)
    have raw := packed_degree_trim_capacity hn nLarge.le
    have capacity : 15 * M ≤ 4 * ((D - 1) * n) := by
      change 16 * M ≤ 4 * ((D - 1) * n) + 8 * n at raw
      omega
    have smallSupport : 6 * (occupiedRowLabels fitted).card ≤ 5 * n := by
      have scaled := fittedCount.trans (Nat.mul_le_mul_right n sBound)
      omega
    have room := sparse_support_room Dwide capacity smallSupport fittedUpper copies
    have charge := sparse_support_weighted_lower_cap_charge hn rowBudget capacity fittedCount copies
    exact ⟨room, sparse_support_weighted_retention fittedLower charge coefficient⟩

/-- Simple half-five-free input using at most four fifths of the vertex
budget can be cleaned at the original averages for arbitrary opposite overlaps. -/
theorem regularization_list_frozen_half_five_of_four_fifths_occupied_support {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (support : 5 * (occupiedRowLabels rows).card ≤ 4 * n) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 600 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact regularization_list_frozen_half_five_of_weighted_occupied_support (s := 48)
    rows simple free hn hp dense long (by omega) (by decide) (by decide) (by decide)

/-- Up to forty-nine sixtieths occupied support, the weighted charge retains at least M/1000. -/
theorem regularization_list_frozen_half_five_of_forty_nine_sixtieths_occupied_support {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (support : 60 * (occupiedRowLabels rows).card ≤ 49 * n) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 1000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact regularization_list_frozen_half_five_of_weighted_occupied_support (s := 49)
    rows simple free hn hp dense long support (by decide) (by decide) (by decide)

/-- At four fifths occupied support, the weighted charge retains at least M/200. -/
theorem regularization_list_frozen_half_five_of_four_fifths_occupied_support_stronger {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (support : 5 * (occupiedRowLabels rows).card ≤ 4 * n) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 200 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact regularization_list_frozen_half_five_of_weighted_occupied_support (s := 48)
    rows simple free hn hp dense long (by omega) (by decide) (by decide) (by decide)

/-- Weighted occupied-support cleaning for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_weighted_occupied_support {n p s retention : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (support : 60 * (occupiedRowLabels rows).card ≤ s * n) (sBound : s ≤ 50)
    (rBound : 8 ≤ retention) (coefficient : 529 * (240 + retention * (60 + s)) ≤ 224 * 258 * retention) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ retention * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := retention) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense rBound
      (fun long => regularization_list_frozen_half_five_of_weighted_occupied_support rows
        (fun i => (valid i).2) free hn hp dense long support sBound rBound coefficient)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

/-- Distinct nonempty rows satisfy the four-fifths support criterion. -/
theorem regularization_literal_frozen_half_five_of_four_fifths_occupied_support {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (support : 5 * (occupiedRowLabels rows).card ≤ 4 * n) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 600 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact regularization_literal_frozen_half_five_of_weighted_occupied_support (s := 48)
    rows distinct valid free hn hp dense (by omega) (by decide) (by decide) (by decide)

/-- The wider support criterion for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_forty_nine_sixtieths_occupied_support {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (support : 60 * (occupiedRowLabels rows).card ≤ 49 * n) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 1000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact regularization_literal_frozen_half_five_of_weighted_occupied_support (s := 49)
    rows distinct valid free hn hp dense support (by decide) (by decide) (by decide)

/-- The stronger retention bound at four fifths for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_four_fifths_occupied_support_stronger {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (support : 5 * (occupiedRowLabels rows).card ≤ 4 * n) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 200 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact regularization_literal_frozen_half_five_of_weighted_occupied_support (s := 48)
    rows distinct valid free hn hp dense (by omega) (by decide) (by decide) (by decide)


/-- Restrict to selected labels, clip their excess and apply partner repair
while measuring the original caps and budgets. -/
private theorem regularization_list_frozen_half_five_of_rounded_label_charge {n p retention : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (rBound : 8 ≤ retention)
    (labels : Finset (Fin n))
    (charge : let M := ∑ i, (rows i).length
      529 * (M + retention * (((M - 1) / (4 * n)) * labels.card + ((M - 1) / (4 * p)) * p)) ≤
        258 * retention * (∑ v ∈ labels, min (4 * M / n) (occurrences (fun i => (rows i).toFinset) v).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v, vFit, q, qFit, clean, simple, allowed, retained, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, simple, fun _ ok bridge _ => (allowed ok).false bridge,
      retained.trans (Nat.mul_le_mul_right _ rBound), upper, caps⟩
  · let D := 4 * M / n
    let d := (M - 1) / (4 * n)
    let l := (M - 1) / (4 * p)
    let trimmed := clipListDegrees rows D
    let clipped (i : Fin p) := (trimmed i).filter fun v => decide (v ∈ labels)
    have sub (i : Fin p) : (clipped i).Sublist (rows i) :=
      List.filter_sublist.trans (clipListDegrees_sublist rows D i)
    have clippedSimple (i : Fin p) : (clipped i).Nodup := (sub i).nodup (simple i)
    have clippedFree := localOrderAdmissible_of_sublist (half := true) simple sub free
    have counts := (clipListDegrees_counts rows D simple).1
    have clippedDegree (v : Fin n) : (occurrences (fun i => (clipped i).toFinset) v).card =
        if v ∈ labels then min D (occurrences (fun i => (rows i).toFinset) v).card else 0 := by
      by_cases on : v ∈ labels
      · have same : occurrences (fun i => (clipped i).toFinset) v =
            occurrences (fun i => (trimmed i).toFinset) v := by
          ext i
          simp [clipped, mem_occurrences, on]
        rw [ite_eq_left on, same, counts v]
      · have empty : occurrences (fun i => (clipped i).toFinset) v = ∅ := by
          ext i
          simp [clipped, mem_occurrences, on]
        rw [ite_eq_right on, empty, card_empty]
    have remain : (∑ i, (clipped i).length) =
        ∑ v ∈ labels, min D (occurrences (fun i => (rows i).toFinset) v).card := by
      simp_rw [← List.toFinset_card_of_nodup (clippedSimple _)]
      rw [← sum_occurrences]
      simp_rw [clippedDegree]
      rw [← sum_filter]
      simp
    have clippedUpper : (∑ i, (clipped i).length) ≤ M :=
      sum_le_sum fun i _ => (sub i).length_le
    obtain ⟨q, rowFit, fitted, fittedSimple, fittedFree, _, width, fittedLower, fittedUpper, degree⟩ :=
      half_five_repair_with_original_width clipped clippedSimple clippedFree hp long
        (dense_simple_mass_gt_seventy_two rows simple (not_le.mp low)) clippedUpper
    have degreeFit (v : Fin n) : (occurrences (fun i => (fitted i).toFinset) v).card ≤ D := by
      apply (degree v).trans
      rw [clippedDegree]
      split
      · exact min_le_left _ _
      · exact Nat.zero_le _
    let A := occupiedRowLabels fitted
    have support : A ⊆ labels := by
      intro v present
      have count : 0 < (occurrences (fun i => (clipped i).toFinset) v).card :=
        (card_pos.mpr (mem_occupiedRowLabels.mp present)).trans_le (degree v)
      by_contra absent
      rw [clippedDegree, ite_eq_right absent] at count
      omega
    have paid : M + retention * (d * labels.card + l * p) ≤
        retention * (∑ i, (fitted i).length) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 529 by decide)
      rw [remain] at fittedLower
      calc
        _ ≤ 258 * retention * (∑ v ∈ labels, min D (occurrences (fun i => (rows i).toFinset) v).card) := charge
        _ = retention * (258 * ∑ v ∈ labels, min D (occurrences (fun i => (rows i).toFinset) v).card) := by ring
        _ ≤ retention * (529 * ∑ i, (fitted i).length) := Nat.mul_le_mul_left _ fittedLower
        _ = _ := by ring
    have fittedUpper : (∑ i, (fitted i).length) ≤ M := by omega
    refine regularization_list_frozen_of_rounded_peel_rectangle (half := true) (k := 5)
      fitted fittedSimple fittedFree hn hp dense long width degreeFit fittedUpper
      A univ (by simpa only [Fintype.card_fin] using card_le_univ A)
      (by simpa only [card_univ, Fintype.card_fin] using rowFit) ?_
    simp only [card_univ, Fintype.card_fin]
    have narrowed := Nat.add_le_add
      (Nat.mul_le_mul_left d (card_le_card support)) (Nat.mul_le_mul_left l rowFit)
    apply ((Nat.add_le_add_left (Nat.mul_le_mul_left retention narrowed) M).trans paid).trans_eq
    congr 1
    symm
    apply sum_congr rfl
    intro i _
    have within : (fitted i).toFinset ⊆ A := fun _ found =>
      mem_occupiedRowLabels.mpr ⟨i, mem_occurrences.mpr found⟩
    rw [inter_eq_left.mpr within, List.toFinset_card_of_nodup (fittedSimple i)]

/-- Clip degree excess before partner repair and pay the rounded lower caps
from the remaining mass, even at full occupied vertex support. -/
theorem regularization_list_frozen_half_five_of_rounded_excess_charge {n p retention : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (rBound : 8 ≤ retention)
    (charge : let M := ∑ i, (rows i).length
      529 * (M + retention * (((M - 1) / (4 * n)) * (occupiedRowLabels rows).card +
        ((M - 1) / (4 * p)) * p)) ≤ 258 * retention * (M - listDegreeExcess rows (4 * M / n))) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let D := 4 * M / n
  obtain ⟨counts, loss⟩ := clipListDegrees_counts rows D simple
  change (∑ i, (clipListDegrees rows D i).length) + listDegreeExcess rows D = M at loss
  have kept : (∑ i, (clipListDegrees rows D i).length) =
      ∑ v ∈ occupiedRowLabels rows, min D (occurrences (fun i => (rows i).toFinset) v).card := by
    simp_rw [← List.toFinset_card_of_nodup ((clipListDegrees_sublist rows D _).nodup (simple _))]
    rw [← sum_occurrences]
    simp_rw [counts]
    apply (sum_subset (subset_univ _) _).symm
    intro v _ absent
    simp only [mem_occupiedRowLabels, ← card_pos] at absent
    have empty : (occurrences (fun i => (rows i).toFinset) v).card = 0 := by omega
    rw [empty, _root_.min_zero]
  have remain : (∑ v ∈ occupiedRowLabels rows, min D (occurrences (fun i => (rows i).toFinset) v).card) =
      M - listDegreeExcess rows D := by omega
  refine regularization_list_frozen_half_five_of_rounded_label_charge rows simple free hn hp dense long
    rBound (occupiedRowLabels rows) ?_
  change 529 * (M + retention * (((M - 1) / (4 * n)) * (occupiedRowLabels rows).card +
    ((M - 1) / (4 * p)) * p)) ≤
      258 * retention * (∑ v ∈ occupiedRowLabels rows, min D (occurrences (fun i => (rows i).toFinset) v).card)
  rw [remain]
  exact charge

/-- The rounded excess criterion for distinct nonempty input and output rows. -/
theorem regularization_literal_frozen_half_five_of_rounded_excess_charge {n p retention : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (rBound : 8 ≤ retention)
    (charge : let M := ∑ i, (rows i).length
      529 * (M + retention * (((M - 1) / (4 * n)) * (occupiedRowLabels rows).card +
        ((M - 1) / (4 * p)) * p)) ≤ 258 * retention * (M - listDegreeExcess rows (4 * M / n))) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ retention * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := retention) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense rBound
      (fun long => regularization_list_frozen_half_five_of_rounded_excess_charge rows
        (fun i => (valid i).2) free hn hp dense long rBound charge)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

/-- Each vertex contributes the positive part of its capped degree weight
less the rounded cost of retaining its label. -/
def halfFiveRoundedVertexCredit {n p : ℕ} (rows : Fin p → List (Fin n)) : ℕ :=
  let M := ∑ i, (rows i).length
  ∑ v, (258 * min (4 * M / n) (occurrences (fun i => (rows i).toFinset) v).card -
    529 * ((M - 1) / (4 * n)))

/-- Retain the labels whose capped degree contributes more than their rounded
peeling charge. The remaining credit pays the original path charge. -/
theorem regularization_list_frozen_half_five_of_vertex_credit {n p retention : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (rBound : 8 ≤ retention)
    (charge : let M := ∑ i, (rows i).length
      529 * (M + retention * (((M - 1) / (4 * p)) * p)) ≤ retention * halfFiveRoundedVertexCredit rows) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let D := 4 * M / n
  let d := (M - 1) / (4 * n)
  let l := (M - 1) / (4 * p)
  let capped (v : Fin n) := min D (occurrences (fun i => (rows i).toFinset) v).card
  let price := 529 * d
  let labels : Finset (Fin n) := univ.filter fun v => price < 258 * capped v
  have selected : halfFiveRoundedVertexCredit rows = ∑ v ∈ labels, (258 * capped v - price) := by
    symm
    apply sum_subset (subset_univ _)
    intro v _ absent
    exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt fun positive => absent (mem_filter.mpr ⟨mem_univ _, positive⟩))
  have weighted : halfFiveRoundedVertexCredit rows + price * labels.card = 258 * (∑ v ∈ labels, capped v) := by
    have cost : price * labels.card = ∑ _ ∈ labels, price := by simp [Nat.mul_comm]
    rw [selected, cost, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro v on
    exact Nat.sub_add_cancel (mem_filter.mp on).2.le
  refine regularization_list_frozen_half_five_of_rounded_label_charge rows simple free hn hp dense long
    rBound labels ?_
  change 529 * (M + retention * (d * labels.card + l * p)) ≤ 258 * retention * (∑ v ∈ labels, capped v)
  calc
    _ = 529 * (M + retention * (l * p)) + retention * (price * labels.card) := by
      dsimp only [price]
      ring
    _ ≤ retention * halfFiveRoundedVertexCredit rows + retention * (price * labels.card) :=
      Nat.add_le_add_right charge _
    _ = _ := by rw [← Nat.mul_add, weighted]; ring


/-- The vertex-credit criterion for distinct nonempty input and output rows. -/
theorem regularization_literal_frozen_half_five_of_vertex_credit {n p retention : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (rBound : 8 ≤ retention)
    (charge : let M := ∑ i, (rows i).length
      529 * (M + retention * (((M - 1) / (4 * p)) * p)) ≤ retention * halfFiveRoundedVertexCredit rows) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ retention * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := retention) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense rBound
      (fun long => regularization_list_frozen_half_five_of_vertex_credit rows
        (fun i => (valid i).2) free hn hp dense long rBound charge)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

/-- After the unconditional partner and path repairs, the degree trim
still leaves enough when the original integer lower caps cost less than
the stated fraction of the initial mass. -/
private theorem half_five_rounded_vertex_fit {n p M K R loss : ℕ}
    (positive : 0 < M)
    (cost : 10000 * frozenLowerPeelCharge n p M ≤ 4713 * M)
    (lower : 258 * M ≤ 529 * K) (upper : K ≤ M) (split : R + loss = K)
    (paid : 15 * M * loss ≤ K ^ 2) :
    M + 2000 * frozenLowerPeelCharge n p M ≤ 2000 * R := by
  have mp : 0 < (M : ℝ) := Nat.cast_pos.mpr positive
  have ulo : (258 : ℝ) * M ≤ 529 * (K : ℝ) := by exact_mod_cast lower
  have uhi : (K : ℝ) ≤ M := by exact_mod_cast upper
  have pay : (15 : ℝ) * M * loss ≤ (K : ℝ)^2 := by exact_mod_cast paid
  have part : (R : ℝ) + loss = K := by exact_mod_cast split
  have comp := mul_nonneg (sub_nonneg.mpr ulo)
    (show 0 ≤ 7677 * (M : ℝ) - 529 * (K : ℝ) by linarith)
  have decomposition : (15 : ℝ) * M * K = 15 * M * R + 15 * M * loss := by rw [← part]; ring
  have result : (15 * (M : ℝ)) * ((4718 / 10000 : ℝ) * M) ≤ (15 * (M : ℝ)) * R := by
    nlinarith only [comp, pay, decomposition, sq_nonneg (M : ℝ)]
  have kept := le_of_mul_le_mul_left result (show 0 < 15 * (M : ℝ) by positivity)
  have keptNat : 4718 * M ≤ 10000 * R := by
    exact_mod_cast (show (4718 : ℝ) * M ≤ 10000 * (R : ℝ) by linarith)
  omega


/-- When the exact original integer lower-cap charges fit the mass left
by both trims, there is no overlap, degree, or support premise. -/
theorem regularization_list_frozen_half_five_of_rounded_charge {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (fee : let M := ∑ i, (rows i).length
      10000 * frozenLowerPeelCharge n p M ≤ 4713 * M) :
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
  have nRoom : 8 * n ≤ M :=
    (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
  obtain ⟨q, fits, fitted, fittedSimple, fittedFree, fittedUnique, width, fittedLower, fittedUpper, _⟩ :=
    half_five_repair_with_original_width rows simple free hp long
      (dense_simple_mass_gt_seventy_two rows simple (not_le.mp low)) (le_refl M)
  have upper : (∑ i, (fitted i).length) ≤ M := by omega
  have rowFit : Fintype.card (Fin q) ≤ p := by simpa using fits
  refine regularization_list_frozen_half_five_of_packed_vertices_and_rounded_degree_margin fitted
    fittedSimple fittedFree fittedUnique hn hp nRoom long width rowFit upper ?_
  intro R loss split paid
  have capacity := packed_degree_trim_capacity hn nRoom
  have denominator : 15 * M ≤ 4 * ((4 * M / n - 1) * n) := by omega
  exact half_five_rounded_vertex_fit (hn.trans_le dense) fee fittedLower upper split
    ((Nat.mul_le_mul_right loss denominator).trans paid)

/-- The same numerical charge criterion for distinct nonempty input and
output rows. -/
theorem regularization_literal_frozen_half_five_of_rounded_charge {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (fee : let M := ∑ i, (rows i).length
      10000 * frozenLowerPeelCharge n p M ≤ 4713 * M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_rounded_charge rows (fun i => (valid i).2)
        free hn hp dense long fee)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
