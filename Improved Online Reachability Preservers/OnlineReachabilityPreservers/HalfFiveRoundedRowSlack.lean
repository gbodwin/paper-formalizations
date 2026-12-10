import OnlineReachabilityPreservers.FrozenDegreeClipping
import OnlineReachabilityPreservers.FrozenRoundedWidthTrimming
import OnlineReachabilityPreservers.HalfFiveConcentratedRows

/-! Account for the number of fitted pieces when few original rows are used. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

private theorem rounded_row_slack_charge {n p r q M K : ℕ}
    (positive : 0 < M) (half : 2 * r ≤ p)
    (count : (2 * M) * q ≤ (2 * M) * r + p * K) :
    8 * (((M - 1) / (4 * n)) * n + ((M - 1) / (4 * p)) * q) ≤ 3 * M + K := by
  let d := (M - 1) / (4 * n)
  let l := (M - 1) / (4 * p)
  have vertex : 4 * (d * n) ≤ M := calc
    _ = d * (4 * n) := by ring
    _ ≤ M - 1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have row : 4 * (l * p) ≤ M := calc
    _ = l * (4 * p) := by ring
    _ ≤ M - 1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have sumCount : (2 * M) * q ≤ p * (M + K) := calc
    _ ≤ (2 * M) * r + p * K := count
    _ = (2 * r) * M + p * K := by ring
    _ ≤ p * M + p * K := Nat.add_le_add_right (Nat.mul_le_mul_right _ half) _
    _ = _ := by ring
  have path : 8 * (l * q) ≤ M + K := by
    apply Nat.le_of_mul_le_mul_left _ positive
    calc
      _ = (4 * l) * ((2 * M) * q) := by ring
      _ ≤ (4 * l) * (p * (M + K)) := Nat.mul_le_mul_left _ sumCount
      _ = (4 * (l * p)) * (M + K) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ row
  change 8 * (d * n + l * q) ≤ _
  rw [Nat.mul_add]
  omega

/-- If at most half of the original rows suffice and repair leaves ten
twenty-thirds of the mass, charge the actual aligned pieces at the lower cap. -/
theorem regularization_list_frozen_half_five_of_rounded_aligned_row_slack {n p r M : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (half : 2 * r ≤ p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4 * M / n)
    (lower : 10 * M ≤ 23 * (∑ i, (rows i).length)) (upper : (∑ i, (rows i).length) ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 184 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let K := ∑ i, (rows i).length
  obtain ⟨sizes, pieces, pieceSimple, pieceFree, _, width, mass, degrees, count⟩ :=
    exists_aligned_path_pieces_with_row_count_bound rows simple free unique hp long
  let J := Σₗ i : Fin r, Fin (sizes i)
  change (∑ i : J, (pieces i).length) = K at mass
  have fits : Fintype.card J ≤ p := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * M by omega)
    calc
      _ ≤ (2 * M) * r + p * K := count
      _ = (2 * r) * M + p * K := by ring
      _ ≤ p * M + p * M := Nat.add_le_add (Nat.mul_le_mul_right _ half) (Nat.mul_le_mul_left _ upper)
      _ = _ := by ring
  change (2 * M) * Fintype.card J ≤ (2 * M) * r + p * K at count
  have charge := rounded_row_slack_charge (n := n) (hn.trans_le dense) half count
  have paid : M + 184 * (((M - 1) / (4 * n)) * n + ((M - 1) / (4 * p)) * Fintype.card J) ≤ 184 * K := by
    omega
  refine regularization_list_frozen_of_rounded_peel_rectangle (half := true) (k := 5)
    pieces pieceSimple pieceFree hn hp dense long width (fun v => (degrees v).trans_le (degree v))
    (mass.trans_le upper) univ univ (by simp) (by simpa only [card_univ] using fits) ?_
  simp only [card_univ, Fintype.card_fin, inter_univ]
  apply paid.trans_eq
  congr 1
  rw [← mass]
  exact sum_congr rfl fun i _ => (List.toFinset_card_of_nodup (pieceSimple i)).symm

/-- When at most half the original rows contain five sixths of the original
mass after clipping their own degrees, the original caps admit an M/184 witness. -/
theorem regularization_list_frozen_half_five_of_rounded_concentrated_rows {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (heavy : Finset (Fin p)) (few : 2 * heavy.card ≤ p)
    (concentrated : let M := ∑ i, (rows i).length
      5 * M ≤ 6 * (∑ v, min (4 * M / n) (heavy ∩ occurrences (fun i => (rows i).toFinset) v).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 184 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let D := 4 * M / n
  let r := heavy.card
  let order : Fin r ≃o heavy := Fintype.orderIsoFinOfCardEq _ (Fintype.card_coe _)
  let selected (i : Fin r) := rows (order i).val
  let embed : Fin r ↪ Fin p := ⟨fun i => (order i).val, Subtype.val_injective.comp order.injective⟩
  have selectedOccurrences (v : Fin n) :
      (occurrences (fun i => (selected i).toFinset) v).card =
        (heavy ∩ occurrences (fun i => (rows i).toFinset) v).card := by
    have matched : (occurrences (fun i => (selected i).toFinset) v).map embed =
        heavy ∩ occurrences (fun i => (rows i).toFinset) v := by
      ext i
      constructor
      · intro on
        obtain ⟨j, found, rfl⟩ := mem_map.mp on
        have present := (mem_occurrences (marks := fun j => (selected j).toFinset)).mp found
        exact mem_inter.mpr ⟨(order j).property, mem_occurrences.mpr present⟩
      · intro on
        obtain ⟨heavyI, found⟩ := mem_inter.mp on
        let j := order.symm ⟨i, heavyI⟩
        have same : (order j).val = i := congrArg Subtype.val (order.apply_symm_apply ⟨i, heavyI⟩)
        refine mem_map.mpr ⟨j, mem_occurrences.mpr ?_, same⟩
        change v ∈ (rows (order j).val).toFinset
        rw [same]
        exact (mem_occurrences (marks := fun j => (rows j).toFinset)).mp found
    rw [← matched, card_map]
  have selectedFree : HalfBridgeFree (Before selected) 5 := by
    intro k limit b earlier
    exact free limit (b.mapPaths (fun i => (order i).val)
      embed.injective (fun _ _ _ h => h)) (order.strictMono earlier)
  have selectedSimple (i : Fin r) : (selected i).Nodup := simple (order i).val
  let clipped := clipListDegrees selected D
  have clippedSub (i : Fin r) : (clipped i).Sublist (selected i) := clipListDegrees_sublist selected D i
  have clippedSimple (i : Fin r) : (clipped i).Nodup := (clippedSub i).nodup (selectedSimple i)
  have clippedFree := localOrderAdmissible_of_sublist (half := true) selectedSimple clippedSub selectedFree
  have counts := (clipListDegrees_counts selected D selectedSimple).1
  have clippedMass : (∑ i, (clipped i).length) =
      ∑ v, min D (heavy ∩ occurrences (fun i => (rows i).toFinset) v).card := by
    simp_rw [← List.toFinset_card_of_nodup (clippedSimple _)]
    rw [← sum_occurrences]
    change (∑ v, (occurrences (fun i => (clipListDegrees selected D i).toFinset) v).card) = _
    apply sum_congr rfl
    intro v _
    rw [counts v]
    exact congrArg (min D) (selectedOccurrences v)
  have freeThree : HalfBridgeFree (Before clipped) 3 := fun _ h => clippedFree (h.trans (by decide))
  obtain ⟨kept, sub, unique, retained⟩ := exists_twelve_twenty_thirds_partner_repair clipped clippedSimple freeThree
  have keptSimple (i : Fin r) : (kept i).Nodup := (sub i).nodup (clippedSimple i)
  have keptFree := localOrderAdmissible_of_sublist (half := true) clippedSimple sub clippedFree
  have selectedUpper : (∑ i : Fin r, (selected i).length) ≤ M := by
    change (∑ i, (rows (order.toEquiv i).val).length) ≤ _
    rw [Equiv.sum_comp order.toEquiv (fun i : heavy => (rows i.val).length)]
    exact (sum_attach heavy (fun i => (rows i).length)).le.trans (sum_le_sum_of_subset (subset_univ heavy))
  have keptUpper : (∑ i : Fin r, (kept i).length) ≤ M :=
    (sum_le_sum fun i _ => ((sub i).trans (clippedSub i)).length_le).trans selectedUpper
  have keptLower : 10 * M ≤ 23 * ∑ i, (kept i).length := by
    rw [clippedMass] at retained
    change 5 * M ≤ 6 * ∑ v, min D (heavy ∩ occurrences (fun i => (rows i).toFinset) v).card at concentrated
    omega
  have degree (v : Fin n) : (occurrences (fun i => (kept i).toFinset) v).card ≤ D := by
    have mono : (occurrences (fun i => (kept i).toFinset) v).card ≤
        (occurrences (fun i => (clipped i).toFinset) v).card := by
      apply card_le_card
      intro i on
      simp only [mem_occurrences, List.mem_toFinset] at on ⊢
      exact (sub i).subset on
    exact mono.trans ((counts v).trans_le (min_le_left _ _))
  exact regularization_list_frozen_half_five_of_rounded_aligned_row_slack
    kept keptSimple keptFree unique hn hp dense long few degree keptLower keptUpper

/-- Rounded row concentration for distinct nonempty input and output rows. -/
theorem regularization_literal_frozen_half_five_of_rounded_concentrated_rows {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (heavy : Finset (Fin p)) (few : 2 * heavy.card ≤ p)
    (concentrated : let M := ∑ i, (rows i).length
      5 * M ≤ 6 * (∑ v, min (4 * M / n) (heavy ∩ occurrences (fun i => (rows i).toFinset) v).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 184 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 184) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_rounded_concentrated_rows rows
        (fun i => (valid i).2) free hn hp dense long heavy few concentrated)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
