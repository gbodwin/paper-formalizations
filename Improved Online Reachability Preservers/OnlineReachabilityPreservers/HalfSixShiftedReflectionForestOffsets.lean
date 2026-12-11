import Mathlib.Combinatorics.SimpleGraph.Acyclic
import OnlineReachabilityPreservers.HalfSixCommonRowPhaseMean
import OnlineReachabilityPreservers.HalfSixShiftedOppositeReflection

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- In an order with at most one earlier neighbor per row, the
two signs and a prescribed sum of origins can be assigned recursively. -/
theorem exists_signed_origins_of_unique_earlier_neighbor {r L : ℕ}
    (positive : 0 < L) (edge : Fin r → Fin r → Prop) (target : Fin r → Fin r → Fin L)
    (unique : ∀ j i k, i < j → k < j → edge i j → edge k j → i = k) :
    ∃ origin : Fin r → Fin L, ∃ sign : Fin r → Bool,
      ∀ i j, i < j → edge i j →
        sign i ≠ sign j ∧ ((origin i).val + (origin j).val) % L = (target i j).val := by
  induction r with
  | zero =>
      exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
  | succ r ih =>
      let last := Fin.last r
      have inherited : ∀ j i k : Fin r, i < j → k < j →
          edge i.castSucc j.castSucc → edge k.castSucc j.castSucc → i = k := by
        intro j i k iLt kLt a b
        exact Fin.castSucc_injective _ (unique j.castSucc i.castSucc k.castSucc iLt kLt a b)
      obtain ⟨origin, sign, assigned⟩ := ih (fun i j => edge i.castSucc j.castSucc)
        (fun i j => target i.castSucc j.castSucc) inherited
      have lastFit : ∃ d : Fin L × Bool, ∀ i : Fin r, edge i.castSucc last →
          sign i ≠ d.2 ∧ ((origin i).val + d.1.val) % L = (target i.castSucc last).val := by
        by_cases neighbor : ∃ i : Fin r, edge i.castSucc last
        · obtain ⟨k, on⟩ := neighbor
          let value := (target k.castSucc last).val
          let shift := (value + L - (origin k).val) % L
          refine ⟨(⟨shift, Nat.mod_lt _ positive⟩, !(sign k)), ?_⟩
          intro i linked
          have same : i = k := Fin.castSucc_injective _
            (unique last i.castSucc k.castSucc (Fin.castSucc_lt_last i) (Fin.castSucc_lt_last k) linked on)
          subst i
          constructor
          · change sign k ≠ !(sign k)
            cases sign k <;> decide
          · change ((origin k).val + (value + L - (origin k).val) % L) % L = value
            have lower := (origin k).isLt
            have fit := (target k.castSucc last).isLt
            rw [Nat.add_mod_mod]
            rw [show (origin k).val + (value + L - (origin k).val) = value + L by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt fit]
        · exact ⟨(⟨0, positive⟩, false), fun i on => (neighbor ⟨i, on⟩).elim⟩
      obtain ⟨d, rule⟩ := lastFit
      refine ⟨Fin.lastCases d.1 origin, Fin.lastCases d.2 sign, ?_⟩
      intro i j
      revert i
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · exact fun lt _ => (lt_irrefl _ lt).elim
        · intro _ on
          simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using rule i on
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · exact fun lt _ => (not_lt_of_ge (Fin.le_last _) lt).elim
        · intro ordered on
          simp only [Fin.lastCases_castSucc]
          exact assigned i j ordered on


/-- Two rows admit an opposite comparison when two of their
common labels occur in opposite orders. -/
def HalfSixOppositeRows {n r : ℕ} (rows : Fin r → List (Fin n)) (i j : Fin r) : Prop :=
  ∃ x y, Before rows i x y ∧ Before rows j y x

private theorem halfSixOppositeRows_symm {n r : ℕ} {rows : Fin r → List (Fin n)} {i j : Fin r}
    (opposite : HalfSixOppositeRows rows i j) : HalfSixOppositeRows rows j i := by
  obtain ⟨x, y, forward, reverse⟩ := opposite
  exact ⟨y, x, reverse, forward⟩

/-- In an order with at most one earlier opposite neighbor, a constant
reflected rank sum on each neighboring pair yields compatible signs
and origins for every positive block width. -/
theorem exists_halfSixOppositeReflectionAligned_of_unique_earlier_neighbor {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L)
    (unique : ∀ j i k, i < j → k < j → HalfSixOppositeRows rows i j → HalfSixOppositeRows rows k j → i = k)
    (reflected : ∀ i j, i < j → ∃ h : ℕ, ∀ x y, Before rows i x y → Before rows j y x →
      (rows i).idxOf x + (rows j).idxOf x = h ∧ (rows i).idxOf y + (rows j).idxOf y = h) :
    ∃ origin : Fin r → Fin L, ∃ sign : Fin r → Bool, HalfSixOppositeReflectionAligned rows origin sign := by
  classical
  let h (i j : Fin r) := if ordered : i < j then (reflected i j ordered).choose else 0
  let target (i j : Fin r) : Fin L :=
    ⟨(L - 1 + L - (h i j) % L) % L, Nat.mod_lt _ positive⟩
  obtain ⟨origin, sign, assigned⟩ :=
    exists_signed_origins_of_unique_earlier_neighbor positive (HalfSixOppositeRows rows) target unique
  refine ⟨origin, sign, ?_⟩
  have earlier (i j : Fin r) (x y : Fin n) (ordered : i < j)
      (forward : Before rows i x y) (reverse : Before rows j y x) :
      sign i ≠ sign j ∧
      (rows i).idxOf x + (rows j).idxOf x = (rows i).idxOf y + (rows j).idxOf y ∧
      ((rows i).idxOf x + (origin i).val + ((rows j).idxOf x + (origin j).val)) % L = L - 1 := by
    have ranks : (rows i).idxOf x + (rows j).idxOf x = h i j ∧
        (rows i).idxOf y + (rows j).idxOf y = h i j := by
      simpa only [h, dite_eq_left ordered] using (reflected i j ordered).choose_spec x y forward reverse
    obtain ⟨signed, modular⟩ := assigned i j ordered ⟨x, y, forward, reverse⟩
    refine ⟨signed, ranks.1.trans ranks.2.symm, ?_⟩
    calc
      _ = (h i j + ((origin i).val + (origin j).val)) % L := by
        rw [← ranks.1]
        congr 1
        ac_rfl
      _ = ((h i j) % L + (L - 1 + L - (h i j) % L)) % L := by
        rw [← Nat.mod_add_mod, ← Nat.add_mod_mod, modular]
        dsimp only [target]
        rw [Nat.add_mod_mod]
      _ = L - 1 := by
        have fit := Nat.mod_lt (h i j) positive
        rw [show (h i j) % L + (L - 1 + L - (h i j) % L) = (L - 1) + L by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show L - 1 < L by omega)]
  intro i j x y apart forward reverse
  rcases lt_or_gt_of_ne apart with ordered | ordered
  · exact earlier i j x y ordered forward reverse
  · obtain ⟨signed, rank, residue⟩ := earlier j i y x ordered reverse forward
    refine ⟨signed.symm, ?_, ?_⟩
    · simpa only [Nat.add_comm] using rank.symm
    · have raw : (rows i).idxOf x + (rows j).idxOf x =
          (rows j).idxOf y + (rows i).idxOf y := by
        rw [rank, Nat.add_comm]
      calc
        _ = ((rows i).idxOf x + (rows j).idxOf x + ((origin j).val + (origin i).val)) % L := by
          congr 1
          ac_rfl
        _ = ((rows j).idxOf y + (origin j).val + ((rows i).idxOf y + (origin i).val)) % L := by
          rw [raw]
          congr 1
          ac_rfl
        _ = _ := residue


/-- The auxiliary order for assigning signs and origins can differ
from the arrival order of the original rows. -/
theorem exists_halfSixOppositeReflectionAligned_of_neighbor_order {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L) (order : Equiv.Perm (Fin r))
    (unique : ∀ j i k, i < j → k < j →
      HalfSixOppositeRows rows (order i) (order j) → HalfSixOppositeRows rows (order k) (order j) → i = k)
    (reflected : ∀ i j, i < j → ∃ h : ℕ, ∀ x y,
      Before rows (order i) x y → Before rows (order j) y x →
      (rows (order i)).idxOf x + (rows (order j)).idxOf x = h ∧
        (rows (order i)).idxOf y + (rows (order j)).idxOf y = h) :
    ∃ origin : Fin r → Fin L, ∃ sign : Fin r → Bool, HalfSixOppositeReflectionAligned rows origin sign := by
  let orderedRows i := rows (order i)
  obtain ⟨origin, sign, reflectedAll⟩ :=
    exists_halfSixOppositeReflectionAligned_of_unique_earlier_neighbor
      orderedRows positive unique reflected
  refine ⟨origin ∘ order.symm, sign ∘ order.symm, ?_⟩
  intro i j x y apart forward reverse
  have before_i : Before orderedRows (order.symm i) x y := by
    simpa only [SourceAudit.BeforeIn, orderedRows, Equiv.apply_symm_apply] using forward
  have before_j : Before orderedRows (order.symm j) y x := by
    simpa only [SourceAudit.BeforeIn, orderedRows, Equiv.apply_symm_apply] using reverse
  have aligned := reflectedAll (order.symm i) (order.symm j) x y
    (order.symm.injective.ne apart) before_i before_j
  simpa only [Function.comp_apply, orderedRows, Equiv.apply_symm_apply] using aligned


private theorem exists_at_most_one_neighbor_of_acyclic {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (acyclic : G.IsAcyclic) :
    ∃ v, ∀ i j, G.Adj i v → G.Adj j v → i = j := by
  obtain ⟨u, v, p, path, longest⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨u, ?_⟩
  have same (w : V) (adj : G.Adj w u) : w = p.snd := by
    apply acyclic.eq_snd_of_adj_start path adj.symm
    have noExtension : ¬ (p.cons adj).IsPath := by
      intro extended
      have longer := longest w v (p.cons adj) extended
      simp [SimpleGraph.Walk.length_cons] at longer
    grind [SimpleGraph.Walk.IsPath.cons]
  exact fun i j first second => (same i first).trans (same j second).symm

private def extendOrder {r : ℕ} (order : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 1)) where
  toFun := Fin.lastCases (Fin.last r) (fun i => (order i).castSucc)
  invFun := Fin.lastCases (Fin.last r) (fun i => (order.symm i).castSucc)
  left_inv i := by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  right_inv i := by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- Remove a vertex with at most one neighbor, order the remaining
vertices recursively, and put the removed vertex last. -/
theorem exists_neighbor_order_of_acyclic {r : ℕ} (G : SimpleGraph (Fin r)) (acyclic : G.IsAcyclic) :
    ∃ order : Equiv.Perm (Fin r), ∀ j i k, i < j → k < j →
      G.Adj (order i) (order j) → G.Adj (order k) (order j) → i = k := by
  classical
  induction r with
  | zero => exact ⟨Equiv.refl _, fun j => Fin.elim0 j⟩
  | succ r ih =>
      obtain ⟨leaf, few⟩ := exists_at_most_one_neighbor_of_acyclic G acyclic
      let swap := Equiv.swap (Fin.last r) leaf
      let embed : Fin r ↪ Fin (r + 1) :=
        ⟨fun i => swap i.castSucc, swap.injective.comp (Fin.castSucc_injective _)⟩
      obtain ⟨order, rules⟩ := ih (G.comap embed) (acyclic.of_comap embed)
      let result := (extendOrder order).trans swap
      have atLast : result (Fin.last r) = leaf := by
        simp [result, extendOrder, swap]
      have earlier (i : Fin r) : result i.castSucc = embed (order i) := by
        simp [result, extendOrder, embed]
      refine ⟨result, ?_⟩
      intro j i k
      revert i k
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro i k _ _ first second
        apply result.injective
        rw [atLast] at first second
        exact few (result i) (result k) first second
      · intro i k
        refine Fin.lastCases ?_ (fun i => ?_) i
        · exact fun out _ _ _ => (not_lt_of_ge (Fin.le_last _) out).elim
        · refine Fin.lastCases ?_ (fun k => ?_) k
          · exact fun _ out _ _ => (not_lt_of_ge (Fin.le_last _) out).elim
          · intro beforeI beforeK first second
            rw [earlier, earlier] at first second
            exact congrArg Fin.castSucc (rules j i k beforeI beforeK first second)


/-- The graph whose vertices are rows and whose edges admit at least
one comparison in opposite orders. -/
def halfSixOppositeComparisonGraph {n r : ℕ} (rows : Fin r → List (Fin n)) : SimpleGraph (Fin r) where
  Adj i j := i ≠ j ∧ HalfSixOppositeRows rows i j
  symm := ⟨fun _ _ ⟨apart, on⟩ => ⟨apart.symm, halfSixOppositeRows_symm on⟩⟩
  loopless := ⟨fun _ on => on.1 rfl⟩

/-- On an acyclic row graph, a constant reflected rank sum for each
opposite row pair gives a compatible choice for every block width. -/
theorem exists_halfSixOppositeReflectionAligned_of_acyclic {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L)
    (acyclic : (halfSixOppositeComparisonGraph rows).IsAcyclic)
    (reflected : ∀ i j, i ≠ j → ∃ h : ℕ, ∀ x y, Before rows i x y → Before rows j y x →
      (rows i).idxOf x + (rows j).idxOf x = h ∧ (rows i).idxOf y + (rows j).idxOf y = h) :
    ∃ origin : Fin r → Fin L, ∃ sign : Fin r → Bool, HalfSixOppositeReflectionAligned rows origin sign := by
  obtain ⟨order, unique⟩ := exists_neighbor_order_of_acyclic (halfSixOppositeComparisonGraph rows) acyclic
  apply exists_halfSixOppositeReflectionAligned_of_neighbor_order rows positive order
  · intro j i k iLt kLt first second
    exact unique j i k iLt kLt ⟨order.injective.ne iLt.ne, first⟩ ⟨order.injective.ne kLt.ne, second⟩
  · intro i j ordered
    exact reflected (order i) (order j) (order.injective.ne ordered.ne)


/-- A bound on the total erasures over a finite cycle of fitted
shifted covers gives an average debit with fixed rounded fees. -/
theorem regularization_list_output_average_half_six_of_shifted_cover_sum
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (phase : Fin L → Fin r → Fin L) (masks : Fin L → Finset (Fin r × Fin n)) (E : ℕ)
    (covers : ∀ s, HalfSixJointPhaseCover rows (phase s) (masks s))
    (erasures : (∑ s : Fin L, (masks s).card) ≤ E)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
  have fits (s : Fin L) :
      (maskedShiftedHalfSixOccupied rows (L := L) (fun i => (phase s i).val) (masks s)).card ≤ p :=
    (maskedShiftedHalfSixOccupied_card_le_raw rows _ (masks s)).trans
      (shiftedHalfSix_every_phase_fits_sparse_row_support rows simple positive (phase s) rowSupport mass)
  have cost (s : Fin L) :
      (halfSixMinimumAdaptiveFittingCharge rows p (phase s) : ℚ) ≤ ((masks s).card : ℚ) + (C : ℚ) := by
    have minimum := halfSixMinimumAdaptiveFittingCharge_le rows p (phase s) (covers s) (fits s)
    have fixed := halfSixAdaptiveSurvivingCharge_le_fixed rows simple positive (phase s) (masks s) degree
    have labelFit : (maskedShiftedHalfSixVertices rows (L := L) (fun i => (phase s i).val)
        (masks s)).card ≤ n := by
      exact (card_le_univ (maskedShiftedHalfSixVertices rows (L := L) (fun i => (phase s i).val)
        (masks s))).trans_eq (Fintype.card_fin n)
    have fees := Nat.add_le_add (Nat.mul_le_mul_left ((D - 1) / 4) labelFit)
      (Nat.mul_le_mul_left ((L - 1) / 4) (fits s))
    rw [← Nat.cast_add]
    exact_mod_cast (minimum.trans fixed).trans
      (show halfSixCoverSurvivingSupportCharge rows D (phase s) (masks s) ≤
        (masks s).card + C by unfold halfSixCoverSurvivingSupportCharge C; omega)
  have phases : (univ : Finset (Fin L)).Nonempty := ⟨⟨0, positive⟩, mem_univ _⟩
  have mean := Finset.expect_le_expect (s := (univ : Finset (Fin L))) (fun s _ => cost s)
  rw [Finset.expect_add_distrib, Finset.expect_const phases] at mean
  have maskMean : (𝔼 s : Fin L, ((masks s).card : ℚ)) ≤ (E : ℚ) / L := by
    rw [Fintype.expect_eq_sum_div_card, ← Nat.cast_sum, Fintype.card_fin]
    exact div_le_div_of_nonneg_right (by exact_mod_cast erasures) (Nat.cast_nonneg L)
  have comparison := mean.trans (add_le_add maskMean (le_refl (C : ℚ)))
  obtain ⟨s, _, cheap⟩ := exists_le_of_expect_le phases comparison
  apply regularization_list_output_average_half_six_of_minimum_adaptive_charge rows simple half
    {phase s} (singleton_nonempty _)
  rw [Finset.expect_singleton]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left cheap (Nat.cast_nonneg retention)) (M : ℚ)).trans debit

/-- A sparse row support and a debit estimated from the original
degree bound and exact boundary cost suffice for the acyclic case. -/
theorem regularization_list_output_average_half_six_of_acyclic_reflection
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L) (span : ℕ)
    (acyclic : (halfSixOppositeComparisonGraph rows).IsAcyclic)
    (reflected : ∀ i j, i ≠ j → ∃ h : ℕ, ∀ x y, Before rows i x y → Before rows j y x →
      (rows i).idxOf x + (rows j).idxOf x = h ∧ (rows i).idxOf y + (rows j).idxOf y = h)
    (short : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf y - (rows i).idxOf x ≤ span)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := ∑ i, let clipped := min (min L span) (rows i).length
        clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨origin, sign, aligned⟩ := exists_halfSixOppositeReflectionAligned_of_acyclic
    rows positive acyclic reflected
  let phase := shiftedSignedCommonHalfSixPhase origin sign
  let masks s := halfSixShiftedBoundarySeed rows (phase s) span
  refine regularization_list_output_average_half_six_of_shifted_cover_sum rows simple half positive
    phase masks _ (fun s => halfSixJointPhaseCover_of_signed_reflection_and_short_corners rows origin sign
      s span aligned short) ?_ rowSupport mass degree debit
  change (∑ s : Fin L, (halfSixShiftedBoundarySeed rows (phase s) span).card) ≤ _
  rw [sum_halfSixSignedBoundarySeed_card_eq_common,
    sum_halfSixShiftedBoundarySeed_card_eq_row_lengths rows simple origin positive span]

end OnlineReachabilityPreservers
