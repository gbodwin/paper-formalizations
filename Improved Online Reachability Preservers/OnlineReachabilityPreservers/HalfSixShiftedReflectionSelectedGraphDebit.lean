import OnlineReachabilityPreservers.HalfSixShiftedReflectionCyclePotentials
import OnlineReachabilityPreservers.HalfSixShiftedReflectionExceptionDebit

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- Every comparison has at most its number of crossing phases and
the reverse's number of surviving phases available simultaneously. -/
theorem commonPhaseCrossingOnlyCount_le_marginals {L a b c d : ℕ}
    (positive : 0 < L) (forward : a ≤ b) (reverse : c ≤ d) :
    commonPhaseCrossingOnlyCount L a b c d ≤ min (min L (b - a)) (L - min L (d - c)) := by
  have bound := phasedComparison_crossing_only_count_le positive forward reverse
  rw [phasedComparison_crossing_only_count positive forward reverse] at bound
  split at bound
  · exact bound.trans (le_min (Nat.sub_le _ _)
      (Nat.sub_le_sub_right (min_le_left _ _) _))
  · exact bound

/-- An offset-independent upper bound on the exceptional comparison
charge for an oriented pair of comparisons. -/
def halfSixOppositePairMarginalDebit {n r : ℕ} (rows : Fin r → List (Fin n)) (L : ℕ)
    (pair : Fin r × Fin r × Fin n × Fin n) : ℕ :=
  let ⟨i, j, x, y⟩ := pair
  min (min L ((rows i).idxOf y - (rows i).idxOf x)) (L - min L ((rows j).idxOf x - (rows j).idxOf y))

theorem halfSixSignedOppositePairDebitOn_le_marginals {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (positive : 0 < L)
    {cases : Finset (Fin r × Fin r × Fin n × Fin n)} (inside : cases ⊆ halfSixSignedOppositeCases rows) :
    halfSixSignedOppositePairDebitOn rows origin sign cases ≤
      ∑ pair ∈ cases, halfSixOppositePairMarginalDebit rows L pair := by
  unfold halfSixSignedOppositePairDebitOn halfSixOppositePairMarginalDebit
  apply sum_le_sum
  rintro ⟨i, j, x, y⟩ on
  have valid : (i, j, x, y) ∈ halfSixSignedOppositeCases rows := inside on
  obtain ⟨_, forward, reverse⟩ := (mem_filter.mp valid).2
  have first := signedComparisonPositiveRanks_ordered (origin i) (sign i) forward.2.2.le
  have second := signedComparisonPositiveRanks_ordered (origin j) (sign j) reverse.2.2.le
  simpa only [signedComparisonPositiveRanks_span] using
    commonPhaseCrossingOnlyCount_le_marginals positive first second

/-- The selected graph certifies pairs that the band can handle;
pairs outside it are charged by their marginal counts. -/
noncomputable def halfSixSelectedGraphRepairDebit {n r : ℕ} (rows : Fin r → List (Fin n))
    (selected : SimpleGraph (Fin r)) (L T span : ℕ) : ℕ :=
  (∑ i, let clipped := min (min L span) (rows i).length
    clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
    halfSixSignedLongCornerDebit rows L span +
    min L (2 * T) * (∑ i, (rows i).length) +
    ∑ pair ∈ (halfSixSignedOppositeCases rows).filter (fun e => ¬ selected.Adj e.1 e.2.1),
      halfSixOppositePairMarginalDebit rows L pair

theorem halfSixExceptionalRepairDebit_le_selected_graph {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (positive : 0 < L)
    (selected : SimpleGraph (Fin r)) (T span : ℕ)
    (handled : ∀ pair ∈ halfSixSignedOppositeCases rows, selected.Adj pair.1 pair.2.1 →
      halfSixOppositeCaseFitsBand rows origin sign T pair) :
    halfSixExceptionalRepairDebit rows origin sign T span ≤ halfSixSelectedGraphRepairDebit rows selected L T span := by
  have bandMass : (∑ i, (halfSixBandLimitedRows rows origin sign T i).length) ≤ ∑ i, (rows i).length := by
    exact sum_le_sum fun i _ => halfSixRowsForBand_length_le rows _ i
  have opposites : halfSixSignedOppositePairDebitOn rows origin sign
      (halfSixExceptionalOppositeCases rows origin sign T) ≤
        ∑ pair ∈ (halfSixSignedOppositeCases rows).filter (fun e => ¬ selected.Adj e.1 e.2.1),
          halfSixOppositePairMarginalDebit rows L pair := by
    refine (halfSixSignedOppositePairDebitOn_le_marginals rows origin sign positive (filter_subset _ _)).trans ?_
    apply sum_le_sum_of_subset
    intro pair on
    obtain ⟨actual, bad⟩ := mem_filter.mp on
    exact mem_filter.mpr ⟨actual, fun selectedHere => bad (handled pair actual selectedHere)⟩
  unfold halfSixExceptionalRepairDebit halfSixSelectedGraphRepairDebit
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ bandMass) _) opposites


/-- An aligned reflected center certifies a chosen opposite comparison. -/
theorem halfSixOppositeCaseFitsBand_of_reflected_centers {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (positive : 0 < L) (selected : SimpleGraph (Fin r)) (T : ℕ) (center : Fin r → Fin r → ℕ)
    (different : ∀ i j, selected.Adj i j → sign i ≠ sign j)
    (near : ∀ i j, selected.Adj i j → ∀ x, x ∈ rows i → x ∈ rows j →
      center i j ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
        (rows i).idxOf x + (rows j).idxOf x ≤ center i j + T)
    (rules : ∀ i j, selected.Adj i j →
      (↑(origin i).val : ZMod L) + ↑(origin j).val = -((center i j : ZMod L) + 1)) :
    ∀ pair ∈ halfSixSignedOppositeCases rows, selected.Adj pair.1 pair.2.1 →
      halfSixOppositeCaseFitsBand rows origin sign T pair := by
  rintro ⟨i, j, x, y⟩ actual linked
  obtain ⟨_, forward, reverse⟩ := (mem_filter.mp actual).2
  let h := center i j + ((origin i).val + (origin j).val)
  have modulus : h % L = L - 1 := phaseOriginRank_residue positive (rules i j linked)
  have first := (near i j linked x forward.1 reverse.2.1).1
  have second := (near i j linked y forward.2.1 reverse.1).2
  exact ⟨different i j linked, (exists_aligned_reflectionRank_iff positive).mp
    ⟨h, modulus, by dsimp only [h]; omega, by dsimp only [h]; omega⟩⟩

/-- Choose origins to handle the comparisons on a selected graph.
The sufficient debit for the other comparisons depends only on
their rank spans. -/
theorem exists_halfSixExceptionalRepairDebit_le_selected_graph {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L) (selected : SimpleGraph (Fin r)) (T span : ℕ)
    (sign : Fin r → Bool) (center : Fin r → Fin r → ℕ)
    (different : ∀ i j, selected.Adj i j → sign i ≠ sign j)
    (near : ∀ i j, selected.Adj i j → ∀ x, x ∈ rows i → x ∈ rows j →
      center i j ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
        (rows i).idxOf x + (rows j).idxOf x ≤ center i j + T)
    (closed : ∀ i (walk : selected.Walk i i),
      walk.phaseWeight (fun u v => phaseSignedValue (sign v) (-((center u v : ZMod L) + 1))) = 0) :
    ∃ origin : Fin r → Fin L,
      halfSixExceptionalRepairDebit rows origin sign T span ≤ halfSixSelectedGraphRepairDebit rows selected L T span := by
  obtain ⟨origin, rules⟩ := exists_phaseOrigins_of_closed_walks selected positive sign
    (fun u v => -((center u v : ZMod L) + 1)) different closed
  refine ⟨origin, halfSixExceptionalRepairDebit_le_selected_graph rows origin sign positive selected T span ?_⟩
  exact halfSixOppositeCaseFitsBand_of_reflected_centers rows origin sign positive selected T center
    different near rules


/-- The selected-graph cleaning criterion uses a budget calculated
before choosing origins for the signed shifts. -/
theorem regularization_list_output_average_half_six_of_selected_graph_debit
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (selected : SimpleGraph (Fin r)) (T span : ℕ)
    (sign : Fin r → Bool) (center : Fin r → Fin r → ℕ)
    (different : ∀ i j, selected.Adj i j → sign i ≠ sign j)
    (near : ∀ i j, selected.Adj i j → ∀ x, x ∈ rows i → x ∈ rows j →
      center i j ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
        (rows i).idxOf x + (rows j).idxOf x ≤ center i j + T)
    (closed : ∀ i (walk : selected.Walk i i),
      walk.phaseWeight (fun u v => phaseSignedValue (sign v) (-((center u v : ZMod L) + 1))) = 0)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := halfSixSelectedGraphRepairDebit rows selected L T span
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨origin, bound⟩ := exists_halfSixExceptionalRepairDebit_le_selected_graph rows positive selected
    T span sign center different near closed
  apply regularization_list_output_average_half_six_of_exceptional_repair_debit
    rows simple half positive origin sign T span rowSupport mass degree
  have mean : (halfSixExceptionalRepairDebit rows origin sign T span : ℚ) / L ≤
      (halfSixSelectedGraphRepairDebit rows selected L T span : ℚ) / L :=
    div_le_div_of_nonneg_right (by exact_mod_cast bound) (Nat.cast_nonneg L)
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add mean le_rfl)
    (Nat.cast_nonneg retention)) _).trans debit


/-- Symmetric modular edge sums on a finite acyclic graph always
admit oppositely signed labels. -/
theorem exists_phaseSignedLabels_of_acyclic {r L : ℕ} (selected : SimpleGraph (Fin r))
    (acyclic : selected.IsAcyclic) (positive : 0 < L) (value : Fin r → Fin r → ZMod L)
    (symmetric : ∀ i j, selected.Adj i j → value i j = value j i) :
    ∃ sign : Fin r → Bool, ∃ label : Fin r → ZMod L,
      ∀ i j, selected.Adj i j → sign i ≠ sign j ∧ label i + label j = value i j := by
  let : NeZero L := ⟨positive.ne'⟩
  obtain ⟨order, unique⟩ := exists_neighbor_order_of_acyclic selected acyclic
  let target i j : Fin L := ⟨(value (order i) (order j)).val, (value (order i) (order j)).val_lt⟩
  obtain ⟨origins, signs, conditions⟩ := exists_signed_origins_of_unique_earlier_neighbor positive
    (fun i j => selected.Adj (order i) (order j)) target unique
  let label (i : Fin r) : ZMod L := (origins i).val
  have earlier (i j : Fin r) (ordered : i < j) (on : selected.Adj (order i) (order j)) :
      signs i ≠ signs j ∧ label i + label j = value (order i) (order j) := by
    obtain ⟨different, modulo⟩ := conditions i j ordered on
    refine ⟨different, ?_⟩
    have residue : ((origins i).val + (origins j).val) ≡ (target i j).val [MOD L] :=
      modulo.trans (Nat.mod_eq_of_lt (target i j).isLt).symm
    have cast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr residue
    simpa only [label, target, Nat.cast_add, ZMod.natCast_zmod_val] using cast
  refine ⟨signs ∘ order.symm, label ∘ order.symm, ?_⟩
  intro i j linked
  have apart := order.symm.injective.ne (selected.ne_of_adj linked)
  rcases lt_or_gt_of_ne apart with ordered | ordered
  · have on : selected.Adj (order (order.symm i)) (order (order.symm j)) := by simpa using linked
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using earlier _ _ ordered on
  · have on : selected.Adj (order (order.symm j)) (order (order.symm i)) := by simpa using linked.symm
    obtain ⟨different, sum⟩ := earlier _ _ ordered on
    refine ⟨different.symm, ?_⟩
    rw [Function.comp_apply, Function.comp_apply, add_comm]
    simpa only [Equiv.apply_symm_apply, symmetric i j linked] using sum

/-- A selected forest with symmetric per-edge centers supplies the
signed shifts used by the selected-graph cleaning criterion. -/
theorem regularization_list_output_average_half_six_of_selected_forest_debit
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (selected : SimpleGraph (Fin r)) (acyclic : selected.IsAcyclic) (T span : ℕ)
    (center : Fin r → Fin r → ℕ) (symmetric : ∀ i j, selected.Adj i j → center i j = center j i)
    (near : ∀ i j, selected.Adj i j → ∀ x, x ∈ rows i → x ∈ rows j →
      center i j ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
        (rows i).idxOf x + (rows j).idxOf x ≤ center i j + T)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := halfSixSelectedGraphRepairDebit rows selected L T span
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  let value (i j : Fin r) : ZMod L := -((center i j : ZMod L) + 1)
  obtain ⟨sign, label, assigned⟩ := exists_phaseSignedLabels_of_acyclic selected acyclic positive value
    (fun i j linked => by simp [value, symmetric i j linked])
  have different i j linked := (assigned i j linked).1
  have loops := (exists_phaseLabels_with_edge_sums_iff selected sign value different).mp
    ⟨label, fun i j linked => (assigned i j linked).2⟩
  exact regularization_list_output_average_half_six_of_selected_graph_debit rows simple half positive
    selected T span sign center different near loops rowSupport mass degree debit

end OnlineReachabilityPreservers
