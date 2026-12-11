import OnlineReachabilityPreservers.HalfSixGroupedPhaseCharge

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- The rounded charge based on comparison pairs, scaled by another
factor of the width to clear the two independent probabilities. -/
noncomputable def halfSixGroupedRankRoundedDebit {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (D : ℕ) (fixed : Fin r → Fin L)
    (group : Fin r → Fin c) : ℕ :=
  halfSixGroupedRankPairDebit rows fixed group +
    L*(L*(((D-1)/4)*(univ.biUnion fun i => (rows i).toFinset).card) +
      ((L-1)/4)*(∑ i, if rows i = [] then 0 else L+(rows i).length-1))

theorem halfSixGroupedRoundedPhaseDebit_scaled_le_rank_debit {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (D : ℕ) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (positive : 0 < L) :
    L*halfSixGroupedRoundedPhaseDebit rows D fixed group ≤
      Fintype.card (Fin c → Fin L)*halfSixGroupedRankRoundedDebit rows D fixed group := by
  let N := Fintype.card (Fin c → Fin L)
  let M := ∑ p : Fin c → Fin L, (halfSixJointPhaseMask rows (groupedHalfSixPhase fixed group p)).card
  let P := halfSixGroupedRankPairDebit rows fixed group
  let fees := L*(((D-1)/4)*(univ.biUnion fun i => (rows i).toFinset).card) +
    ((L-1)/4)*(∑ i, if rows i = [] then 0 else L+(rows i).length-1)
  have nonempty : Nonempty (Fin c → Fin L) := ⟨fun _ => ⟨0,positive⟩⟩
  have Npos : 0 < N := Fintype.card_pos
  have compare := halfSixGroupedPhaseMean_le_rank_debit rows fixed group positive
  unfold halfSixGroupedPhaseMean at compare
  rw [Fintype.expect_eq_sum_div_card, ← Nat.cast_sum] at compare
  have mean : (M:ℚ)/N ≤ (P:ℚ)/((L:ℚ)*L) := compare
  have debit : M*(L*L) ≤ P*N := by
    exact_mod_cast (div_le_div_iff₀ (Nat.cast_pos.mpr Npos)
      (mul_pos (Nat.cast_pos.mpr positive) (Nat.cast_pos.mpr positive))).mp mean
  change L*(L*M+N*fees) ≤ N*(P+L*fees)
  calc
    _ = M*(L*L)+N*(L*fees) := by ring
    _ ≤ P*N+N*(L*fees) := Nat.add_le_add_right debit _
    _ = _ := by ring

theorem grouped_rounded_phase_bound_of_rank_debit {n r c L D retention : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c) (positive : 0 < L)
    (debit : let M := ∑ i, (rows i).length
      L*(L*M)+retention*halfSixGroupedRankRoundedDebit rows D fixed group ≤ retention*(L*(L*M))) :
    let M := ∑ i, (rows i).length
    let N := Fintype.card (Fin c → Fin L)
    N*(L*M)+retention*halfSixGroupedRoundedPhaseDebit rows D fixed group ≤ retention*(N*(L*M)) := by
  let M := ∑ i, (rows i).length
  let N := Fintype.card (Fin c → Fin L)
  have fees := halfSixGroupedRoundedPhaseDebit_scaled_le_rank_debit rows D fixed group positive
  have joint : L*(L*M)+retention*halfSixGroupedRankRoundedDebit rows D fixed group ≤ retention*(L*(L*M)) :=
    debit
  apply Nat.le_of_mul_le_mul_left _ positive
  calc
    _ = N*(L*(L*M))+retention*(L*halfSixGroupedRoundedPhaseDebit rows D fixed group) := by ring
    _ ≤ N*(L*(L*M))+retention*(N*halfSixGroupedRankRoundedDebit rows D fixed group) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left retention fees) _
    _ = N*(L*(L*M)+retention*halfSixGroupedRankRoundedDebit rows D fixed group) := by ring
    _ ≤ N*(retention*(L*(L*M))) := Nat.mul_le_mul_left _ joint
    _ = _ := by ring

/-- Comparison ranks suffice to certify the grouped cleaning bound. -/
theorem regularization_list_output_average_half_six_of_grouped_rank_charge
    {n p r c L D retention : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (rowSupport : 3*(univ.filter fun i => rows i ≠ []).card ≤ p)
    (width : 3*(∑ i, (rows i).length) ≤ L*p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      L*(L*M)+retention*halfSixGroupedRankRoundedDebit rows D fixed group ≤ retention*(L*(L*M))) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean :=
  regularization_list_output_average_half_six_of_grouped_rounded_charge rows simple half
    positive fixed group rowSupport width degree
    (grouped_rounded_phase_bound_of_rank_debit rows fixed group positive debit)

/-- The sparse aligned rectangle can use a certificate from the
comparison ranks and the chosen grouping. -/
theorem exists_aligned_half_six_sparse_rectangle_with_grouped_rank_charge
    {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let L := 4*mass/p
      let D := 4*mass/n
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      ∀ (c : ℕ) (fixed : Fin p → Fin L) (group : Fin p → Fin c) (retention : ℕ),
        L*(L*mass)+retention*halfSixGroupedRankRoundedDebit rows D fixed group ≤ retention*(L*(L*mass)) →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ (529*retention)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_grouped_rounded_charge paths simple half
      largeN largeP denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro c fixed group retention debit
  exact output c fixed group retention
    (grouped_rounded_phase_bound_of_rank_debit rows fixed group positive debit)

/-- The grouped comparison-rank certificate gives distinct nonempty
output under the inherited literal count condition. -/
theorem exists_aligned_half_six_sparse_rectangle_with_grouped_rank_charge_and_literal_output
    {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p) (pCap : p ≤ n^2)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let L := 4*mass/p
      let D := 4*mass/n
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      ∀ (c : ℕ) (fixed : Fin p → Fin L) (group : Fin p → Fin c) (retention : ℕ),
        L*(L*mass)+retention*halfSixGroupedRankRoundedDebit rows D fixed group ≤ retention*(L*(L*mass)) →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ (18*(529*retention))*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_grouped_rounded_charge_and_literal_output paths simple half
      largeN largeP pCap denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro c fixed group retention debit
  exact output c fixed group retention
    (grouped_rounded_phase_bound_of_rank_debit rows fixed group positive debit)

end OnlineReachabilityPreservers
