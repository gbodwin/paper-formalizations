import OnlineReachabilityPreservers.HalfSixCommonRowPhaseMean

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- The exact sum of the raw occupied-support peeling fees and the
prescribed mask cardinalities over one full cycle of rotated phases. -/
noncomputable def halfSixRotatedRoundedPhaseDebit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (D : ℕ) (origin : Fin r → Fin L) : ℕ :=
  (∑ s : Fin L, (halfSixJointPhaseMask rows (shiftedCommonHalfSixPhase origin s)).card) +
    L*(((D-1)/4)*(univ.biUnion fun i => (rows i).toFinset).card) +
    ((L-1)/4)*(∑ i, if rows i = [] then 0 else L+(rows i).length-1)

/-- The rounded charge written in terms of rank interval unions at
each incidence and the exact support charges. -/
noncomputable def halfSixRotatedRoundedRankDebit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (D : ℕ) (origin : Fin r → Fin L) : ℕ :=
  halfSixRotatedEndpointDebit rows origin +
    L*(((D-1)/4)*(univ.biUnion fun i => (rows i).toFinset).card) +
    ((L-1)/4)*(∑ i, if rows i = [] then 0 else L+(rows i).length-1)

/-- The rank intervals give the same rounded charge as summing the
actual masks across the rotated phase cycle. -/
theorem halfSixRotatedRoundedPhaseDebit_eq_rank_debit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (D : ℕ) (origin : Fin r → Fin L) (positive : 0 < L) :
    halfSixRotatedRoundedPhaseDebit rows D origin = halfSixRotatedRoundedRankDebit rows D origin := by
  unfold halfSixRotatedRoundedPhaseDebit halfSixRotatedRoundedRankDebit
  rw [sum_halfSixJointPhaseMask_rotated_eq_endpoint_debit rows positive]

/-- Bound the rounded support and mask charge together over the
rotated phases. The support charges use the actual integer peeling
fees and the exact sum of the raw occupied row counts. -/
theorem regularization_list_output_average_half_six_of_rotated_rounded_charge
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (origin : Fin r → Fin L)
    (rowSupport : 3*(univ.filter fun i => rows i ≠ []).card ≤ p)
    (width : 3*(∑ i, (rows i).length) ≤ L*p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      L*M + retention*halfSixRotatedRoundedPhaseDebit rows D origin ≤ retention*(L*M)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let V := univ.biUnion fun i => (rows i).toFinset
  let Q (s : Fin L) :=
    occupiedShiftedHalfSixBlockCount rows L fun i => (shiftedCommonHalfSixPhase origin s i).val
  let E (s : Fin L) := (halfSixJointPhaseMask rows (shiftedCommonHalfSixPhase origin s)).card
  let cost (s : Fin L) := E s + ((D-1)/4)*V.card + ((L-1)/4)*Q s
  have counts : (∑ s, Q s) = ∑ i, if rows i = [] then 0 else L+(rows i).length-1 :=
    (sum_occupiedShiftedHalfSixBlockCount_rotated_common_offsets rows simple positive origin).trans
      (sum_occupiedShiftedHalfSixBlockCount_common_offsets rows simple positive)
  have total : (∑ s, cost s) = (∑ s, E s) +
      L*(((D-1)/4)*V.card) + ((L-1)/4)*(∑ s, Q s) := by
    simp only [cost,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    ring
  have input : L*M + retention*(∑ s, cost s) ≤ retention*(L*M) := by
    rw [total,counts]
    exact debit
  obtain ⟨s,_,smallest⟩ := exists_min_image univ cost ⟨(⟨0,positive⟩ : Fin L),mem_univ _⟩
  have best : L*cost s ≤ ∑ t, cost t := by
    calc
      _ = ∑ _ : Fin L, cost s := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
      _ ≤ _ := sum_le_sum smallest
  have feasible : M + retention*cost s ≤ retention*M := by
    apply Nat.le_of_mul_le_mul_left _ positive
    have scaled := Nat.mul_le_mul_left retention best
    nlinarith only [input,scaled]
  let offset := shiftedCommonHalfSixPhase origin s
  have support (i : Fin r) (v : Fin n) (on : v ∈ rows i) : v ∈ V :=
    mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr on⟩
  have rowFit := shiftedHalfSix_every_phase_fits_sparse_row_support rows simple positive offset rowSupport width
  obtain ⟨opposite,corners⟩ := halfSixJointPhaseMask_covers rows offset
  obtain ⟨v,vFits,q,qFits,clean,legal,safe,retains,upper,caps⟩ :=
    regularization_list_output_average_half_six_of_shifted_contiguous_cover_rounded
      rows simple half (fun i => (offset i).val) positive rowFit V support degree
      (halfSixJointPhaseMask rows offset) opposite corners
  have base : M ≤ (∑ i, (clean i).length) + cost s := retains
  have scaled := Nat.mul_le_mul_left retention base
  have enough : M ≤ retention*(∑ i, (clean i).length) := by
    nlinarith only [scaled,feasible]
  exact ⟨v,vFits,q,qFits,clean,legal,safe,enough,upper,caps⟩

/-- The sparse aligned rectangle can directly use the rounded debit
at any chosen row origins and retention factor. -/
theorem exists_aligned_half_six_sparse_rectangle_with_rotated_rounded_charge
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
      ∀ (origin : Fin p → Fin L) (retention : ℕ),
        L*mass+retention*halfSixRotatedRoundedPhaseDebit rows D origin ≤ retention*(L*mass) →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ (529*retention)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,degrees,rowSupport,width,_⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_startup_debits paths simple half largeN largeP denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro origin retention debit
  obtain ⟨v,vFits,q,qFits,clean,legal,cleanSafe,keeps,inside,caps⟩ :=
    regularization_list_output_average_half_six_of_rotated_rounded_charge
      rows valid safe positive origin rowSupport width degrees debit
  have retained := lower.trans (Nat.mul_le_mul_left 529 keeps)
  rw [← Nat.mul_assoc] at retained
  exact ⟨v,vFits.trans fit,q,qFits,clean,legal,cleanSafe,retained,inside.trans upper,caps⟩

/-- The same rounded condition gives distinct nonempty output under
the inherited literal count bound. -/
theorem exists_aligned_half_six_sparse_rectangle_with_rotated_rounded_charge_and_literal_output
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
      ∀ (origin : Fin p → Fin L) (retention : ℕ),
        L*mass+retention*halfSixRotatedRoundedPhaseDebit rows D origin ≤ retention*(L*mass) →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ (18*(529*retention))*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_rotated_rounded_charge paths simple half
      largeN largeP denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro origin retention debit
  obtain ⟨v,vFits,q,qFits,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 529*retention) (by decide) (by omega) (by omega) (by omega) (by omega)
      pCap (output origin retention debit)
  exact ⟨v,vFits,q,qFits,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

end OnlineReachabilityPreservers
