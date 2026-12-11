import Mathlib.Algebra.Group.Fin.Basic
import OnlineReachabilityPreservers.HalfSixRotatedRoundedCharge

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- Translate every phase in a profile by the same amount modulo the width. -/
theorem sum_shifted_common_phase_profiles {r L : ℕ} {A : Type*} [AddCommMonoid A]
    (phase : Fin L) (f : (Fin r → Fin L) → A) :
    (∑ origin : Fin r → Fin L, f (shiftedCommonHalfSixPhase origin phase)) = ∑ origin, f origin := by
  let _ : NeZero L := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt phase.isLt)⟩
  let e : (Fin r → Fin L) ≃ (Fin r → Fin L) := Equiv.addLeft (fun _ => phase)
  have translated (origin : Fin r → Fin L) : shiftedCommonHalfSixPhase origin phase = e origin := by
    rfl
  simp_rw [translated]
  exact e.sum_comp f

/-- Keep prescribed relative origins inside a group of rows while
allowing the entire group to translate together. -/
def groupedHalfSixPhase {r c L : ℕ} (fixed : Fin r → Fin L)
    (group : Fin r → Fin c) (offset : Fin c → Fin L) (i : Fin r) : Fin L :=
  ⟨((fixed i).val+(offset (group i)).val)%L, Nat.mod_lt _ (Nat.zero_lt_of_lt (fixed i).isLt)⟩

private theorem shiftedCommonHalfSixPhase_grouped {r c L : ℕ}
    (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (origin : Fin c → Fin L) (s : Fin L) :
    shiftedCommonHalfSixPhase (groupedHalfSixPhase fixed group origin) s =
      groupedHalfSixPhase fixed group (shiftedCommonHalfSixPhase origin s) := by
  funext i
  apply Fin.ext
  change (s.val+((fixed i).val+(origin (group i)).val)%L)%L =
    ((fixed i).val+(s.val+(origin (group i)).val)%L)%L
  simp only [Nat.add_mod_mod]
  congr 1
  omega

/-- Averaging a full common-phase cycle over all group origins recovers
the independent average across the groups. Relative origins of rows in
the same group stay fixed. -/
theorem sum_grouped_rotated_phase_cost {r c L : ℕ}
    (fixed : Fin r → Fin L) (group : Fin r → Fin c) (f : (Fin r → Fin L) → ℕ) :
    (∑ origin : Fin c → Fin L, ∑ s : Fin L,
      f (shiftedCommonHalfSixPhase (groupedHalfSixPhase fixed group origin) s)) =
      L*(∑ origin : Fin c → Fin L, f (groupedHalfSixPhase fixed group origin)) := by
  calc
    _ = ∑ s : Fin L, ∑ origin : Fin c → Fin L,
          f (groupedHalfSixPhase fixed group (shiftedCommonHalfSixPhase origin s)) := by
      simp_rw [shiftedCommonHalfSixPhase_grouped]
      exact sum_comm
    _ = ∑ _ : Fin L, ∑ origin : Fin c → Fin L, f (groupedHalfSixPhase fixed group origin) := by
      apply sum_congr rfl
      intro s _
      exact sum_shifted_common_phase_profiles s (fun o => f (groupedHalfSixPhase fixed group o))
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

/-- Some group origins attain at most the independent group-average
mask charge when their entire common-phase cycle is used. -/
theorem exists_grouped_rotated_phase_cost_le_mean {r c L : ℕ}
    (fixed : Fin r → Fin L) (group : Fin r → Fin c) (positive : 0 < L)
    (f : (Fin r → Fin L) → ℕ) :
    ∃ origin : Fin c → Fin L,
      Fintype.card (Fin c → Fin L) * (∑ s : Fin L,
        f (shiftedCommonHalfSixPhase (groupedHalfSixPhase fixed group origin) s)) ≤
      L*(∑ p : Fin c → Fin L, f (groupedHalfSixPhase fixed group p)) := by
  let cost (origin : Fin c → Fin L) :=
    ∑ s : Fin L, f (shiftedCommonHalfSixPhase (groupedHalfSixPhase fixed group origin) s)
  obtain ⟨origin,_,smallest⟩ := exists_min_image univ cost
    ⟨fun _ => ⟨0,positive⟩,mem_univ _⟩
  refine ⟨origin,?_⟩
  calc
    Fintype.card (Fin c → Fin L)*cost origin =
        ∑ _ : Fin c → Fin L, cost origin := by simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
    _ ≤ ∑ other, cost other := sum_le_sum smallest
    _ = _ := sum_grouped_rotated_phase_cost fixed group f

/-- The rounded charge averaged over independent translations of
the groups, scaled by the number of translations and the width. -/
noncomputable def halfSixGroupedRoundedPhaseDebit {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (D : ℕ) (fixed : Fin r → Fin L)
    (group : Fin r → Fin c) : ℕ :=
  let N := Fintype.card (Fin c → Fin L)
  L*(∑ p : Fin c → Fin L, (halfSixJointPhaseMask rows (groupedHalfSixPhase fixed group p)).card) +
    N*(L*(((D-1)/4)*(univ.biUnion fun i => (rows i).toFinset).card) +
      ((L-1)/4)*(∑ i, if rows i = [] then 0 else L+(rows i).length-1))

/-- An independent group-average bound supplies fixed row origins
whose complete common phase cycle meets the same rounded bound. -/
theorem exists_grouped_origin_fits_rotated_rounded_charge
    {n r c L D retention : ℕ} (rows : Fin r → List (Fin n))
    (positive : 0 < L) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (debit : let M := ∑ i, (rows i).length
      let N := Fintype.card (Fin c → Fin L)
      N*(L*M)+retention*halfSixGroupedRoundedPhaseDebit rows D fixed group ≤ retention*(N*(L*M))) :
    let M := ∑ i, (rows i).length
    ∃ origin : Fin c → Fin L,
      L*M+retention*halfSixRotatedRoundedPhaseDebit rows D (groupedHalfSixPhase fixed group origin) ≤
        retention*(L*M) := by
  let M := ∑ i, (rows i).length
  let N := Fintype.card (Fin c → Fin L)
  let f (phase : Fin r → Fin L) := (halfSixJointPhaseMask rows phase).card
  have nonempty : Nonempty (Fin c → Fin L) := ⟨fun _ => ⟨0,positive⟩⟩
  have Npos : 0 < N := Fintype.card_pos
  obtain ⟨origin,best⟩ := exists_grouped_rotated_phase_cost_le_mean fixed group positive f
  let selected := groupedHalfSixPhase fixed group origin
  have bound : N*halfSixRotatedRoundedPhaseDebit rows D selected ≤ halfSixGroupedRoundedPhaseDebit rows D fixed group := by
    unfold halfSixRotatedRoundedPhaseDebit halfSixGroupedRoundedPhaseDebit
    rw [Nat.add_assoc,Nat.mul_add]
    exact Nat.add_le_add_right best _
  have fits : L*M + retention*halfSixRotatedRoundedPhaseDebit rows D selected ≤ retention*(L*M) := by
    apply Nat.le_of_mul_le_mul_left _ Npos
    calc
      _ = N*(L*M)+retention*(N*halfSixRotatedRoundedPhaseDebit rows D selected) := by ring
      _ ≤ N*(L*M)+retention*halfSixGroupedRoundedPhaseDebit rows D fixed group :=
        Nat.add_le_add_left (Nat.mul_le_mul_left retention bound) _
      _ ≤ retention*(N*(L*M)) := debit
      _ = _ := by ring
  exact ⟨origin,fits⟩

/-- The rounded group-average charge supplies a common phase with
the original row and label budgets and all four output-average caps. -/
theorem regularization_list_output_average_half_six_of_grouped_rounded_charge
    {n p r c L D retention : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (rowSupport : 3*(univ.filter fun i => rows i ≠ []).card ≤ p)
    (width : 3*(∑ i, (rows i).length) ≤ L*p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let N := Fintype.card (Fin c → Fin L)
      N*(L*M) + retention*halfSixGroupedRoundedPhaseDebit rows D fixed group ≤ retention*(N*(L*M))) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨origin,fits⟩ := exists_grouped_origin_fits_rotated_rounded_charge rows positive fixed group debit
  exact regularization_list_output_average_half_six_of_rotated_rounded_charge rows simple half
    positive (groupedHalfSixPhase fixed group origin) rowSupport width degree fits

/-- The sparse rectangle can use a rounded charge averaged over
independent translations of any grouping of its rows. -/
theorem exists_aligned_half_six_sparse_rectangle_with_grouped_rounded_charge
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
        let N := Fintype.card (Fin c → Fin L)
        N*(L*mass)+retention*halfSixGroupedRoundedPhaseDebit rows D fixed group ≤ retention*(N*(L*mass)) →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ (529*retention)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_rotated_rounded_charge paths simple half
      largeN largeP denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro c fixed group retention
  dsimp only
  intro debit
  obtain ⟨origin,fits⟩ := exists_grouped_origin_fits_rotated_rounded_charge rows positive fixed group debit
  exact output (groupedHalfSixPhase fixed group origin) retention fits

/-- The rounded group-average bound also gives distinct nonempty
output under the inherited literal count condition. -/
theorem exists_aligned_half_six_sparse_rectangle_with_grouped_rounded_charge_and_literal_output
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
        let N := Fintype.card (Fin c → Fin L)
        N*(L*mass)+retention*halfSixGroupedRoundedPhaseDebit rows D fixed group ≤ retention*(N*(L*mass)) →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ (18*(529*retention))*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_rotated_rounded_charge_and_literal_output paths simple half
      largeN largeP pCap denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro c fixed group retention
  dsimp only
  intro debit
  obtain ⟨origin,fits⟩ := exists_grouped_origin_fits_rotated_rounded_charge rows positive fixed group debit
  exact output (groupedHalfSixPhase fixed group origin) retention fits

end OnlineReachabilityPreservers
