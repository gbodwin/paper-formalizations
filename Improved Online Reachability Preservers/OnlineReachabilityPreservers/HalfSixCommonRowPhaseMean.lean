import Mathlib.Algebra.Order.Floor.BigOperators
import OnlineReachabilityPreservers.HalfSixSparseRectangle

/-! Average the row count and the joint repair mask over the same row phase. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

private theorem sum_fin_add_div (a : ℕ) {L : ℕ} (positive : 0 < L) :
    (∑ s : Fin L, (a+s.val)/L) = a := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (a + k) / L)]
  exact_mod_cast (Int.sum_range_add_ediv (a : ℤ) positive)

/-- Summed over one full period of common offsets, a nonempty row
contributes the startup width plus its length minus one. -/
theorem sum_occupiedShiftedHalfSixBlockCount_common_offsets {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (positive : 0 < L) :
    (∑ s : Fin L, occupiedShiftedHalfSixBlockCount rows L (fun _ => s.val)) =
      ∑ i, if rows i = [] then 0 else L+(rows i).length-1 := by
  simp_rw [occupiedShiftedHalfSixBlockCount_eq_sum rows simple positive (fun _ => _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases empty : rows i = []
  · simp [empty]
  · simp only [ite_eq_right empty, sum_add_distrib, sum_fin_add_div _ positive, sum_const,
      nsmul_eq_mul, mul_one]
    rw [card_univ, Fintype.card_fin]
    change (rows i).length - 1 + L = L + (rows i).length - 1
    have nlen : 0 < (rows i).length := List.length_pos_iff.mpr empty
    omega

/-- The sum over all common offsets is bounded by the startup and
length charge of the unshifted split. -/
theorem sum_occupiedShiftedHalfSixBlockCount_common_offsets_le {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (positive : 0 < L) :
    (∑ s : Fin L, occupiedShiftedHalfSixBlockCount rows L (fun _ => s.val)) ≤
      L*(univ.filter fun i => rows i ≠ []).card + ∑ i, (rows i).length := by
  rw [sum_occupiedShiftedHalfSixBlockCount_common_offsets rows simple positive,card_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases empty : rows i = [] <;> simp [empty]

/-- Every offset assignment fits if its supported rows are at most
a third of the path budget and the width times that budget is at
least three times the mass. -/
theorem shiftedHalfSix_every_phase_fits_sparse_row_support {n p r L : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (positive : 0 < L)
    (offset : Fin r → Fin L) (support : 3*(univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3*(∑ i, (rows i).length) ≤ L*p) :
    occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) ≤ p := by
  apply Nat.le_of_mul_le_mul_left _ positive
  have bound : L*occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) ≤
      (2*L)*(univ.filter fun i => rows i ≠ []).card + ∑ i, (rows i).length := by
    rw [occupiedShiftedHalfSixBlockCount_eq_sum rows simple positive offset,mul_sum,card_filter]
    simp_rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases empty : rows i = []
    · simp [empty]
    · simp only [ite_eq_right empty,ite_eq_left empty,Nat.mul_add,Nat.mul_one]
      have count := Nat.div_mul_le_self ((rows i).length-1+(offset i).val) L
      rw [Nat.mul_comm] at count
      have small := (offset i).isLt
      omega
  have scaled := Nat.mul_le_mul_left L support
  nlinarith only [bound,scaled,mass]

private theorem exists_half_six_phase_with_joint_debit_of_row_sum {n r L D : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L)
    (offset : Fin L → Fin r → Fin L)
    (rowSum : (∑ s : Fin L, occupiedShiftedHalfSixBlockCount rows L (fun i => (offset s i).val)) ≤
      L*(univ.filter fun i => rows i ≠ []).card + ∑ i, (rows i).length)
    (support : let M := ∑ i, (rows i).length
      3*(D*(univ.biUnion fun i => (rows i).toFinset).card+
        L*(univ.filter fun i => rows i ≠ []).card+M) ≤ 11*M)
    (mask : 24*(∑ s : Fin L, (halfSixJointPhaseMask rows (offset s)).card) ≤
      L*(∑ i, (rows i).length)) :
    ∃ s : Fin L,
      6*(D*(univ.biUnion fun i => (rows i).toFinset).card+
        L*occupiedShiftedHalfSixBlockCount rows L (fun i => (offset s i).val))+
        24*(halfSixJointPhaseMask rows (offset s)).card ≤ 23*(∑ i, (rows i).length) := by
  let M := ∑ i, (rows i).length
  let V := (univ.biUnion fun i => (rows i).toFinset).card
  let R := (univ.filter fun i => rows i ≠ []).card
  let Q (s : Fin L) := occupiedShiftedHalfSixBlockCount rows L (fun i => (offset s i).val)
  let B (s : Fin L) := (halfSixJointPhaseMask rows (offset s)).card
  let cost (s : Fin L) := 6*(D*V+L*Q s)+24*B s
  have blocks : (∑ s, Q s) ≤ L*R+M := rowSum
  have total : (∑ s, cost s) ≤ L*(23*M) := by
    have split : (∑ s, cost s) = 6*(L*(D*V)+L*(∑ s, Q s))+24*(∑ s, B s) := by
      simp only [cost, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      ring
    rw [split]
    have scaled := Nat.mul_le_mul_left L blocks
    change 3*(D*V+L*R+M) ≤ 11*M at support
    have fee := Nat.mul_le_mul_left L support
    change 24*(∑ s, B s) ≤ L*M at mask
    nlinarith only [scaled, fee, mask]
  have nonempty : (univ : Finset (Fin L)).Nonempty := ⟨⟨0,positive⟩,mem_univ _⟩
  obtain ⟨s,_,minimizer⟩ := exists_min_image univ cost nonempty
  refine ⟨s,Nat.le_of_mul_le_mul_left ?_ positive⟩
  calc
    L*cost s = ∑ _ : Fin L, cost s := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    _ ≤ ∑ t : Fin L, cost t := sum_le_sum minimizer
    _ ≤ L*(23*M) := total

/-- One common offset fits the combined raw support and joint mask debit
whenever their totals across the offsets fit the same scaled bound. -/
theorem exists_common_half_six_phase_with_joint_debit {n r L D : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (positive : 0 < L)
    (support : let M := ∑ i, (rows i).length
      3*(D*(univ.biUnion fun i => (rows i).toFinset).card+
        L*(univ.filter fun i => rows i ≠ []).card+M) ≤ 11*M)
    (mask : 24*(∑ s : Fin L, (halfSixJointPhaseMask rows (fun _ => s)).card) ≤
      L*(∑ i, (rows i).length)) :
    ∃ s : Fin L,
      6*(D*(univ.biUnion fun i => (rows i).toFinset).card+
        L*occupiedShiftedHalfSixBlockCount rows L (fun _ => s.val))+
        24*(halfSixJointPhaseMask rows (fun _ => s)).card ≤ 23*(∑ i, (rows i).length) := by
  exact exists_half_six_phase_with_joint_debit_of_row_sum rows positive (fun s _ => s)
    (sum_occupiedShiftedHalfSixBlockCount_common_offsets_le rows simple positive) support mask

/-- Common phases give all four output-average caps when every raw split
fits and the summed joint mask meets the mean debit bound. -/
theorem regularization_list_output_average_half_six_of_mean_mask_debit {n p r L D : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (rowSupport : 3*(univ.filter fun i => rows i ≠ []).card ≤ p)
    (width : 3*(∑ i, (rows i).length) ≤ L*p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (support : let M := ∑ i, (rows i).length
      3*(D*(univ.biUnion fun i => (rows i).toFinset).card+
        L*(univ.filter fun i => rows i ≠ []).card+M) ≤ 11*M)
    (mask : 24*(∑ s : Fin L, (halfSixJointPhaseMask rows (fun _ => s)).card) ≤
      L*(∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 24*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨s,debit⟩ := exists_common_half_six_phase_with_joint_debit rows simple positive support mask
  exact regularization_list_output_average_half_six_of_joint_support_debit
    rows simple half (fun _ => s) positive
    (shiftedHalfSix_every_phase_fits_sparse_row_support rows simple positive (fun _ => s) rowSupport width)
    degree debit

/-- The row offset from one common phase and a fixed row origin. -/
def shiftedCommonHalfSixPhase {r L : ℕ} (origin : Fin r → Fin L)
    (common : Fin L) (i : Fin r) : Fin L :=
  ⟨((common.val+(origin i).val)%L), Nat.mod_lt _ (Nat.zero_lt_of_lt common.isLt)⟩

private theorem sum_shifted_common_phase {L : ℕ} {A : Type*} [AddCommMonoid A]
    (origin : Fin L) (f : Fin L → A) :
    (∑ s : Fin L, f ⟨(s.val+origin.val)%L,Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩) =
      ∑ s : Fin L, f s := by
  have positive := Nat.zero_lt_of_lt origin.isLt
  let rot (s : Fin L) : Fin L := ⟨(s.val+origin.val)%L,Nat.mod_lt _ positive⟩
  change (∑ s, f (rot s)) = ∑ s, f s
  apply sum_bij (fun s _ => rot s)
  · exact fun _ _ => mem_univ _
  · intro s _ t _ same
    have residues := congrArg Fin.val same
    change (s.val+origin.val)%L = (t.val+origin.val)%L at residues
    have cancel := Nat.ModEq.add_right_cancel' origin.val residues
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt t.isLt] using cancel)
  · intro s _
    let back := s.val+L-origin.val
    let t : Fin L := ⟨back%L,Nat.mod_lt _ positive⟩
    have sum : back+origin.val = s.val+L := by
      dsimp [back]
      have := origin.isLt
      omega
    refine ⟨t,mem_univ _,Fin.ext ?_⟩
    change ((back%L)+origin.val)%L = s.val
    rw [Nat.mod_add_mod,sum,Nat.add_mod_right,Nat.mod_eq_of_lt s.isLt]
  · exact fun _ _ => rfl

/-- Fixed row origins leave the sum of raw occupied pieces over common
phases equal to the sum when all origins are zero. -/
theorem sum_occupiedShiftedHalfSixBlockCount_rotated_common_offsets {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (positive : 0 < L)
    (origin : Fin r → Fin L) :
    (∑ s : Fin L, occupiedShiftedHalfSixBlockCount rows L (fun i => (shiftedCommonHalfSixPhase origin s i).val)) =
      ∑ s : Fin L, occupiedShiftedHalfSixBlockCount rows L (fun _ => s.val) := by
  simp_rw [occupiedShiftedHalfSixBlockCount_eq_sum rows simple positive]
  let count (i : Fin r) (s : Fin L) :=
    if rows i = [] then 0 else ((rows i).length-1+s.val)/L+1
  change (∑ s : Fin L, ∑ i, count i (shiftedCommonHalfSixPhase origin s i)) =
    ∑ s : Fin L, ∑ i, count i s
  calc
    _ = ∑ i, ∑ s : Fin L, count i (shiftedCommonHalfSixPhase origin s i) := sum_comm
    _ = ∑ i, ∑ s : Fin L, count i s := by
      apply sum_congr rfl
      intro i _
      exact sum_shifted_common_phase (origin i) (count i)
    _ = _ := sum_comm

/-- Fixed row origins permit a joint charge bound along a rotated
family of common phases. The total number of raw pieces is unchanged. -/
theorem exists_rotated_common_half_six_phase_with_joint_debit {n r L D : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (positive : 0 < L) (origin : Fin r → Fin L)
    (support : let M := ∑ i, (rows i).length
      3*(D*(univ.biUnion fun i => (rows i).toFinset).card+
        L*(univ.filter fun i => rows i ≠ []).card+M) ≤ 11*M)
    (mask : 24*(∑ s : Fin L, (halfSixJointPhaseMask rows (shiftedCommonHalfSixPhase origin s)).card) ≤
      L*(∑ i, (rows i).length)) :
    ∃ s : Fin L,
      6*(D*(univ.biUnion fun i => (rows i).toFinset).card+
        L*occupiedShiftedHalfSixBlockCount rows L (fun i => (shiftedCommonHalfSixPhase origin s i).val))+
        24*(halfSixJointPhaseMask rows (shiftedCommonHalfSixPhase origin s)).card ≤ 23*(∑ i, (rows i).length) := by
  apply exists_half_six_phase_with_joint_debit_of_row_sum rows positive
    (shiftedCommonHalfSixPhase origin) _ support mask
  exact (sum_occupiedShiftedHalfSixBlockCount_rotated_common_offsets rows simple positive origin).le.trans
    (sum_occupiedShiftedHalfSixBlockCount_common_offsets_le rows simple positive)

/-- Rotated common phases give all four caps under the same support
charges and the mask bound for the chosen row origins. -/
theorem regularization_list_output_average_half_six_of_rotated_mean_mask_debit {n p r L D : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L) (origin : Fin r → Fin L)
    (rowSupport : 3*(univ.filter fun i => rows i ≠ []).card ≤ p)
    (width : 3*(∑ i, (rows i).length) ≤ L*p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (support : let M := ∑ i, (rows i).length
      3*(D*(univ.biUnion fun i => (rows i).toFinset).card+
        L*(univ.filter fun i => rows i ≠ []).card+M) ≤ 11*M)
    (mask : 24*(∑ s : Fin L, (halfSixJointPhaseMask rows (shiftedCommonHalfSixPhase origin s)).card) ≤
      L*(∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 24*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨s,debit⟩ := exists_rotated_common_half_six_phase_with_joint_debit rows simple positive origin support mask
  exact regularization_list_output_average_half_six_of_joint_support_debit
    rows simple half (shiftedCommonHalfSixPhase origin s) positive
    (shiftedHalfSix_every_phase_fits_sparse_row_support rows simple positive (shiftedCommonHalfSixPhase origin s) rowSupport width)
    degree debit

/-- A sparse aligned rectangle can use any row origins whose rotated
common phases satisfy the mean mask charge. -/
theorem exists_aligned_half_six_sparse_rectangle_with_rotated_mean_mask_debit {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let L := 4*mass/p
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      ∀ origin : Fin p → Fin L,
        24*(∑ s : Fin L, (halfSixJointPhaseMask rows (shiftedCommonHalfSixPhase origin s)).card) ≤ L*mass →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ 12696*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨a,vertexFit,rows,lower,upper,positive,valid,allowed,degrees,rowSupport,width,startup⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_startup_debits paths simple half largeN largeP denseV denseR charge
  let M := ∑ i, (paths i).length
  let mass := ∑ i, (rows i).length
  let L := 4*mass/p
  let D := 4*mass/n
  have sourceSupport : (univ.biUnion fun i => (rows i).toFinset).card ≤ a := by
    simpa only [card_univ,Fintype.card_fin] using card_le_card (subset_univ (univ.biUnion fun i => (rows i).toFinset))
  have support : 3*(D*(univ.biUnion fun i => (rows i).toFinset).card+
      L*(univ.filter fun i => rows i ≠ []).card+mass) ≤ 11*mass :=
    (Nat.mul_le_mul_left 3 (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left D sourceSupport) _) _)).trans startup
  refine ⟨a,vertexFit,rows,lower,upper,positive,valid,allowed,?_⟩
  intro origin mask
  obtain ⟨v,vFits,q,qFits,clean,legal,cleanSafe,keeps,inside,caps⟩ :=
    regularization_list_output_average_half_six_of_rotated_mean_mask_debit
      rows valid allowed positive origin rowSupport width degrees support mask
  have keptMass : M ≤ 12696*(∑ i, (clean i).length) := by
    have scale := Nat.mul_le_mul_left 529 keeps
    exact lower.trans (scale.trans_eq (by ring))
  exact ⟨v,vFits.trans vertexFit,q,qFits,clean,legal,cleanSafe,keptMass,inside.trans upper,caps⟩

/-- The rotated mean mask condition also gives distinct nonempty
output under the literal count budget. -/
theorem exists_aligned_half_six_sparse_rectangle_with_rotated_mean_mask_and_literal_output {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p) (pCap : p ≤ n^2)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let L := 4*mass/p
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      ∀ origin : Fin p → Fin L,
        24*(∑ s : Fin L, (halfSixJointPhaseMask rows (shiftedCommonHalfSixPhase origin s)).card) ≤ L*mass →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ (18*12696)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_rotated_mean_mask_debit paths simple half largeN largeP denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro origin mask
  obtain ⟨v,vFits,q,qFits,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6) (retention := 12696)
      (by decide) (by omega) (by omega) (by omega) (by omega) pCap (output origin mask)
  exact ⟨v,vFits,q,qFits,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

/-- The sparse aligned rectangle can use a common phase selected by
the average joint-mask charge. The row count is averaged over the same
phases, so these two charges need no independence assumption. -/
theorem exists_aligned_half_six_sparse_rectangle_with_mean_mask_debit {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let L := 4*mass/p
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (24*(∑ s : Fin L, (halfSixJointPhaseMask rows (fun _ => s)).card) ≤ L*mass →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ 12696*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean) := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_rotated_mean_mask_debit paths simple half
      largeN largeP denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro mask
  let L := 4*(∑ i, (rows i).length)/p
  let origin (_ : Fin p) : Fin L := ⟨0,positive⟩
  have zero (s : Fin L) : shiftedCommonHalfSixPhase origin s = fun _ => s := by
    funext i
    apply Fin.ext
    simp [shiftedCommonHalfSixPhase,origin,Nat.mod_eq_of_lt s.isLt]
  apply output origin
  simp_rw [zero]
  exact mask

/-- Distinct nonempty outputs under the same mean mask condition. -/
theorem exists_aligned_half_six_sparse_rectangle_with_mean_mask_and_literal_output {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p) (pCap : p ≤ n^2)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let L := 4*mass/p
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (24*(∑ s : Fin L, (halfSixJointPhaseMask rows (fun _ => s)).card) ≤ L*mass →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ (18*12696)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean) := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_mean_mask_debit paths simple half largeN largeP denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro mask
  obtain ⟨v,vFits,q,qFits,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6) (retention := 12696)
      (by decide) (by omega) (by omega) (by omega) (by omega) pCap (output mask)
  exact ⟨v,vFits,q,qFits,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

/-- A sufficient bound on comparison ranks implies the common-phase mask
condition for the indexed sparse rectangle. -/
theorem exists_aligned_half_six_sparse_rectangle_with_common_rank_debit {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let L := 4*mass/p
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (24*halfSixCommonPhaseRankDebit rows L ≤ L*mass →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ 12696*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean) := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_mean_mask_debit paths simple half
      largeN largeP denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro debit
  exact output ((Nat.mul_le_mul_left 24 (sum_halfSixJointPhaseMask_common_le_rank_debit
    rows positive)).trans debit)

/-- The same comparison-rank bound gives distinct nonempty output under
the inherited literal budget condition. -/
theorem exists_aligned_half_six_sparse_rectangle_with_common_rank_debit_and_literal_output {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p) (pCap : p ≤ n^2)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let L := 4*mass/p
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (24*halfSixCommonPhaseRankDebit rows L ≤ L*mass →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ (18*12696)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean) := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_mean_mask_and_literal_output paths simple half
      largeN largeP pCap denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro debit
  exact output ((Nat.mul_le_mul_left 24 (sum_halfSixJointPhaseMask_common_le_rank_debit
    rows positive)).trans debit)

/-- Exact common-phase comparison counts imply the mask condition for the
indexed sparse rectangle when their sum fits the debit bound. -/
theorem exists_aligned_half_six_sparse_rectangle_with_exact_pair_debit {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let L := 4*mass/p
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (24*halfSixCommonPhaseExactPairDebit rows L ≤ L*mass →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ 12696*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean) := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_mean_mask_debit paths simple half
      largeN largeP denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro debit
  exact output ((Nat.mul_le_mul_left 24 (sum_halfSixJointPhaseMask_common_le_exact_pair_debit
    rows positive)).trans debit)

/-- The same exact case-count bound gives distinct nonempty output under
the inherited literal budget condition. -/
theorem exists_aligned_half_six_sparse_rectangle_with_exact_pair_debit_and_literal_output {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p) (pCap : p ≤ n^2)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let L := 4*mass/p
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (24*halfSixCommonPhaseExactPairDebit rows L ≤ L*mass →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ (18*12696)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean) := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_mean_mask_and_literal_output paths simple half
      largeN largeP pCap denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro debit
  exact output ((Nat.mul_le_mul_left 24 (sum_halfSixJointPhaseMask_common_le_exact_pair_debit
    rows positive)).trans debit)

/-- The residue union at each incidence gives the exact common-phase
mask condition for the indexed sparse rectangle. -/
theorem exists_aligned_half_six_sparse_rectangle_with_endpoint_debit {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let L := 4*mass/p
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (24*halfSixCommonPhaseEndpointDebit rows L ≤ L*mass →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ 12696*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean) := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_mean_mask_debit paths simple half
      largeN largeP denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro debit
  apply output
  rw [sum_halfSixJointPhaseMask_common_eq_endpoint_debit rows positive]
  exact debit

/-- The same residue formula gives distinct nonempty output under the
inherited literal budget condition. -/
theorem exists_aligned_half_six_sparse_rectangle_with_endpoint_debit_and_literal_output {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p) (pCap : p ≤ n^2)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let L := 4*mass/p
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (24*halfSixCommonPhaseEndpointDebit rows L ≤ L*mass →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ (18*12696)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean) := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_mean_mask_and_literal_output paths simple half
      largeN largeP pCap denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,?_⟩
  intro debit
  apply output
  rw [sum_halfSixJointPhaseMask_common_eq_endpoint_debit rows positive]
  exact debit

end OnlineReachabilityPreservers
