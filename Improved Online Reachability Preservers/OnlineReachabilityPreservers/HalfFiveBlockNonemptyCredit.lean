import OnlineReachabilityPreservers.HalfFiveBlockwiseOverlap

/-! Use the number of live unmarked rows separately in each opposite block. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

/-- Choose the largest integer retention guarantee, crediting nonempty
unmarked rows in all three estimates. -/
noncomputable def oppositePartnerRepairBoundWithNonemptyCredit (rows : Fin p → List V) : ℕ :=
  let marks := maximalCompatibleOppositeMarks rows
  let M := ∑ i, (rows i).length
  let P := protectedIncidenceCount rows marks
  let T := unmarkedNonemptyRowCount rows marks
  let residual := unmarkedOppositeRows rows marks
  let E := oppositePairOverlapExcess residual
  let r := largestOppositeOverlapExcess residual+1
  max ((M+P+T+1)/2) (max ((6*M+4*P+3*T-E+9)/10)
    ((2*(r+2)*M+2*(r+1)*P+(r+2)*T+2*(2*r+3)-1)/(2*(2*r+3))))

theorem exists_partner_repair_at_bound_with_nonempty_credit (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      oppositePartnerRepairBoundWithNonemptyCredit rows ≤ ∑ i, (kept i).length := by
  let marks := maximalCompatibleOppositeMarks rows
  have matched := maximalCompatibleOppositeMarks_compatible rows
  let residual := unmarkedOppositeRows rows marks
  let r := largestOppositeOverlapExcess residual+1
  have short : ∀ a ∈ orderedOppositePairs residual,
      ((residual a.1).toFinset ∩ (residual a.2).toFinset).card ≤ r+1 := by
    intro a on
    let f (t : Fin p × Fin p) := ((residual t.1).toFinset ∩ (residual t.2).toFinset).card - 2
    have excess : f a ≤ (orderedOppositePairs residual).sup f := Finset.le_sup (f := f) on
    let q := largestOppositeOverlapExcess residual
    change f a ≤ q at excess
    have cardinality := Nat.le_add_of_sub_le
      (a := ((residual a.1).toFinset ∩ (residual a.2).toFinset).card) (b := 2) excess
    simpa only [r, q, Nat.add_assoc] using cardinality
  unfold oppositePartnerRepairBoundWithNonemptyCredit
  apply exists_partner_repair_of_max rows
  · obtain ⟨kept,sub,_,unique,mass⟩ :=
      exists_half_mass_partner_repair_with_protected_cells_and_nonempty_credit rows simple free marks matched
    exact ⟨kept,sub,unique,by dsimp [marks] at mass; omega⟩
  · apply exists_partner_repair_of_max rows
    · obtain ⟨kept,sub,_,unique,mass⟩ :=
        exists_partner_repair_with_unmarked_overlap_nonempty_credit rows simple free marks matched
      exact ⟨kept,sub,unique,by dsimp [marks] at mass; omega⟩
    · obtain ⟨kept,sub,_,unique,mass⟩ :=
        exists_bounded_partner_repair_with_protected_cells_and_nonempty_credit rows simple free marks matched r short
      refine ⟨kept,sub,unique,?_⟩
      change (2*(r+2)*(∑ i, (rows i).length)+2*(r+1)*protectedIncidenceCount rows marks+
        (r+2)*unmarkedNonemptyRowCount rows marks+2*(2*r+3)-1)/(2*(2*r+3)) ≤ _
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      omega

/-- Apply the live-row credit before summing the canonical blocks. -/
theorem exists_partner_repair_of_oppositeQuartetBlocks_with_nonempty_credit (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧ UniqueOppositePartnersAtVertices kept ∧
      (∑ c, oppositePartnerRepairBoundWithNonemptyCredit (oppositeBlockRows rows (oppositeQuartetBlock rows) c)) ≤
        ∑ i, (kept i).length := by
  apply exists_opposite_partner_repair_of_blockwise_bounds rows simple _ (oppositeQuartetBlocks_closed rows) _
  intro c
  let pieces := oppositeBlockRows rows (oppositeQuartetBlock rows) c
  exact exists_partner_repair_at_bound_with_nonempty_credit pieces (fun i => List.filter_sublist.nodup (simple i))
    (localOrderAdmissible_of_sublist (half := true) simple (fun _ => List.filter_sublist) free)

/-- Credit live rows separately in each block before applying the original caps. -/
theorem regularization_list_frozen_half_five_of_oppositeQuartetBlocks_with_nonempty_credit {n : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (paid : 119*(∑ i, (rows i).length) ≤
      200*(∑ c, oppositePartnerRepairBoundWithNonemptyCredit (oppositeBlockRows rows (oppositeQuartetBlock rows) c)))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_partner_mass rows simple free _ hn hp dense long
  obtain ⟨kept,sub,unique,mass⟩ := exists_partner_repair_of_oppositeQuartetBlocks_with_nonempty_credit rows simple
    (fun _ h => free (h.trans (by decide)))
  exact ⟨kept,sub,unique,paid.trans (Nat.mul_le_mul_left _ mass)⟩

/-- The blockwise budget with live-row credit also gives a literal witness. -/
theorem regularization_literal_frozen_half_five_of_oppositeQuartetBlocks_with_nonempty_credit {n : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (paid : 119*(∑ i, (rows i).length) ≤
      200*(∑ c, oppositePartnerRepairBoundWithNonemptyCredit (oppositeBlockRows rows (oppositeQuartetBlock rows) c)))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,retain,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_oppositeQuartetBlocks_with_nonempty_credit
        rows (fun i => (valid i).2) free paid hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,retain,upper,caps⟩

section BlockAccounting

variable {C : Type*} [Fintype C]

/-- Every nonempty unmarked row is nonempty in at least one block. -/
theorem unmarkedNonemptyRowCount_le_sum_blocks (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (block : Fin p → V → C)
    (closed : OppositeComparisonsStayInBlocks rows block) :
    unmarkedNonemptyRowCount rows (maximalCompatibleOppositeMarks rows) ≤
      ∑ c, unmarkedNonemptyRowCount (oppositeBlockRows rows block c)
        (maximalCompatibleOppositeMarks (oppositeBlockRows rows block c)) := by
  unfold unmarkedNonemptyRowCount
  simp_rw [unmarkedOppositeBlockRows_eq rows simple block closed]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  let U := unmarkedOppositeRows rows (maximalCompatibleOppositeMarks rows)
  change (if U i = [] then 0 else 1) ≤
    ∑ c, if oppositeBlockRows U block c i = [] then 0 else 1
  cases h : U i with
  | nil => simp
  | cons x tail =>
    have present : x ∈ oppositeBlockRows U block (block i x) i := by
      simp [oppositeBlockRows,h]
    have nonempty : oppositeBlockRows U block (block i x) i ≠ [] := by
      intro empty
      simp only [empty,List.not_mem_nil] at present
    have one := Finset.single_le_sum (f := fun c : C =>
      if oppositeBlockRows U block c i = [] then 0 else 1)
      (fun _ _ => Nat.zero_le _) (mem_univ (block i x))
    simpa only [nonempty,ite_false,List.cons_ne_nil] using one

private theorem widen_overlap_charge_with_nonempty_credit {r R M P T K : ℕ}
    (overlap : r ≤ R) (protectedFit : P ≤ M)
    (paid : 2*(r+2)*M+2*(r+1)*P+(r+2)*T ≤ 2*(2*r+3)*K) :
    2*(R+2)*M+2*(R+1)*P+(R+2)*T ≤ 2*(2*R+3)*K := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le overlap
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le protectedFit
  have cross :
      (2*(2*r+3))*(2*(r+d+2)*(P+a)+2*(r+d+1)*P+(r+d+2)*T)+4*d*a+2*d*T =
        (2*(2*(r+d)+3))*(2*(r+2)*(P+a)+2*(r+1)*P+(r+2)*T) := by ring
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*(2*r+3))
  calc
    _ ≤ _ + 4*d*a+2*d*T := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    _ = _ := cross
    _ ≤ (2*(2*(r+d)+3))*((2*(2*r+3))*K) := Nat.mul_le_mul_left _ paid
    _ = _ := by ring

/-- The sum of the separately rounded block estimates dominates the
whole-family estimate, including the credit in its bounded-overlap term. -/
theorem oppositePartnerRepairBoundWithNonemptyCredit_le_sum_blocks (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 2)
    (block : Fin p → V → C) (closed : OppositeComparisonsStayInBlocks rows block) :
    oppositePartnerRepairBoundWithNonemptyCredit rows ≤
      ∑ c, oppositePartnerRepairBoundWithNonemptyCredit (oppositeBlockRows rows block c) := by
  let pieces := oppositeBlockRows rows block
  let M (rs : Fin p → List V) := ∑ i, (rs i).length
  let P (rs : Fin p → List V) := protectedIncidenceCount rs (maximalCompatibleOppositeMarks rs)
  let T (rs : Fin p → List V) := unmarkedNonemptyRowCount rs (maximalCompatibleOppositeMarks rs)
  let residual (rs : Fin p → List V) := unmarkedOppositeRows rs (maximalCompatibleOppositeMarks rs)
  let E (rs : Fin p → List V) := oppositePairOverlapExcess (residual rs)
  let R (rs : Fin p → List V) := largestOppositeOverlapExcess (residual rs)+1
  let B (rs : Fin p → List V) := oppositePartnerRepairBoundWithNonemptyCredit rs
  let K := ∑ c, B (pieces c)
  have mSum : ∑ c, M (pieces c) = M rows := sum_oppositeBlockRows_mass rows simple block
  have pSum : ∑ c, P (pieces c) = P rows := sum_protectedOppositeBlockMass rows simple block closed
  have tSum : T rows ≤ ∑ c, T (pieces c) := unmarkedNonemptyRowCount_le_sum_blocks rows simple block closed
  have eSum : ∑ c, E (pieces c) = E rows :=
    sum_unmarkedOppositeBlockRows_overlapExcess rows simple free block closed
  have localWidth (c : C) : R (pieces c) ≤ R rows := by
    apply Nat.add_le_add_right
    rw [show residual (pieces c) = oppositeBlockRows (residual rows) block c from
      unmarkedOppositeBlockRows_eq rows simple block closed c]
    exact largestOppositeOverlapExcess_oppositeBlockRows_le _ (fun i => List.filter_sublist.nodup (simple i)) block c
  have protectedFit (c : C) : P (pieces c) ≤ M (pieces c) := by
    unfold P M protectedIncidenceCount
    apply sum_le_sum
    intro i _
    exact (card_filter_le _ _).trans (List.toFinset_card_le _)
  have localBound (rs : Fin p → List V) :
      M rs+P rs+T rs ≤ 2*B rs ∧ 6*M rs+4*P rs+3*T rs ≤ 10*B rs+E rs ∧
      2*(R rs+2)*M rs+2*(R rs+1)*P rs+(R rs+2)*T rs ≤ 2*(2*R rs+3)*B rs := by
    have half : (M rs+P rs+T rs+1)/2 ≤ B rs := le_max_left _ _
    have excess : (6*M rs+4*P rs+3*T rs-E rs+9)/10 ≤ B rs := (le_max_left _ _).trans (le_max_right _ _)
    have narrow : (2*(R rs+2)*M rs+2*(R rs+1)*P rs+(R rs+2)*T rs+2*(2*R rs+3)-1)/(2*(2*R rs+3))
        ≤ B rs := (le_max_right _ _).trans (le_max_right _ _)
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)] at narrow
    exact ⟨by omega, by omega, by omega⟩
  change max ((M rows+P rows+T rows+1)/2) (max ((6*M rows+4*P rows+3*T rows-E rows+9)/10)
    ((2*(R rows+2)*M rows+2*(R rows+1)*P rows+(R rows+2)*T rows+2*(2*R rows+3)-1)/(2*(2*R rows+3)))) ≤ K
  apply max_le
  · have ledger : M rows+P rows+T rows ≤ 2*K := by
      rw [← mSum,← pSum,← sum_add_distrib,mul_sum]
      exact (Nat.add_le_add_left tSum _).trans (by rw [← sum_add_distrib]; exact sum_le_sum fun c _ => (localBound _).1)
    omega
  · apply max_le
    · have ledger : 6*M rows+4*P rows+3*T rows ≤ 10*K+E rows := by
        calc
          _ ≤ 6*M rows+4*P rows+3*(∑ c, T (pieces c)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ tSum) _
          _ ≤ 10*K+E rows := by
            rw [← mSum,← pSum,← eSum,mul_sum,mul_sum,mul_sum,mul_sum]
            simp_rw [← sum_add_distrib]
            exact sum_le_sum (fun c _ => (localBound (pieces c)).2.1)
      omega
    · let r := R rows
      have ledger : 2*(r+2)*M rows+2*(r+1)*P rows+(r+2)*T rows ≤ 2*(2*r+3)*K := by
        calc
          _ ≤ 2*(r+2)*M rows+2*(r+1)*P rows+(r+2)*(∑ c, T (pieces c)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ tSum) _
          _ ≤ 2*(2*r+3)*K := by
            rw [← mSum,← pSum,mul_sum,mul_sum,mul_sum,mul_sum]
            simp_rw [← sum_add_distrib]
            exact sum_le_sum fun c _ =>
              widen_overlap_charge_with_nonempty_credit (localWidth c) (protectedFit c) (localBound (pieces c)).2.2
      change (2*(r+2)*M rows+2*(r+1)*P rows+(r+2)*T rows+2*(2*r+3)-1)/(2*(2*r+3)) ≤ K
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      omega

end BlockAccounting

end OnlineReachabilityPreservers
