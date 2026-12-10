import OnlineReachabilityPreservers.HalfFiveBlockNonemptyCredit

/-! Use the actual initial opposite-pair charge in each closed block. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

/-- Round each initial-charge guarantee upward and take their maximum. -/
noncomputable def oppositePartnerRepairBoundWithInitialPotential (rows : Fin p → List V) : ℕ :=
  let marks := maximalCompatibleOppositeMarks rows
  let M := ∑ i, (rows i).length
  let P := protectedIncidenceCount rows marks
  let residual := unmarkedOppositeRows rows marks
  let F := oppositePairOverlapPotential residual
  let E := oppositePairOverlapExcess residual
  let r := largestOppositeOverlapExcess residual+1
  max ((2*M-F+1)/2) (max ((9*M+P-(3*F+E)+9)/10)
    ((3*(r+2)*M+r*P-(r+2)*F+2*(2*r+3)-1)/(2*(2*r+3))))

/-- The exact-charge estimate is attained by one of the three repairs. -/
theorem exists_partner_repair_at_bound_with_initial_potential (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧ UniqueOppositePartnersAtVertices kept ∧
      oppositePartnerRepairBoundWithInitialPotential rows ≤ ∑ i, (kept i).length := by
  let marks := maximalCompatibleOppositeMarks rows
  have matched := maximalCompatibleOppositeMarks_compatible rows
  let residual := unmarkedOppositeRows rows marks
  let F := oppositePairOverlapPotential residual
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
  unfold oppositePartnerRepairBoundWithInitialPotential
  apply exists_partner_repair_of_max rows
  · obtain ⟨kept,sub,_,unique,mass⟩ :=
      exists_partner_repair_with_protected_cells_of_initial_potential rows simple marks matched
    exact ⟨kept,sub,unique,by dsimp [marks] at mass; omega⟩
  · apply exists_partner_repair_of_max rows
    · obtain ⟨kept,sub,_,unique,mass⟩ :=
        exists_partner_repair_with_protected_overlap_excess_of_initial_potential rows simple marks matched
      exact ⟨kept,sub,unique,by dsimp [marks] at mass; omega⟩
    · obtain ⟨kept,sub,_,unique,mass⟩ :=
        exists_bounded_partner_repair_with_protected_cells_of_initial_potential rows simple marks matched r short
      refine ⟨kept,sub,unique,?_⟩
      change (3*(r+2)*(∑ i, (rows i).length)+r*protectedIncidenceCount rows marks-
        (r+2)*F+2*(2*r+3)-1)/(2*(2*r+3)) ≤ _
      change 3*(r+2)*(∑ i, (rows i).length)+r*protectedIncidenceCount rows marks ≤
        2*(2*r+3)*(∑ i, (kept i).length)+(r+2)*F at mass
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      omega

/-- Apply each block's exact initial charge before combining the sublists. -/
theorem exists_partner_repair_of_oppositeQuartetBlocks_with_initial_potential (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧ UniqueOppositePartnersAtVertices kept ∧
      (∑ c, oppositePartnerRepairBoundWithInitialPotential
        (oppositeBlockRows rows (oppositeQuartetBlock rows) c)) ≤ ∑ i, (kept i).length := by
  apply exists_opposite_partner_repair_of_blockwise_bounds rows simple _ (oppositeQuartetBlocks_closed rows) _
  intro c
  exact exists_partner_repair_at_bound_with_initial_potential _
    (fun i => List.filter_sublist.nodup (simple i))

private theorem potential_and_nonempty_add_protected_le_mass (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3) :
    let marks := maximalCompatibleOppositeMarks rows
    oppositePairOverlapPotential (unmarkedOppositeRows rows marks)+
      unmarkedNonemptyRowCount rows marks+protectedIncidenceCount rows marks ≤ ∑ i, (rows i).length := by
  dsimp only
  let marks := maximalCompatibleOppositeMarks rows
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  have freeResidual := localOrderAdmissible_of_sublist (half := true) simple sub free
  have charge := oppositePairOverlapPotential_add_nonempty_le_mass residual freeResidual
  have noOpposites : UniqueOppositePartnersAtVertices (fun _ : Fin p => ([] : List V)) := by
    intro x i j k first _
    obtain ⟨y,forward | backward⟩ := first
    · exact (List.not_mem_nil forward.1.1).elim
    · exact (List.not_mem_nil backward.1.1).elim
  obtain ⟨_,_,_,_,partition,_⟩ := merge_compatible_opposite_repair rows simple marks
    (maximalCompatibleOppositeMarks_compatible rows) (fun _ => []) (fun _ => List.nil_sublist _) noOpposites
  change oppositePairOverlapPotential residual+unmarkedNonemptyRowCount rows marks+
    protectedIncidenceCount rows marks ≤ _
  change oppositePairOverlapPotential residual+unmarkedNonemptyRowCount rows marks ≤
    ∑ i, (residual i).length at charge
  exact (Nat.add_le_add_right charge _).trans_eq partition.symm

/-- Using the actual charge never reduces the earlier row-credit bound on
simple half-three-free rows. -/
theorem oppositePartnerRepairBoundWithNonemptyCredit_le_initialPotential (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3) :
    oppositePartnerRepairBoundWithNonemptyCredit rows ≤ oppositePartnerRepairBoundWithInitialPotential rows := by
  let marks := maximalCompatibleOppositeMarks rows
  let M := ∑ i, (rows i).length
  let P := protectedIncidenceCount rows marks
  let T := unmarkedNonemptyRowCount rows marks
  let residual := unmarkedOppositeRows rows marks
  let F := oppositePairOverlapPotential residual
  let E := oppositePairOverlapExcess residual
  let r := largestOppositeOverlapExcess residual+1
  have charge : F+T+P ≤ M := potential_and_nonempty_add_protected_le_mass rows simple free
  have scaled := Nat.mul_le_mul_left (r+2) charge
  rw [Nat.mul_add (r+2) (F+T) P,Nat.mul_add (r+2) F T] at scaled
  have coefficients : 3*(r+2)*M+r*P = 2*(r+2)*M+2*(r+1)*P+(r+2)*M-(r+2)*P := by
    have h : 3*(r+2)*M+r*P+(r+2)*P = 2*(r+2)*M+2*(r+1)*P+(r+2)*M := by ring
    omega
  change max ((M+P+T+1)/2) (max ((6*M+4*P+3*T-E+9)/10)
      ((2*(r+2)*M+2*(r+1)*P+(r+2)*T+2*(2*r+3)-1)/(2*(2*r+3)))) ≤
    max ((2*M-F+1)/2) (max ((9*M+P-(3*F+E)+9)/10)
      ((3*(r+2)*M+r*P-(r+2)*F+2*(2*r+3)-1)/(2*(2*r+3))))
  apply max_le_max (Nat.div_le_div_right (by omega))
  apply max_le_max (Nat.div_le_div_right (by omega))
  apply Nat.div_le_div_right
  omega

/-- Use the actual initial charge in each block before applying the original caps. -/
theorem regularization_list_frozen_half_five_of_oppositeQuartetBlocks_with_initial_potential {n : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (paid : 119*(∑ i, (rows i).length) ≤
      200*(∑ c, oppositePartnerRepairBoundWithInitialPotential (oppositeBlockRows rows (oppositeQuartetBlock rows) c)))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_partner_mass rows simple free _ hn hp dense long
  obtain ⟨kept,sub,unique,mass⟩ := exists_partner_repair_of_oppositeQuartetBlocks_with_initial_potential rows simple
  exact ⟨kept,sub,unique,paid.trans (Nat.mul_le_mul_left _ mass)⟩

/-- The blockwise budget with the actual initial charge also gives a literal witness. -/
theorem regularization_literal_frozen_half_five_of_oppositeQuartetBlocks_with_initial_potential {n : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (paid : 119*(∑ i, (rows i).length) ≤
      200*(∑ c, oppositePartnerRepairBoundWithInitialPotential (oppositeBlockRows rows (oppositeQuartetBlock rows) c)))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,retain,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_oppositeQuartetBlocks_with_initial_potential
        rows (fun i => (valid i).2) free paid hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,retain,upper,caps⟩

private theorem widen_initial_overlap_charge {r R M P F K : ℕ}
    (width : r ≤ R) (charge : P+F ≤ M)
    (paid : 3*(r+2)*M+r*P ≤ 2*(2*r+3)*K+(r+2)*F) :
    3*(R+2)*M+R*P ≤ 2*(2*R+3)*K+(R+2)*F := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le width
  obtain ⟨a,expand⟩ := Nat.exists_eq_add_of_le (show 3*P+F ≤ 3*M by omega)
  have canceled (v : ℕ) :
      3*(v+2)*M+v*P = (2*(2*v+3)*P+(v+2)*a)+(v+2)*F := by
    calc
      _ = (v+2)*(3*M)+v*P := by ring
      _ = _ := by rw [expand]; ring
  rw [canceled r, Nat.add_le_add_iff_right] at paid
  rw [canceled (r+d), Nat.add_le_add_iff_right]
  have cross :
      2*(2*r+3)*(2*(2*(r+d)+3)*P+(r+d+2)*a)+2*d*a =
        2*(2*(r+d)+3)*(2*(2*r+3)*P+(r+2)*a) := by ring
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*(2*r+3))
  calc
    _ ≤ _ + 2*d*a := Nat.le_add_right _ _
    _ = _ := cross
    _ ≤ 2*(2*(r+d)+3)*(2*(2*r+3)*K) := Nat.mul_le_mul_left _ paid
    _ = _ := by ring

/-- Summing the separately rounded block guarantees also dominates the
whole-family estimate obtained from its exact initial charge. -/
theorem oppositePartnerRepairBoundWithInitialPotential_le_sum_blocks
    {C : Type*} [Fintype C] (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (block : Fin p → V → C) (closed : OppositeComparisonsStayInBlocks rows block) :
    oppositePartnerRepairBoundWithInitialPotential rows ≤
      ∑ c, oppositePartnerRepairBoundWithInitialPotential (oppositeBlockRows rows block c) := by
  let pieces := oppositeBlockRows rows block
  let M (rs : Fin p → List V) := ∑ i, (rs i).length
  let P (rs : Fin p → List V) := protectedIncidenceCount rs (maximalCompatibleOppositeMarks rs)
  let residual (rs : Fin p → List V) := unmarkedOppositeRows rs (maximalCompatibleOppositeMarks rs)
  let F (rs : Fin p → List V) := oppositePairOverlapPotential (residual rs)
  let E (rs : Fin p → List V) := oppositePairOverlapExcess (residual rs)
  let R (rs : Fin p → List V) := largestOppositeOverlapExcess (residual rs)+1
  let B (rs : Fin p → List V) := oppositePartnerRepairBoundWithInitialPotential rs
  let K := ∑ c, B (pieces c)
  have freeTwo : HalfBridgeFree (Before rows) 2 := fun _ h => free (h.trans (by decide))
  have mSum : ∑ c, M (pieces c) = M rows := sum_oppositeBlockRows_mass rows simple block
  have pSum : ∑ c, P (pieces c) = P rows := sum_protectedOppositeBlockMass rows simple block closed
  have fSum : ∑ c, F (pieces c) = F rows :=
    sum_unmarkedOppositeBlockRows_overlapPotential rows simple freeTwo block closed
  have eSum : ∑ c, E (pieces c) = E rows :=
    sum_unmarkedOppositeBlockRows_overlapExcess rows simple freeTwo block closed
  have localWidth (c : C) : R (pieces c) ≤ R rows := by
    apply Nat.add_le_add_right
    rw [show residual (pieces c) = oppositeBlockRows (residual rows) block c from
      unmarkedOppositeBlockRows_eq rows simple block closed c]
    exact largestOppositeOverlapExcess_oppositeBlockRows_le _ (fun i => List.filter_sublist.nodup (simple i)) block c
  have localCharge (c : C) : P (pieces c)+F (pieces c) ≤ M (pieces c) := by
    have sub : ∀ i, (pieces c i).Sublist (rows i) := fun _ => List.filter_sublist
    have fit := potential_and_nonempty_add_protected_le_mass (pieces c)
      (fun i => (sub i).nodup (simple i)) (localOrderAdmissible_of_sublist (half := true) simple sub free)
    change F (pieces c)+unmarkedNonemptyRowCount (pieces c) (maximalCompatibleOppositeMarks (pieces c))+
      P (pieces c) ≤ M (pieces c) at fit
    omega
  have localBound (rs : Fin p → List V) :
      2*M rs ≤ 2*B rs+F rs ∧ 9*M rs+P rs ≤ 10*B rs+3*F rs+E rs ∧
      3*(R rs+2)*M rs+R rs*P rs ≤ 2*(2*R rs+3)*B rs+(R rs+2)*F rs := by
    have half : (2*M rs-F rs+1)/2 ≤ B rs := le_max_left _ _
    have excess : (9*M rs+P rs-(3*F rs+E rs)+9)/10 ≤ B rs :=
      (le_max_left _ _).trans (le_max_right _ _)
    have narrow : (3*(R rs+2)*M rs+R rs*P rs-(R rs+2)*F rs+2*(2*R rs+3)-1)/(2*(2*R rs+3))
        ≤ B rs := (le_max_right _ _).trans (le_max_right _ _)
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)] at narrow
    exact ⟨by omega,by omega,by omega⟩
  change max ((2*M rows-F rows+1)/2) (max ((9*M rows+P rows-(3*F rows+E rows)+9)/10)
    ((3*(R rows+2)*M rows+R rows*P rows-(R rows+2)*F rows+2*(2*R rows+3)-1)/(2*(2*R rows+3)))) ≤ K
  apply max_le
  · have ledger : 2*M rows ≤ 2*K+F rows := by
      rw [← mSum,← fSum,mul_sum,mul_sum,← sum_add_distrib]
      exact sum_le_sum fun c _ => (localBound (pieces c)).1
    omega
  · apply max_le
    · have ledger : 9*M rows+P rows ≤ 10*K+3*F rows+E rows := by
        rw [← mSum,← pSum,← fSum,← eSum,mul_sum,mul_sum,mul_sum]
        simp_rw [← sum_add_distrib]
        exact sum_le_sum fun c _ => (localBound (pieces c)).2.1
      omega
    · let r := R rows
      have ledger : 3*(r+2)*M rows+r*P rows ≤ 2*(2*r+3)*K+(r+2)*F rows := by
        rw [← mSum,← pSum,← fSum,mul_sum,mul_sum,mul_sum,mul_sum]
        simp_rw [← sum_add_distrib]
        exact sum_le_sum fun c _ =>
          widen_initial_overlap_charge (localWidth c) (localCharge c) (localBound (pieces c)).2.2
      change (3*(r+2)*M rows+r*P rows-(r+2)*F rows+2*(2*r+3)-1)/(2*(2*r+3)) ≤ K
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      omega

end OnlineReachabilityPreservers
