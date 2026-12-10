import OnlineReachabilityPreservers.HalfFiveDynamicOppositeRepair
import OnlineReachabilityPreservers.HalfFiveMarkedQuartetRepair

/-! Use compatible protected mass to pay for arbitrary opposite overlaps. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
local notation "Before" => SourceAudit.BeforeIn

/-- An unmarked repair retaining at least half the residual mass gives
an intermediate repair retaining half the total mass plus half the protected mass. -/
theorem exists_half_mass_partner_repair_with_protected_cells (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧ UniqueOppositePartnersAtVertices kept ∧
      (∑ i, (rows i).length) + protectedIncidenceCount rows marks ≤ 2*(∑ i, (kept i).length) := by
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  have residualFree : HalfBridgeFree (Before residual) 3 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  obtain ⟨small,smallSub,unique,mass⟩ := exists_half_mass_partner_repair residual
    (fun i => (sub i).nodup (simple i)) residualFree
  obtain ⟨kept,keptSub,allMarked,partnerUnique,original,retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  simp only [residual] at mass
  exact ⟨kept,keptSub,allMarked,partnerUnique,by omega⟩

/-- A bound on the overlap size only among unmarked opposite pairs
pays the corresponding weighted fraction of the unmarked mass. -/
theorem exists_bounded_partner_repair_with_protected_cells (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks) (r : ℕ)
    (short : ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
      ((unmarkedOppositeRows rows marks a.1).toFinset ∩ (unmarkedOppositeRows rows marks a.2).toFinset).card ≤ r+1) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧ UniqueOppositePartnersAtVertices kept ∧
      (r+2)*(∑ i, (rows i).length) + (r+1)*protectedIncidenceCount rows marks ≤
        (2*r+3)*(∑ i, (kept i).length) := by
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  have residualFree : HalfBridgeFree (Before residual) 3 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  obtain ⟨small,smallSub,unique,mass⟩ := exists_partner_repair_of_bounded_opposite_pairs residual
    (fun i => (sub i).nodup (simple i)) residualFree r short
  obtain ⟨kept,keptSub,allMarked,partnerUnique,original,retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  refine ⟨kept,keptSub,allMarked,partnerUnique,?_⟩
  have coefficients : r+2+(r+1) = 2*r+3 := by omega
  rw [original,retained,Nat.mul_add,Nat.mul_add,add_assoc,← Nat.add_mul,coefficients]
  exact Nat.add_le_add_right mass _

/-- Sufficient protected mass supplies a repair retaining 119/200 of
the original incidences. A bound on unmarked overlaps can lower the
required protected mass. -/
theorem exists_partner_repair_of_protected_mass (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (paid : let M := ∑ i, (rows i).length
      let P := protectedIncidenceCount rows marks
      19*M ≤ 100*P ∨ ∃ q : ℕ, 38*q*M ≤ 5*M + 200*(q+2)*P ∧
        ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
          ((unmarkedOppositeRows rows marks a.1).toFinset ∩ (unmarkedOppositeRows rows marks a.2).toFinset).card ≤ q+2) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧ UniqueOppositePartnersAtVertices kept ∧
      119*(∑ i, (rows i).length) ≤ 200*(∑ i, (kept i).length) := by
  dsimp only at paid
  rcases paid with enough | ⟨q,more,short⟩
  · obtain ⟨kept,sub,marked,unique,mass⟩ := exists_half_mass_partner_repair_with_protected_cells rows
      simple free marks matched
    exact ⟨kept,sub,marked,unique,by omega⟩
  · obtain ⟨kept,sub,marked,unique,mass⟩ := exists_bounded_partner_repair_with_protected_cells rows
      simple free marks matched (q+1) short
    refine ⟨kept,sub,marked,unique,?_⟩
    let M := ∑ i, (rows i).length
    let P := protectedIncidenceCount rows marks
    let K := ∑ i, (kept i).length
    have estimate : (q+3)*M + (q+2)*P ≤ (2*q+5)*K := by
      convert mass using 1
    have scaled : (2*q+5)*(119*M) + 5*M ≤ (2*q+5)*(200*K) + 5*M := by
      calc
        _ = 200*((q+3)*M)+38*q*M := by ring
        _ ≤ 200*((q+3)*M)+(5*M+200*(q+2)*P) := Nat.add_le_add_left more _
        _ = 200*((q+3)*M+(q+2)*P)+5*M := by ring
        _ ≤ 200*((2*q+5)*K)+5*M := Nat.add_le_add_right (Nat.mul_le_mul_left 200 estimate) _
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right scaled) (by omega)

/-- Fit a partner-unique ordered sublist retaining 119/200 of the original
mass into both budgets with all four original-average caps. -/
theorem regularization_list_frozen_half_five_of_partner_mass {n : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (repair : ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ 119*(∑ i, (rows i).length) ≤ 200*(∑ i, (kept i).length))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,nodup,allowed,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,nodup,fun _ ok bridge _ => (allowed ok).false bridge,by omega,upper,caps⟩
  · obtain ⟨kept,sub,unique,mass⟩ := repair
    have denseV : 8*n ≤ M := (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
    have denseP : 8*p ≤ M := (Nat.mul_le_mul_left _ (le_max_right n p)).trans (le_of_lt (not_le.mp low))
    exact regularization_list_frozen_half_five_of_dense_local_partner_mass_after_small_loss kept
      (fun i => (sub i).nodup (simple i)) (localOrderAdmissible_of_sublist (half := true) simple sub free)
      unique hn hp denseV denseP mass (sum_le_sum (fun i _ => (sub i).length_le))

/-- Sufficient protected mass gives original-average half-five
regularization, including when unmarked overlaps are unbounded. -/
theorem regularization_list_frozen_half_five_of_protected_mass {n : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (marks : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (paid : let M := ∑ i, (rows i).length
      let P := protectedIncidenceCount rows marks
      19*M ≤ 100*P ∨ ∃ q : ℕ, 38*q*M ≤ 5*M + 200*(q+2)*P ∧
        ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
          ((unmarkedOppositeRows rows marks a.1).toFinset ∩ (unmarkedOppositeRows rows marks a.2).toFinset).card ≤ q+2)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_partner_mass rows simple free _ hn hp dense long
  obtain ⟨kept,sub,_,unique,mass⟩ := exists_partner_repair_of_protected_mass rows simple
    (fun _ h => free (h.trans (by decide))) marks matched paid
  exact ⟨kept,sub,unique,mass⟩

/-- Sufficient protected mass also gives a literal distinct nonempty witness. -/
theorem regularization_literal_frozen_half_five_of_protected_mass {n : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (marks : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (paid : let M := ∑ i, (rows i).length
      let P := protectedIncidenceCount rows marks
      19*M ≤ 100*P ∨ ∃ q : ℕ, 38*q*M ≤ 5*M + 200*(q+2)*P ∧
        ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
          ((unmarkedOppositeRows rows marks a.1).toFinset ∩ (unmarkedOppositeRows rows marks a.2).toFinset).card ≤ q+2)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_protected_mass
        rows (fun i => (valid i).2) free marks matched paid hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩


/-- Charge the surviving excess beyond two only to unmarked pairs,
while retaining every protected incidence. -/
theorem exists_partner_repair_with_unmarked_overlap_excess (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧ UniqueOppositePartnersAtVertices kept ∧
      6*(∑ i, (rows i).length) + 4*protectedIncidenceCount rows marks ≤
        10*(∑ i, (kept i).length) + oppositePairOverlapExcess (unmarkedOppositeRows rows marks) := by
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  have residualFree : HalfBridgeFree (Before residual) 3 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  obtain ⟨small,smallSub,unique,mass⟩ := exists_partner_repair_with_overlap_excess residual
    (fun i => (sub i).nodup (simple i)) residualFree
  obtain ⟨kept,keptSub,allMarked,partnerUnique,original,retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  simp only [residual] at mass
  exact ⟨kept,keptSub,allMarked,partnerUnique,by omega⟩

/-- A total overlap excess within the protected-mass budget suffices
for original-average half-five cleaning, regardless of the largest pair. -/
theorem regularization_list_frozen_half_five_of_overlap_excess {n : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (marks : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (paid : 20*oppositePairOverlapExcess (unmarkedOppositeRows rows marks) ≤
      (∑ i, (rows i).length) + 80*protectedIncidenceCount rows marks)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_partner_mass rows simple free _ hn hp dense long
  obtain ⟨kept,sub,_,unique,mass⟩ := exists_partner_repair_with_unmarked_overlap_excess rows simple
    (fun _ h => free (h.trans (by decide))) marks matched
  exact ⟨kept,sub,unique,by omega⟩

/-- The overlap excess budget also gives a literal distinct nonempty witness. -/
theorem regularization_literal_frozen_half_five_of_overlap_excess {n : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (marks : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (paid : 20*oppositePairOverlapExcess (unmarkedOppositeRows rows marks) ≤
      (∑ i, (rows i).length) + 80*protectedIncidenceCount rows marks)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_overlap_excess
        rows (fun i => (valid i).2) free marks matched paid hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩


/-- The number of rows with at least one unmarked incidence. -/
noncomputable def unmarkedNonemptyRowCount (rows : Fin p → List V) (marks : Fin p → V → Option (Fin p)) : ℕ :=
  ∑ i, if unmarkedOppositeRows rows marks i = [] then 0 else 1

/-- Retain all protected cells and credit each nonempty unmarked row. -/
theorem exists_partner_repair_with_unmarked_overlap_nonempty_credit (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧ UniqueOppositePartnersAtVertices kept ∧
      6*(∑ i, (rows i).length) + 4*protectedIncidenceCount rows marks +
        3*unmarkedNonemptyRowCount rows marks ≤
        10*(∑ i, (kept i).length) + oppositePairOverlapExcess (unmarkedOppositeRows rows marks) := by
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  have residualFree : HalfBridgeFree (Before residual) 3 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  obtain ⟨small,smallSub,unique,mass⟩ := exists_partner_repair_with_overlap_excess_and_nonempty_credit residual
    (fun i => (sub i).nodup (simple i)) residualFree
  obtain ⟨kept,keptSub,allMarked,partnerUnique,original,retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  change 6*(∑ i, (residual i).length) + 3*unmarkedNonemptyRowCount rows marks ≤
    10*(∑ i, (small i).length) + oppositePairOverlapExcess (unmarkedOppositeRows rows marks) at mass
  simp only [residual] at mass
  exact ⟨kept,keptSub,allMarked,partnerUnique,by omega⟩

/-- Credit the nonempty unmarked rows as well as protected mass
in the overlap excess budget for original-average half-five cleaning. -/
theorem regularization_list_frozen_half_five_of_nonempty_credit {n : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (marks : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (paid : 20*oppositePairOverlapExcess (unmarkedOppositeRows rows marks) ≤
      (∑ i, (rows i).length) + 80*protectedIncidenceCount rows marks +
        60*unmarkedNonemptyRowCount rows marks)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_partner_mass rows simple free _ hn hp dense long
  obtain ⟨kept,sub,_,unique,mass⟩ := exists_partner_repair_with_unmarked_overlap_nonempty_credit rows simple
    (fun _ h => free (h.trans (by decide))) marks matched
  exact ⟨kept,sub,unique,by omega⟩

/-- The nonempty-row credit gives a literal distinct nonempty witness. -/
theorem regularization_literal_frozen_half_five_of_nonempty_credit {n : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (marks : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (paid : 20*oppositePairOverlapExcess (unmarkedOppositeRows rows marks) ≤
      (∑ i, (rows i).length) + 80*protectedIncidenceCount rows marks +
        60*unmarkedNonemptyRowCount rows marks)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_nonempty_credit
        rows (fun i => (valid i).2) free marks matched paid hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

/-- The nonempty unmarked rows contribute to the protected half-mass bound. -/
theorem exists_half_mass_partner_repair_with_protected_cells_and_nonempty_credit
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧ UniqueOppositePartnersAtVertices kept ∧
      (∑ i, (rows i).length)+protectedIncidenceCount rows marks+unmarkedNonemptyRowCount rows marks ≤
        2*(∑ i, (kept i).length) := by
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  have residualFree : HalfBridgeFree (Before residual) 3 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  obtain ⟨small,smallSub,unique,mass⟩ := exists_half_mass_partner_repair_with_nonempty_credit residual
    (fun i => (sub i).nodup (simple i)) residualFree
  obtain ⟨kept,keptSub,allMarked,partnerUnique,original,retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  change (∑ i, (residual i).length)+unmarkedNonemptyRowCount rows marks ≤ 2*(∑ i, (small i).length) at mass
  simp only [residual] at mass
  exact ⟨kept,keptSub,allMarked,partnerUnique,by omega⟩

/-- The bounded-overlap estimate also credits each nonempty unmarked row. -/
theorem exists_bounded_partner_repair_with_protected_cells_and_nonempty_credit
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks) (r : ℕ)
    (short : ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
      ((unmarkedOppositeRows rows marks a.1).toFinset ∩ (unmarkedOppositeRows rows marks a.2).toFinset).card ≤ r+1) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧ UniqueOppositePartnersAtVertices kept ∧
      (2*(r+2))*(∑ i, (rows i).length)+(2*(r+1))*protectedIncidenceCount rows marks+
        (r+2)*unmarkedNonemptyRowCount rows marks ≤ (2*(2*r+3))*(∑ i, (kept i).length) := by
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  have residualFree : HalfBridgeFree (Before residual) 3 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  obtain ⟨small,smallSub,unique,mass⟩ := exists_partner_repair_of_bounded_opposite_pairs_with_nonempty_credit residual
    (fun i => (sub i).nodup (simple i)) residualFree r short
  obtain ⟨kept,keptSub,allMarked,partnerUnique,original,retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  let M := ∑ i, (rows i).length
  let A := ∑ i, (residual i).length
  let P := protectedIncidenceCount rows marks
  let T := unmarkedNonemptyRowCount rows marks
  let K := ∑ i, (kept i).length
  let U := ∑ i, (small i).length
  change (2*(r+2))*A+(r+2)*T ≤ (2*(2*r+3))*U at mass
  have hM : M = A+P := original
  have hK : K = U+P := retained
  refine ⟨kept,keptSub,allMarked,partnerUnique,?_⟩
  change (2*(r+2))*M+(2*(r+1))*P+(r+2)*T ≤ (2*(2*r+3))*K
  rw [hM,hK]
  calc
    _ = (2*(r+2))*A+(r+2)*T+(2*(2*r+3))*P := by ring
    _ ≤ (2*(2*r+3))*U+(2*(2*r+3))*P := Nat.add_le_add_right mass _
    _ = _ := (Nat.mul_add ..).symm

/-- Keep every protected cell with the exact initial-charge bound. -/
theorem exists_partner_repair_with_protected_cells_of_initial_potential
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧ UniqueOppositePartnersAtVertices kept ∧
      2*(∑ i, (rows i).length) ≤
        2*(∑ i, (kept i).length)+oppositePairOverlapPotential (unmarkedOppositeRows rows marks) := by
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  obtain ⟨small,smallSub,unique,mass⟩ := exists_partner_repair_of_initial_potential residual
    (fun i => (sub i).nodup (simple i))
  obtain ⟨kept,keptSub,allMarked,partnerUnique,original,retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  simp only [residual] at mass
  exact ⟨kept,keptSub,allMarked,partnerUnique,by omega⟩

/-- Keep every protected cell with the exact excess estimate. -/
theorem exists_partner_repair_with_protected_overlap_excess_of_initial_potential (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧ UniqueOppositePartnersAtVertices kept ∧
      9*(∑ i, (rows i).length)+protectedIncidenceCount rows marks ≤
        10*(∑ i, (kept i).length)+3*oppositePairOverlapPotential (unmarkedOppositeRows rows marks)+
          oppositePairOverlapExcess (unmarkedOppositeRows rows marks) := by
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  obtain ⟨small,smallSub,unique,mass⟩ := exists_partner_repair_with_overlap_excess_of_initial_potential residual
    (fun i => (sub i).nodup (simple i))
  obtain ⟨kept,keptSub,allMarked,partnerUnique,original,retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  simp only [residual] at mass
  exact ⟨kept,keptSub,allMarked,partnerUnique,by omega⟩

/-- Keep every protected cell with the exact bounded-overlap estimate. -/
theorem exists_bounded_partner_repair_with_protected_cells_of_initial_potential
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks) (r : ℕ)
    (short : ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
      ((unmarkedOppositeRows rows marks a.1).toFinset ∩ (unmarkedOppositeRows rows marks a.2).toFinset).card ≤ r+1) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧ UniqueOppositePartnersAtVertices kept ∧
      3*(r+2)*(∑ i, (rows i).length)+r*protectedIncidenceCount rows marks ≤
        2*(2*r+3)*(∑ i, (kept i).length)+(r+2)*oppositePairOverlapPotential (unmarkedOppositeRows rows marks) := by
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  obtain ⟨small,smallSub,unique,mass⟩ := exists_bounded_partner_repair_of_initial_potential residual
    (fun i => (sub i).nodup (simple i)) r short
  obtain ⟨kept,keptSub,allMarked,partnerUnique,original,retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  let M := ∑ i, (rows i).length
  let A := ∑ i, (residual i).length
  let P := protectedIncidenceCount rows marks
  let F := oppositePairOverlapPotential residual
  let K := ∑ i, (kept i).length
  let U := ∑ i, (small i).length
  change 3*(r+2)*A ≤ 2*(2*r+3)*U+(r+2)*F at mass
  have hM : M = A+P := original
  have hK : K = U+P := retained
  refine ⟨kept,keptSub,allMarked,partnerUnique,?_⟩
  change 3*(r+2)*M+r*P ≤ 2*(2*r+3)*K+(r+2)*F
  rw [hM,hK]
  calc
    _ = 3*(r+2)*A+(2*(2*r+3))*P := by ring
    _ ≤ (2*(2*r+3))*U+(r+2)*F+(2*(2*r+3))*P := Nat.add_le_add_right mass _
    _ = _ := by ring

/-- A sufficiently small initial opposite-pair charge gives original-average
regularization. The excess branch also uses the protected mass and overlap excess. -/
theorem regularization_list_frozen_half_five_of_initial_potential {n : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (marks : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (paid : let M := ∑ i, (rows i).length
      let P := protectedIncidenceCount rows marks
      let residual := unmarkedOppositeRows rows marks
      let F := oppositePairOverlapPotential residual
      let E := oppositePairOverlapExcess residual
      100*F ≤ 81*M ∨ 60*F+20*E ≤ 61*M+20*P)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_partner_mass rows simple free _ hn hp dense long
  dsimp only at paid
  rcases paid with half | excess
  · obtain ⟨kept,sub,_,unique,mass⟩ :=
      exists_partner_repair_with_protected_cells_of_initial_potential rows simple marks matched
    exact ⟨kept,sub,unique,by omega⟩
  · obtain ⟨kept,sub,_,unique,mass⟩ :=
      exists_partner_repair_with_protected_overlap_excess_of_initial_potential rows simple marks matched
    exact ⟨kept,sub,unique,by omega⟩

/-- The initial-charge test also fits distinct nonempty witnesses. -/
theorem regularization_literal_frozen_half_five_of_initial_potential {n : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (marks : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (paid : let M := ∑ i, (rows i).length
      let P := protectedIncidenceCount rows marks
      let residual := unmarkedOppositeRows rows marks
      let F := oppositePairOverlapPotential residual
      let E := oppositePairOverlapExcess residual
      100*F ≤ 81*M ∨ 60*F+20*E ≤ 61*M+20*P)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,retain,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_initial_potential
        rows (fun i => (valid i).2) free marks matched paid hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,retain,upper,caps⟩

end OnlineReachabilityPreservers
