import OnlineReachabilityPreservers.HalfFiveProtectedDynamicRepair
import OnlineReachabilityPreservers.HalfFiveMaximalOppositeMarks

/-! Combine independent row repairs when opposite comparisons stay within one block. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn

variable {V C : Type*} [LinearOrder V] [Fintype C] {p : ℕ}

/-- The four cells of each opposite comparison belong to one block. -/
def OppositeComparisonsStayInBlocks (rows : Fin p → List V) (block : Fin p → V → C) : Prop :=
  ∀ ⦃i j x y⦄, Before rows i x y → Before rows j y x →
    block i x = block i y ∧ block i x = block j x ∧ block i x = block j y

/-- Independently repaired sublists can be put back in original row
order when opposite comparisons never cross between blocks. -/
theorem merge_blockwise_opposite_repairs (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (block : Fin p → V → C)
    (closed : OppositeComparisonsStayInBlocks rows block)
    (pieces : C → Fin p → List V) (sub : ∀ c i, (pieces c i).Sublist (rows i))
    (inside : ∀ c i x, x ∈ pieces c i → block i x = c)
    (unique : ∀ c, UniqueOppositePartnersAtVertices (pieces c)) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ (∑ i, (kept i).length) = ∑ c, ∑ i, (pieces c i).length := by
  let kept (i : Fin p) := (rows i).filter fun x => decide (x ∈ pieces (block i x) i)
  have keptSub (i : Fin p) : (kept i).Sublist (rows i) := List.filter_sublist
  have memKept {i x} : x ∈ kept i ↔ x ∈ pieces (block i x) i := by
    simp only [kept,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun on => ⟨(sub _ _).subset on,on⟩⟩
  have lift {i x y} (step : Before kept i x y) : Before rows i x y :=
    listBefore_of_sublist (simple i) (keptSub i) step
  have lower {c i x y} (step : Before kept i x y) (cx : block i x = c) (cy : block i y = c) :
      Before (pieces c) i x y := by
    apply (listBefore_sublist_iff (simple i) (sub c i) (cx ▸ memKept.mp step.1) (cy ▸ memKept.mp step.2.1)).mpr
    exact lift step
  have localize {i j x} (opposite : OppositeAtVertex kept x i j) :
      OppositeAtVertex (pieces (block i x)) x i j := by
    obtain ⟨y,⟨forward,backward⟩ | ⟨forward,backward⟩⟩ := opposite
    · obtain ⟨sameI,sameX,sameY⟩ := closed (lift forward) (lift backward)
      exact ⟨y,Or.inl ⟨lower forward rfl sameI.symm,lower backward sameY.symm sameX.symm⟩⟩
    · obtain ⟨sameJ,sameX,sameY⟩ := closed (lift forward) (lift backward)
      exact ⟨y,Or.inr ⟨lower forward sameX (sameJ.symm.trans sameX),
        lower backward (sameY.symm.trans sameX) rfl⟩⟩
  refine ⟨kept,keptSub,fun {_ i _ _} ij ik => unique (block i _) (localize ij) (localize ik),?_⟩
  have rowMass (i : Fin p) : (kept i).length = ∑ c, (pieces c i).length := by
    rw [← List.toFinset_card_of_nodup ((keptSub i).nodup (simple i)),
      card_eq_sum_card_fiberwise (f := block i) (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro c _
    rw [← List.toFinset_card_of_nodup ((sub c i).nodup (simple i))]
    congr 1
    ext x
    simp only [mem_filter,List.mem_toFinset,memKept]
    exact ⟨fun ⟨on,same⟩ => same ▸ on,fun on => ⟨(inside c i x on).symm ▸ on,inside c i x on⟩⟩
  simp only [rowMass]
  exact sum_comm

/-- The ordered sublist of cells assigned to one block. -/
noncomputable def oppositeBlockRows (rows : Fin p → List V) (block : Fin p → V → C) (c : C)
    (i : Fin p) : List V := (rows i).filter fun x => decide (block i x = c)

/-- The incidence masses of the block sublists sum to the original mass. -/
theorem sum_oppositeBlockRows_mass (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (block : Fin p → V → C) :
    (∑ c, ∑ i, (oppositeBlockRows rows block c i).length) = ∑ i, (rows i).length := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← List.toFinset_card_of_nodup (simple i),
    card_eq_sum_card_fiberwise (f := block i) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro c _
  have nd : (oppositeBlockRows rows block c i).Nodup := List.filter_sublist.nodup (simple i)
  exact (List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card (by ext x; simp [oppositeBlockRows]))

/-- Add separately proved lower bounds for the repaired blocks. -/
theorem exists_opposite_partner_repair_of_blockwise_bounds (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (block : Fin p → V → C)
    (closed : OppositeComparisonsStayInBlocks rows block) (bound : C → ℕ)
    (localRepair : ∀ c, ∃ kept : Fin p → List V,
      (∀ i, (kept i).Sublist (oppositeBlockRows rows block c i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ bound c ≤ ∑ i, (kept i).length) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ (∑ c, bound c) ≤ (∑ i, (kept i).length) := by
  choose pieces sub unique mass using localRepair
  have original (c : C) (i : Fin p) : (pieces c i).Sublist (rows i) :=
    (sub c i).trans List.filter_sublist
  have inside (c : C) (i : Fin p) (x : V) (on : x ∈ pieces c i) : block i x = c := by
    have here := (sub c i).subset on
    simpa only [oppositeBlockRows,List.mem_filter,decide_eq_true_eq] using (List.mem_filter.mp here).2
  obtain ⟨kept,keptSub,partnerUnique,retained⟩ :=
    merge_blockwise_opposite_repairs rows simple block closed pieces original inside unique
  exact ⟨kept,keptSub,partnerUnique,retained.symm ▸ sum_le_sum (fun c _ => mass c)⟩

/-- Join two different cells of any opposite comparison quartet. -/
def oppositeQuartetIncidenceGraph (rows : Fin p → List V) : SimpleGraph (Fin p × V) where
  Adj a b := a ≠ b ∧ ∃ (i j : Fin p) (x y : V), Before rows i x y ∧ Before rows j y x ∧
    a ∈ ({(i,x),(i,y),(j,x),(j,y)} : Finset (Fin p × V)) ∧
    b ∈ ({(i,x),(i,y),(j,x),(j,y)} : Finset (Fin p × V))
  symm := ⟨by
    rintro a b ⟨ne,i,j,x,y,ab,ba,oa,ob⟩
    exact ⟨ne.symm,i,j,x,y,ab,ba,ob,oa⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The canonical blocks are the connected components of the graph
joining cells in opposite comparisons. Absent cells cause no difficulty. -/
def oppositeQuartetBlock (rows : Fin p → List V) (i : Fin p) (x : V) :
    (oppositeQuartetIncidenceGraph rows).ConnectedComponent :=
  (oppositeQuartetIncidenceGraph rows).connectedComponentMk (i,x)

/-- Every opposite comparison belongs to a single canonical block. -/
theorem oppositeQuartetBlocks_closed (rows : Fin p → List V) :
    OppositeComparisonsStayInBlocks rows (oppositeQuartetBlock rows) := by
  intro i j x y xy yx
  let quartet : Finset (Fin p × V) := {(i,x),(i,y),(j,x),(j,y)}
  have same (a b : Fin p × V) (onA : a ∈ quartet) (onB : b ∈ quartet) :
      (oppositeQuartetIncidenceGraph rows).connectedComponentMk a =
        (oppositeQuartetIncidenceGraph rows).connectedComponentMk b := by
    by_cases eq : a = b
    · exact congrArg _ eq
    · exact ConnectedComponent.sound
        ((show (oppositeQuartetIncidenceGraph rows).Adj a b from ⟨eq,i,j,x,y,xy,yx,onA,onB⟩).reachable)
  exact ⟨same (i,x) (i,y) (by simp [quartet]) (by simp [quartet]),
    same (i,x) (j,x) (by simp [quartet]) (by simp [quartet]),
    same (i,x) (j,y) (by simp [quartet]) (by simp [quartet])⟩


section RepairBounds

variable [Fintype V]

/-- The largest number of shared labels beyond two among opposite pairs. -/
noncomputable def largestOppositeOverlapExcess (rows : Fin p → List V) : ℕ :=
  (orderedOppositePairs rows).sup fun a => (((rows a.1).toFinset ∩ (rows a.2).toFinset).card - 2)

/-- Choose the largest of the three proved integer lower bounds for
repairing a half-three-free family after compatible marking. -/
noncomputable def oppositePartnerRepairBound (rows : Fin p → List V) : ℕ :=
  let marks := maximalCompatibleOppositeMarks rows
  let M := ∑ i, (rows i).length
  let P := protectedIncidenceCount rows marks
  let residual := unmarkedOppositeRows rows marks
  let E := oppositePairOverlapExcess residual
  let q := largestOppositeOverlapExcess residual
  max ((M+P+1)/2) (max ((6*M+4*P-E+9)/10) (((q+3)*M+(q+2)*P+(2*q+4))/(2*q+5)))

omit [Fintype V] in
private theorem exists_partner_repair_of_max (rows : Fin p → List V) {a b : ℕ}
    (first : ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ a ≤ ∑ i, (kept i).length)
    (second : ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ b ≤ ∑ i, (kept i).length) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ max a b ≤ ∑ i, (kept i).length := by
  rcases le_total a b with le | le
  · simpa only [max_eq_right le] using second
  · simpa only [max_eq_left le] using first

/-- The largest proved lower bound can be attained by choosing the
corresponding repair for this family. -/
theorem exists_partner_repair_at_bound (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ oppositePartnerRepairBound rows ≤ ∑ i, (kept i).length := by
  let marks := maximalCompatibleOppositeMarks rows
  have matched := maximalCompatibleOppositeMarks_compatible rows
  let residual := unmarkedOppositeRows rows marks
  let q := largestOppositeOverlapExcess residual
  have short : ∀ a ∈ orderedOppositePairs residual,
      ((residual a.1).toFinset ∩ (residual a.2).toFinset).card ≤ (q+1)+1 := by
    intro a on
    let f (t : Fin p × Fin p) := ((residual t.1).toFinset ∩ (residual t.2).toFinset).card - 2
    have excess : f a ≤ (orderedOppositePairs residual).sup f := Finset.le_sup (f := f) on
    change f a ≤ q at excess
    have hw := Nat.le_add_of_sub_le (a := ((residual a.1).toFinset ∩ (residual a.2).toFinset).card) excess
    exact hw
  unfold oppositePartnerRepairBound
  apply exists_partner_repair_of_max rows
  · obtain ⟨kept,sub,_,unique,mass⟩ := exists_half_mass_partner_repair_with_protected_cells rows simple free marks matched
    refine ⟨kept,sub,unique,?_⟩
    change ((∑ i, (rows i).length)+protectedIncidenceCount rows marks+1)/2 ≤ _
    omega
  · apply exists_partner_repair_of_max rows
    · obtain ⟨kept,sub,_,unique,mass⟩ := exists_partner_repair_with_unmarked_overlap_excess rows simple free marks matched
      refine ⟨kept,sub,unique,?_⟩
      change (6*(∑ i, (rows i).length)+4*protectedIncidenceCount rows marks-oppositePairOverlapExcess residual+9)/10 ≤ _
      simp only [residual]
      omega
    · obtain ⟨kept,sub,_,unique,mass⟩ := exists_bounded_partner_repair_with_protected_cells rows simple free marks matched
        (q+1) short
      refine ⟨kept,sub,unique,?_⟩
      change (((q+3)*(∑ i, (rows i).length)+(q+2)*protectedIncidenceCount rows marks+(2*q+4))/(2*q+5)) ≤ _
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have estimate : (q+3)*(∑ i, (rows i).length)+(q+2)*protectedIncidenceCount rows marks ≤
          (2*q+5)*(∑ i, (kept i).length) := by convert mass using 1
      omega

/-- Each component chooses its own repair and contributes its own
lower bound to the total over the system. -/
theorem exists_partner_repair_of_oppositeQuartetBlocks (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧ UniqueOppositePartnersAtVertices kept ∧
      (∑ c, oppositePartnerRepairBound (oppositeBlockRows rows (oppositeQuartetBlock rows) c)) ≤
        ∑ i, (kept i).length := by
  apply exists_opposite_partner_repair_of_blockwise_bounds rows simple _ (oppositeQuartetBlocks_closed rows) _
  intro c
  let pieces := oppositeBlockRows rows (oppositeQuartetBlock rows) c
  exact exists_partner_repair_at_bound pieces (fun i => List.filter_sublist.nodup (simple i))
    (localOrderAdmissible_of_sublist (half := true) simple (fun _ => List.filter_sublist) free)


/-- The sum of the canonical block bounds pays for the original caps
when it covers at least 119/200 of the input mass. -/
theorem regularization_list_frozen_half_five_of_oppositeQuartetBlocks {n : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (paid : 119*(∑ i, (rows i).length) ≤
      200*(∑ c, oppositePartnerRepairBound (oppositeBlockRows rows (oppositeQuartetBlock rows) c)))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_partner_mass rows simple free _ hn hp dense long
  obtain ⟨kept,sub,unique,mass⟩ := exists_partner_repair_of_oppositeQuartetBlocks rows simple
    (fun _ h => free (h.trans (by decide)))
  exact ⟨kept,sub,unique,paid.trans (Nat.mul_le_mul_left _ mass)⟩

/-- The same blockwise budget works for literal distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_oppositeQuartetBlocks {n : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (paid : 119*(∑ i, (rows i).length) ≤
      200*(∑ c, oppositePartnerRepairBound (oppositeBlockRows rows (oppositeQuartetBlock rows) c)))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,retain,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_oppositeQuartetBlocks
        rows (fun i => (valid i).2) free paid hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,retain,upper,caps⟩

end RepairBounds

end OnlineReachabilityPreservers
