import OnlineReachabilityPreservers.HalfFiveOppositeQuartetRepair

/-! Separate protected opposite cohorts from four-cell residual cohorts. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
local notation "Before" => SourceAudit.BeforeIn

/-- Keep the occurrences outside the compatible marked cohorts. -/
noncomputable def unmarkedOppositeRows (rows : Fin p → List V) (marks : Fin p → V → Option (Fin p))
    (i : Fin p) : List V := (rows i).filter fun x => decide (marks i x = none)

omit [Fintype V] in
/-- Reassemble an unmarked sublist repair with the protected incidences
in their original orders, and give exact counts for each contribution. -/
theorem merge_compatible_opposite_repair (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (marks : Fin p → V → Option (Fin p))
    (matched : MarkedOppositeCohorts rows marks) (small : Fin p → List V)
    (smallSub : ∀ i, (small i).Sublist (unmarkedOppositeRows rows marks i))
    (unique : UniqueOppositePartnersAtVertices small) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧ UniqueOppositePartnersAtVertices kept ∧
      (∑ i, (rows i).length) = (∑ i, (unmarkedOppositeRows rows marks i).length) + protectedIncidenceCount rows marks ∧
      (∑ i, (kept i).length) = (∑ i, (small i).length) + protectedIncidenceCount rows marks := by
  let residual := unmarkedOppositeRows rows marks
  have residualSub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  have residualSimple (i : Fin p) := (residualSub i).nodup (simple i)
  have inside (i : Fin p) := (smallSub i).trans (residualSub i)
  let kept (i : Fin p) := (rows i).filter fun x => decide (x ∈ small i ∨ marks i x ≠ none)
  have sub (i : Fin p) : (kept i).Sublist (rows i) := List.filter_sublist
  have memKept {i x} : x ∈ kept i ↔ x ∈ rows i ∧ (x ∈ small i ∨ marks i x ≠ none) := by
    simp only [kept,List.mem_filter,decide_eq_true_eq]
  have unmarked {i x} (on : x ∈ kept i) (none : marks i x = Option.none) : x ∈ small i :=
    (memKept.mp on).2.resolve_right (fun yes => yes none)
  have lift {i x y} (step : Before kept i x y) : Before rows i x y :=
    listBefore_of_sublist (simple i) (sub i) step
  have inSmall {i x y} (step : Before kept i x y) (noX : marks i x = none) (noY : marks i y = none) :
      Before small i x y :=
    (listBefore_sublist_iff (simple i) (inside i) (unmarked step.1 noX) (unmarked step.2.1 noY)).mpr (lift step)
  have classify {x i j} (h : OppositeAtVertex kept x i j) :
      (marks i x = none ∧ OppositeAtVertex small x i j) ∨ marks i x = some j := by
    obtain ⟨y,⟨a,b⟩ | ⟨b,a⟩⟩ := h
    · rcases matched (lift a) (lift b) with h | h
      · exact Or.inl ⟨h.1,y,Or.inl ⟨inSmall a h.1 h.2.1,inSmall b h.2.2.2 h.2.2.1⟩⟩
      · exact Or.inr h.1
    · rcases matched (lift b) (lift a) with h | h
      · exact Or.inl ⟨h.2.2.1,y,Or.inr ⟨inSmall b h.1 h.2.1,inSmall a h.2.2.2 h.2.2.1⟩⟩
      · exact Or.inr h.2.2.1
  refine ⟨kept,sub,fun _ _ on yes => memKept.mpr ⟨on,Or.inr yes⟩,?_,?_⟩
  · intro x i j k ij ik
    rcases classify ij with ⟨no,edgeJ⟩ | yes <;> rcases classify ik with ⟨no',edgeK⟩ | yes'
    · exact unique edgeJ edgeK
    · simp [no] at yes'
    · simp [no'] at yes
    · exact Option.some.inj (yes.symm.trans yes')
  · let protectedSet (i : Fin p) := (rows i).toFinset.filter fun x => marks i x ≠ none
    have raw (i : Fin p) : (residual i).length + (protectedSet i).card = (rows i).length := by
      rw [← List.toFinset_card_of_nodup (residualSimple i),← List.toFinset_card_of_nodup (simple i)]
      have labels : (residual i).toFinset = (rows i).toFinset.filter fun x => marks i x = none := by
        ext x
        simp [residual,unmarkedOppositeRows]
      simp only [labels,protectedSet,card_filter_add_card_filter_not]
    have retained (i : Fin p) : (kept i).length = (small i).length + (protectedSet i).card := by
      have labels : (kept i).toFinset = (small i).toFinset ∪ protectedSet i := by
        ext x
        simp only [List.mem_toFinset,memKept,mem_union,protectedSet,mem_filter]
        exact ⟨fun ⟨on,smallOrMarked⟩ => smallOrMarked.imp id (fun yes => ⟨on,yes⟩),
          fun h => h.elim (fun has => ⟨(inside i).subset has,Or.inl has⟩) (fun ⟨on,yes⟩ => ⟨on,Or.inr yes⟩)⟩
      have apart : Disjoint (small i).toFinset (protectedSet i) := by
        refine disjoint_left.mpr (fun x on yes => ?_)
        have onResidual := (smallSub i).subset (List.mem_toFinset.mp on)
        exact (mem_filter.mp yes).2 (by
          simpa only [residual,unmarkedOppositeRows,List.mem_filter,decide_eq_true_eq] using
            (show _ from (List.mem_filter.mp onResidual).2))
      rw [← List.toFinset_card_of_nodup ((sub i).nodup (simple i)),labels,card_union_of_disjoint apart,
        List.toFinset_card_of_nodup ((inside i).nodup (simple i))]
    have orig : (∑ i, (rows i).length) = (∑ i, (residual i).length) + ∑ i, (protectedSet i).card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => (raw i).symm)
    have clean : (∑ i, (kept i).length) = (∑ i, (small i).length) + ∑ i, (protectedSet i).card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => retained i)
    exact ⟨orig,clean⟩


/-- Short unmarked opposite pairs suffice even in the presence of
arbitrarily large protected opposite cohorts. -/
theorem exists_partner_repair_of_small_unmarked_opposite_pairs (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (short : ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
      (((unmarkedOppositeRows rows marks a.1).toFinset) ∩ (unmarkedOppositeRows rows marks a.2).toFinset).card ≤ 2) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧ UniqueOppositePartnersAtVertices kept ∧
      3*(∑ i, (rows i).length) + 2*protectedIncidenceCount rows marks ≤ 5*(∑ i, (kept i).length) := by
  let residual := unmarkedOppositeRows rows marks
  have residualSub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  have residualSimple (i : Fin p) := (residualSub i).nodup (simple i)
  have residualFree : HalfBridgeFree (Before residual) 3 :=
    localOrderAdmissible_of_sublist (half := true) simple residualSub free
  obtain ⟨small,smallSub,unique,mass⟩ := exists_partner_repair_of_small_opposite_pairs residual residualSimple residualFree short
  obtain ⟨kept,sub,allMarked,partnerUnique,original,retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  refine ⟨kept,sub,allMarked,partnerUnique,?_⟩
  simp only [residual] at mass
  omega


/-- A compatible marking permits long protected cohorts in the original
system, provided each opposite pair in the unmarked restriction is short. -/
theorem regularization_list_frozen_half_five_of_small_unmarked_opposite_pairs {n : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (marks : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (short : ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
      ((unmarkedOppositeRows rows marks a.1).toFinset ∩ (unmarkedOppositeRows rows marks a.2).toFinset).card ≤ 2)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_large_partner_sublists rows simple free _ hn hp dense long
  obtain ⟨kept,sub,_,unique,mass⟩ := exists_partner_repair_of_small_unmarked_opposite_pairs rows simple
    (fun _ h => free (h.trans (by decide))) marks matched short
  exact ⟨kept,sub,unique,by omega⟩

/-- The protected-cohort argument also gives a distinct nonempty witness. -/
theorem regularization_literal_frozen_half_five_of_small_unmarked_opposite_pairs {n : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (marks : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (short : ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
      ((unmarkedOppositeRows rows marks a.1).toFinset ∩ (unmarkedOppositeRows rows marks a.2).toFinset).card ≤ 2)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 250) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_small_unmarked_opposite_pairs
        rows (fun i => (valid i).2) free marks matched short hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
