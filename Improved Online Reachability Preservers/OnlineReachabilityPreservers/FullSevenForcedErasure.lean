import OnlineReachabilityPreservers.FullSevenForcedCharge

/-! Delete at most a third of the incidences in a linear full-seven family. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset ForcedTurn
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ}

theorem fullSeven_third_erasure (rows : Fin p → List (Fin n)) (hn : 0 < n)
    (ss : ∀ i, (rows i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (free : BridgeFree (Before rows) 7) :
    ∃ D : Finset (Fin p × Fin n), NoDirectedComparisonTriangle (erasePieceIncidences rows D) ∧
      3*(pieceIncidences rows univ ∩ D).card ≤ ∑ i, (rows i).length := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let U := pieceIncidences rows univ
  let E : Finset (Finset (Fin p × Fin n)) := univ.filter fun e =>
    ∃ P Q T y x z, Before rows P y x ∧ Before rows Q x z ∧ Before rows T z y ∧
      e = corners P Q T y x z
  obtain ⟨F,spec⟩ := charge_function (@unique) free
  have large : ∀ e ∈ E, 6 ≤ e.card := by
    intro e he
    obtain ⟨P,Q,T,y,x,z,a,b,c,rfl⟩ := (mem_filter.mp he).2
    have pq := distinct (@unique) a b c
    have qt := distinct (@unique) b c a
    have pt := (distinct (@unique) c a b).symm
    simp [corners,card_insert_of_notMem,pq,qt,pt,listBefore_ne a,listBefore_ne b,listBefore_ne c]
  have inside : ∀ e ∈ E, e ⊆ U := by
    intro e he
    obtain ⟨P,Q,T,y,x,z,a,b,c,rfl⟩ := (mem_filter.mp he).2
    intro w hw
    simp only [corners,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply mem_pieceIncidences.mpr <;> refine ⟨mem_univ _,?_⟩
    exacts [a.1,a.2.1,b.1,b.2.1,c.1,c.2.1]
  have charge : ∀ e ∈ E, 2 ≤ (U.filter fun w => F w = e).card := by
    intro e he
    obtain ⟨P,Q,T,y,x,z,a,b,c,rfl⟩ := (mem_filter.mp he).2
    let S := U.filter fun w => F w = corners P Q T y x z
    have h : (T,y) ∈ S ∨ (Q,z) ∈ S := (spec a b c).imp
      (fun h => mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,c.2.1⟩,h⟩)
      (fun h => mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,b.2.1⟩,h⟩)
    have i : (Q,z) ∈ S ∨ (P,x) ∈ S := (spec c a b).imp
      (fun h => mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,b.2.1⟩,h.trans (rotate ..).symm⟩)
      (fun h => mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,a.2.1⟩,h.trans (rotate ..).symm⟩)
    have j : (P,x) ∈ S ∨ (T,y) ∈ S := (spec b c a).imp
      (fun h => mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,a.2.1⟩,h.trans (rotate ..)⟩)
      (fun h => mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,c.2.1⟩,h.trans (rotate ..)⟩)
    change 1 < S.card
    apply one_lt_card.mpr
    rcases h with h|h
    · rcases i with i|i
      · exact ⟨_,h,_,i,fun eq => distinct (@unique) b c a (congrArg Prod.fst eq.symm)⟩
      exact ⟨_,h,_,i,fun eq => distinct (@unique) c a b (congrArg Prod.fst eq)⟩
    rcases j with j|j
    · exact ⟨_,h,_,j,fun eq => distinct (@unique) a b c (congrArg Prod.fst eq.symm)⟩
    exact ⟨_,h,_,j,fun eq => distinct (@unique) b c a (congrArg Prod.fst eq)⟩
  obtain ⟨D,cost,hit⟩ := charged_cover E large inside F charge
  refine ⟨D,?_,(Nat.mul_le_mul_left _ (card_le_card inter_subset_right)).trans
    (cost.trans_eq (pieceIncidences_card ss univ))⟩
  intro P Q T y x z a b c
  have lift {i s t} (h : Before (erasePieceIncidences rows D) i s t) : Before rows i s t :=
    listBefore_of_sublist (ss i) (erasePieceIncidences_sublist rows D i) h
  obtain ⟨w,hw,on⟩ := hit (corners P Q T y x z)
    (mem_filter.mpr ⟨mem_univ _,P,Q,T,y,x,z,lift a,lift b,lift c,rfl⟩)
  simp only [corners,mem_insert,mem_singleton] at on
  rcases on with rfl|rfl|rfl|rfl|rfl|rfl
  exacts [(mem_erasePieceIncidences.mp a.1).2 hw,(mem_erasePieceIncidences.mp a.2.1).2 hw,
    (mem_erasePieceIncidences.mp b.1).2 hw,(mem_erasePieceIncidences.mp b.2.1).2 hw,
    (mem_erasePieceIncidences.mp c.1).2 hw,(mem_erasePieceIncidences.mp c.2.1).2 hw]

end OnlineReachabilityPreservers
