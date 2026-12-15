import OnlineReachabilityPreservers.SummitFull

/-! Any mask covering long returns suffices. The short-return charge is the same as in Ledger.split. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Citrine
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W : ℕ}
theorem split (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (large : 2 ≤ h) (pos : 0 < W) (fit : (∑ i, (rows i).length) ≤ p*W) (E : Finset (Fin p × Fin n))
    (mask : ∀ i y, Ledger.Long rows h L i y → (i,y) ∈ E) :
    ∃ pieces : ListBlockIndex rows W → List (Fin n),
      (∀ j, (pieces j).Nodup) ∧ BridgeFree (Before pieces) (h+5) ∧
      (∀ j, (pieces j).length ≤ W) ∧ (∑ j, (pieces j).length) ≤ (∑ i, (rows i).length) ∧
      (∑ i, (rows i).length) ≤ (∑ j, (pieces j).length) +
        (E.card + p*L) := by
  classical
  let J := ListBlockIndex rows W
  let parent (j : J) := j.fst
  let blocks := splitListPaths rows W
  have nd (j : J) : (blocks j).Nodup := List.filter_sublist.nodup (ss j.fst)
  have step {j x y} (s : Before blocks j x y) : Before rows (parent j) x y :=
    listBefore_of_sublist (paths := fun j : J => rows (parent j)) (ss (parent j))
      List.filter_sublist s
  obtain ⟨F,_,pay,lifted⟩ := exists_occupied_lift_of_original_incidence_mask
    (pieces := blocks) parent E (fun {_ _ _} => splitListPaths_disjoint)
  let A := F ∪ widthBoundaryIncidences rows W L
  have total := erasePieceIncidences_mass_add_loss nd univ A
  have mass : (∑ j, (blocks j).length) = ∑ i, (rows i).length := splitListPaths_size rows ss W
  rw [mass] at total
  refine ⟨erasePieceIncidences blocks A,fun j =>
    (erasePieceIncidences_sublist blocks A j).nodup (nd j),?_,fun j =>
    (erasePieceIncidences_sublist blocks A j).length_le.trans
      (localPathBlock_length _ (ss j.fst) pos _),(Nat.le_add_right _ _).trans total.le,?_⟩
  · apply fullBridgeFree_after_crossed_parent_return_erasure parent nd
      (fun {_ _ _} => step) (fun {_ _ _} => splitListPaths_disjoint) free (by omega)
    intro i j d ne same short v a other inj left right rev chain
    left
    apply mem_union.mpr
    by_cases hit : (parent i,v 0) ∈ E
    · exact Or.inl ((lifted _ _).mpr ⟨left,hit⟩)
    have path := Route.of_fin (rows := rows) v (parent ∘ a) (fun t => step (chain t))
    have gap : (rows (parent i)).idxOf (v 0) < (rows (parent i)).idxOf (v (Fin.last d)) + L := by
      apply lt_of_not_ge
      intro ge
      apply hit
      refine mask _ _ ⟨_,_,rev,ge,path,List.nodup_ofFn.mpr inj,?_,by rw [List.length_ofFn];omega⟩
      intro onPath
      obtain ⟨t,ht⟩ := List.mem_ofFn.mp onPath
      exact other t ht.symm
    exact Or.inr (mem_widthBoundaryIncidences_of_parent_span rows pos ne same left right rev gap.le)
  have num : (∑ i, (rows i).length / W) ≤ p := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [sum_mul]
    exact (sum_le_sum fun i _ => Nat.div_mul_le_self _ _).trans fit
  exact total.symm.trans_le (Nat.add_le_add le_rfl ((card_le_card inter_subset_right).trans
    ((card_union_le ..).trans (Nat.add_le_add pay
      ((widthBoundaryIncidences_card_le rows ss W L).trans (Nat.mul_le_mul_right _ num))))))


end OnlineReachabilityPreservers.Detour.Citrine
