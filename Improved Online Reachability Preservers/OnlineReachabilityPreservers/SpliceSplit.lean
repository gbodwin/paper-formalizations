import OnlineReachabilityPreservers.SpliceProject
import OnlineReachabilityPreservers.FullReturnBoundaryCover
import OnlineReachabilityPreservers.HalfSixOriginalEarlyReturnCharge
import OnlineReachabilityPreservers.DetourCycles

/-! Lift the long-return mask and charge short returns at block boundaries. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Splice
open Finset
open Beacon (far loss)
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [LinearOrder V] [Fintype V] {p W h : ℕ} {rows : Fin p → List V}

theorem split (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4))
    (pos : 0 < W) (fit : (∑ i, (rows i).length) ≤ p*W) (D L : ℕ) :
    ∃ pieces : ListBlockIndex rows W → List V,
      (∀ j, (pieces j).Sublist (splitListPaths rows W j)) ∧ HalfBridgeFree (Before pieces) (h+4) ∧
      Safe rows pieces Sigma.fst h ∧
      (∀ j, (pieces j).length ≤ W) ∧ (∑ j, (pieces j).length) ≤ (∑ i, (rows i).length) ∧
      (∑ i, (rows i).length) ≤ (∑ j, (pieces j).length) +
        (p*(L+h) + Fintype.card V*(D+h+1) + (far rows h D L L).card + p*L) := by
  classical
  let J := ListBlockIndex rows W
  let parent (j : J) := j.fst
  let blocks := splitListPaths rows W
  have nd (j : J) : (blocks j).Nodup := List.filter_sublist.nodup (ss j.fst)
  obtain ⟨E,cost,near⟩ := loss rows h D L L
  obtain ⟨F,_,pay,lifted⟩ := exists_occupied_lift_of_original_incidence_mask
    (pieces := blocks) parent E (fun {_ _ _} => splitListPaths_disjoint)
  let A := F ∪ widthBoundaryIncidences rows W L
  have total := erasePieceIncidences_mass_add_loss nd univ A
  have mass : (∑ j, (blocks j).length) = ∑ i, (rows i).length := splitListPaths_size rows ss W
  rw [mass] at total
  let pieces := erasePieceIncidences blocks A
  have sub (j) := erasePieceIncidences_sublist blocks A j
  have sameBlock {i j : J} {x y a} (same : parent i = parent j)
      (left : y ∈ pieces i) (right : x ∈ pieces j) (rev : Before rows (parent i) x y)
      (path : Route rows y x a) (clean : a.Nodup) (other : parent i ∉ a) (len : a.length ≤ h) :
      i = j := by
    by_contra ne
    obtain ⟨on,off⟩ := mem_erasePieceIncidences.mp left
    have miss : (parent i,y) ∉ E := fun hit =>
      off (mem_union_left _ ((lifted _ _).mpr ⟨on,hit⟩))
    have gap := near _ _ _ _ miss rev path clean other len
    exact off (mem_union_right _ (mem_widthBoundaryIncidences_of_parent_span rows pos
      ne same on ((sub j).subset right) rev gap.le))
  refine ⟨pieces,sub,?_,(fun {_ _ _ _ _} => sameBlock),fun j => (sub j).length_le.trans
    (localPathBlock_length _ (ss j.fst) pos _),(Nat.le_add_right _ _).trans total.le,?_⟩
  · have mono : Monotone parent := block_parent_mono (fun i => (rows i).toFinset) W
    refine project parent mono ss (fun j => (sub j).trans List.filter_sublist)
      (fun {i j} ne same {_} l r =>
        splitListPaths_disjoint ne same ((sub i).subset l) ((sub j).subset r)) ?_ free (by omega) ?_
    · intro i j ne same
      rcases contiguousBlocks_separated ne same with sep|sep
      · exact Or.inl fun {_ _} l r => sep ((sub i).subset l) ((sub j).subset r)
      exact Or.inr fun {_ _} l r => sep ((sub i).subset l) ((sub j).subset r)
    intro i j x y a same left right rev path clean other len
    exact sameBlock same left right rev path clean other (by omega)
  have num : (∑ i, (rows i).length / W) ≤ p := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [sum_mul]
    exact (sum_le_sum fun i _ => Nat.div_mul_le_self _ _).trans fit
  exact total.symm.trans_le (Nat.add_le_add le_rfl ((card_le_card inter_subset_right).trans
    ((card_union_le ..).trans (Nat.add_le_add (pay.trans cost)
      ((widthBoundaryIncidences_card_le rows ss W L).trans (Nat.mul_le_mul_right _ num))))))

end OnlineReachabilityPreservers.Detour.Splice
