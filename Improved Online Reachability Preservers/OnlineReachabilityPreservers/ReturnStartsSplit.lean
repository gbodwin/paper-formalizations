import OnlineReachabilityPreservers.ReturnStartsBound
import OnlineReachabilityPreservers.SpliceCopies

/-! Remove only positions with a return to an earlier block. The
unrestricted projection theorem allows multiple common vertices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.AllCrossings
open Finset Detour OrderedExpansion NarrowBudget
open HalfCrossing (Cross block)
local notation "Before" => SourceAudit.BeforeIn
variable {n p k W h : ℕ} {src kept : Fin p → List (Fin n)}
  {i j a c : Fin p} {x y z u v : Fin n}

variable {V : Type} [LinearOrder V] [Fintype V] {rows : Fin p → List V}
open scoped Sigma.Lex

theorem split (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4)) (W : ℕ) :
    ∃ pieces : ListBlockIndex rows W → List V,
      (∀ j, (pieces j).Sublist (splitListPaths rows W j)) ∧
      HalfBridgeFree (Before pieces) (h+4) ∧ Splice.Safe rows pieces Sigma.fst h ∧
      (∑ i, (rows i).length) ≤ (∑ j, (pieces j).length) + ∑ i, (starts rows W h i).length := by
  classical
  let J := ListBlockIndex rows W
  let parent (j : J) := j.fst
  let blocks := splitListPaths rows W
  have nd (j : J) : (blocks j).Nodup := List.filter_sublist.nodup (ss j.fst)
  let bad := pieceIncidences (starts rows W h) univ
  have pay : bad.card = ∑ i, (starts rows W h i).length :=
    pieceIncidences_card (fun i => List.filter_sublist.nodup (ss i)) univ
  obtain ⟨A,_,cost,lifted⟩ := exists_occupied_lift_of_original_incidence_mask
    (pieces := blocks) parent bad (fun {_ _ _} => splitListPaths_disjoint)
  let pieces := erasePieceIncidences blocks A
  have sub (j) := erasePieceIncidences_sublist blocks A j
  have safe : Splice.Safe rows pieces parent h := by
    intro i j x y a same left right rev path clean other len
    obtain ⟨on,off⟩ := mem_erasePieceIncidences.mp left
    have atY : block rows W (parent i) y = i.snd.val := (mem_localPathBlock.mp on).2
    have atX : block rows W (parent i) x = j.snd.val := by
      rw [same]
      exact (mem_localPathBlock.mp ((sub j).subset right)).2
    have weak : block rows W (parent i) x ≤ block rows W (parent i) y :=
      Nat.div_le_div_right rev.2.2.le
    rcases weak.eq_or_lt with eq|lt
    · rw [atY,atX] at eq
      cases i
      cases j
      dsimp [parent] at same eq ⊢
      subst_vars
      exact congrArg (fun u => (⟨_,u⟩ : J)) (Fin.ext eq.symm)
    exfalso
    apply off
    exact (lifted i y).mpr ⟨on,mem_pieceIncidences.mpr ⟨mem_univ _,
      mem_starts.mpr ⟨rev.2.1,_,_,path,clean,other,len,rev.1,lt⟩⟩⟩
  refine ⟨pieces,sub,?_,safe,?_⟩
  · have mono : Monotone parent := block_parent_mono (fun i => (rows i).toFinset) W
    refine Splice.project parent mono ss (fun j => (sub j).trans List.filter_sublist)
      (fun {i j} ne same {_} l r =>
        splitListPaths_disjoint ne same ((sub i).subset l) ((sub j).subset r)) ?_ free (by omega) ?_
    · intro i j ne same
      rcases contiguousBlocks_separated ne same with sep|sep
      · exact Or.inl fun {_ _} l r => sep ((sub i).subset l) ((sub j).subset r)
      exact Or.inr fun {_ _} l r => sep ((sub i).subset l) ((sub j).subset r)
    intro i j x y a same left right rev path clean other len
    exact safe same left right rev path clean other (by omega)
  have total := erasePieceIncidences_mass_add_loss nd univ A
  have mass : (∑ j, (blocks j).length) = ∑ i, (rows i).length := splitListPaths_size rows ss W
  rw [mass] at total
  exact total.symm.trans_le (Nat.add_le_add le_rfl ((card_le_card inter_subset_right).trans
    (cost.trans_eq pay)))

end OnlineReachabilityPreservers.AllCrossings
