import DirectedFlowCutGap.MinimalInventoryCuts
import Mathlib.Combinatorics.SetFamily.LYM

/-! An inclusion-minimal local cut inventory is an antichain on the
available positive coordinates. -/
namespace DirectedFlowCutGap.MinimalInventoryAntichain

open MinimalInventoryCuts (keep mem_keep keep_subset)

theorem sublist_filter_mem {E : Type} [DecidableEq E] {axis choice : List E}
    (distinct : axis.Nodup) (sub : List.Sublist choice axis) :
    axis.filter (fun e => decide (e ∈ choice)) = choice := by
  let keepEdge (e : E) := decide (e ∈ choice)
  have self : choice.filter keepEdge = choice := List.filter_eq_self.mpr
    (fun _ member => decide_eq_true member)
  have filtered := sub.filter keepEdge
  rw [self] at filtered
  have same : (axis.filter keepEdge).toFinset = choice.toFinset := by
    ext e
    simp only [List.mem_toFinset,List.mem_filter,keepEdge,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun member => sub.subset member
  have selected := List.toFinset_card_of_nodup (distinct.filter keepEdge)
  have original := List.toFinset_card_of_nodup (distinct.sublist sub)
  exact (filtered.eq_of_length (original.symm.trans ((congrArg Finset.card same).symm.trans selected))).symm

theorem sublist_toFinset_injective {E : Type} [DecidableEq E] {axis : List E}
    (distinct : axis.Nodup) {L R : List E} (left : List.Sublist L axis) (right : List.Sublist R axis)
    (same : L.toFinset = R.toFinset) : L = R := by
  rw [← sublist_filter_mem distinct left,← sublist_filter_mem distinct right]
  apply List.filter_congr
  intro e _
  have mem : e ∈ L ↔ e ∈ R := by
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp same e
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using mem)

theorem minimal_distinct_bound {E : Type} [DecidableEq E] (choices : List (Finset E)) (ground : Finset E)
    (inside : ∀ X ∈ choices, X ⊆ ground) (distinct : choices.Nodup) :
    (keep choices).length ≤ ground.card.choose (ground.card/2) := by
  classical
  let base := (keep choices).toFinset
  have kept (X : Finset E) (member : X ∈ base) : X ∈ keep choices := List.mem_toFinset.mp member
  let restrict (X : Finset E) : Finset {e // e ∈ ground} :=
    Finset.univ.filter fun e => e.val ∈ X
  have orderReflect (X Y : Finset E) (contained : X ⊆ ground) (sub : restrict X ⊆ restrict Y) :
      X ⊆ Y := by
    intro e member
    have found : (⟨e,contained member⟩ : {e // e ∈ ground}) ∈ restrict X :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,member⟩
    exact (Finset.mem_filter.mp (sub found)).2
  have inject : Set.InjOn restrict base := by
    intro X left Y right same
    have x := inside X (keep_subset choices (kept X left))
    have y := inside Y (keep_subset choices (kept Y right))
    exact Finset.Subset.antisymm (orderReflect X Y x (same ▸ Finset.Subset.refl _))
      (orderReflect Y X y (same.symm ▸ Finset.Subset.refl _))
  let image := base.image restrict
  have antichain : IsAntichain (· ⊆ ·) (image : Set (Finset {e // e ∈ ground})) := by
    intro U hitU V hitV different sub
    obtain ⟨X,inX,rfl⟩ := Finset.mem_image.mp hitU
    obtain ⟨Y,inY,rfl⟩ := Finset.mem_image.mp hitV
    have x := inside X (keep_subset choices (kept X inX))
    have proper : X ⊂ Y := Finset.ssubset_iff_subset_ne.mpr
      ⟨orderReflect X Y x sub,fun same => different (congrArg restrict same)⟩
    exact ((mem_keep choices Y).mp (kept Y inY)).2 X (keep_subset choices (kept X inX)) proper
  have count := antichain.sperner
  have baseCard : base.card = (keep choices).length := List.toFinset_card_of_nodup (distinct.filter _)
  have dim : Fintype.card {e // e ∈ ground} = ground.card := Fintype.card_coe ground
  rw [show image.card = base.card from Finset.card_image_of_injOn inject,baseCard,dim] at count
  exact count

end DirectedFlowCutGap.MinimalInventoryAntichain
