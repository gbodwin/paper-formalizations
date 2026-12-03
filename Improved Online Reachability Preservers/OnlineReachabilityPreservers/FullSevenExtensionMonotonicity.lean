import OnlineReachabilityPreservers.FullSevenExtensionCharge

/-! Erasing incidences cannot increase the grouped extension charge. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

section LocalRank
variable {J V : Type*} [LinearOrder V] {pieces reduced : J → List V}

private theorem sublist_prefixRank_le (simple : ∀ j, (pieces j).Nodup)
    (sub : ∀ j, (reduced j).Sublist (pieces j)) {j : J} {x : V} (hx : x ∈ reduced j) :
    (reduced j).idxOf x ≤ (pieces j).idxOf x := by
  let dest := (pieces j).take ((pieces j).idxOf x)
  let orig := (reduced j).take ((reduced j).idxOf x)
  have subset : orig.toFinset ⊆ dest.toFinset := by
    intro y on
    have onTake : y ∈ orig := List.mem_toFinset.mp on
    have onOrig := List.mem_of_mem_take onTake
    have earlier : Before reduced j y x :=
      ⟨onOrig,hx,(List.mem_take_iff_idxOf_lt onOrig).mp onTake⟩
    have moved := listBefore_of_sublist (simple j) (sub j) earlier
    exact List.mem_toFinset.mpr ((List.mem_take_iff_idxOf_lt moved.1).mpr moved.2.2)
  have le := card_le_card subset
  rw [List.toFinset_card_of_nodup ((sub j).nodup (simple j)).take,
    List.toFinset_card_of_nodup (simple j).take,List.length_take,List.length_take,
    min_eq_left (List.idxOf_lt_length_of_mem hx).le,
    min_eq_left (List.idxOf_lt_length_of_mem ((sub j).subset hx)).le] at le
  exact le

private theorem sublist_suffixRank_le (simple : ∀ j, (pieces j).Nodup)
    (sub : ∀ j, (reduced j).Sublist (pieces j)) {j : J} {x : V} (hx : x ∈ reduced j) :
    (reduced j).length - ((reduced j).idxOf x+1) ≤
      (pieces j).length - ((pieces j).idxOf x+1) := by
  let dest := (pieces j).drop ((pieces j).idxOf x+1)
  let orig := (reduced j).drop ((reduced j).idxOf x+1)
  have subset : orig.toFinset ⊆ dest.toFinset := by
    intro y on
    obtain ⟨k,fit,equal⟩ := List.mem_drop_iff_getElem.mp (List.mem_toFinset.mp on)
    have oldRank : (reduced j).idxOf y = (reduced j).idxOf x+1+k := by
      rw [← equal]
      exact ((sub j).nodup (simple j)).idxOf_getElem _ _
    have later : Before reduced j x y :=
      ⟨hx,List.mem_of_mem_drop (List.mem_toFinset.mp on),by omega⟩
    have moved := listBefore_of_sublist (simple j) (sub j) later
    have rankFit := List.idxOf_lt_length_of_mem moved.2.1
    have arithmetic : (pieces j).idxOf x+1+((pieces j).idxOf y-((pieces j).idxOf x+1)) =
        (pieces j).idxOf y := by have := moved.2.2; omega
    apply List.mem_toFinset.mpr
    apply List.mem_drop_iff_getElem.mpr
    refine ⟨(pieces j).idxOf y-((pieces j).idxOf x+1),by omega,?_⟩
    simpa only [arithmetic] using List.getElem_idxOf rankFit
  have le := card_le_card subset
  rw [List.toFinset_card_of_nodup ((sub j).nodup (simple j)).drop,
    List.toFinset_card_of_nodup (simple j).drop,List.length_drop,List.length_drop] at le
  exact le

end LocalRank

section Grouped
variable {I J V C : Type*} [DecidableEq J] [LinearOrder V] [DecidableEq C]
variable [Fintype J] [Fintype V] [Fintype C]

/-- Restricting the pieces can eliminate nominations. For every surviving
nomination, the number of available predecessors or successors can only fall. -/
theorem groupedExtensionCharge_le_of_sublist (paths : I → List V) (pieces reduced : J → List V)
    (parent : J → I) (group : J → C) (simple : ∀ j, (pieces j).Nodup)
    (sub : ∀ j, (reduced j).Sublist (pieces j)) :
    groupedExtensionCharge paths reduced parent group ≤ groupedExtensionCharge paths pieces parent group := by
  let old := extendibleCrossingPairs paths pieces parent
  let new := extendibleCrossingPairs paths reduced parent
  have step {i x y} (h : Before reduced i x y) : Before pieces i x y :=
    listBefore_of_sublist (simple i) (sub i) h
  have pairs : new ⊆ old := by
    intro e on
    simp only [new,old,extendibleCrossingPairs,mem_filter,mem_univ,true_and] at on ⊢
    obtain ⟨apart,same,back,⟨u,left⟩,⟨w,right⟩,a,c,z,aOther,cOther,different,first,last⟩ := on
    exact ⟨apart,same,back,⟨u,step left⟩,⟨w,step right⟩,a,c,z,aOther,cOther,different,step first,step last⟩
  have prefixCost (j : J) :
      extensionPrefixLength reduced (new.image Prod.fst) j ≤ extensionPrefixLength pieces (old.image Prod.fst) j := by
    apply Finset.sup_le
    rintro ⟨i,x⟩ on
    obtain ⟨inNew,tag,hx⟩ := mem_filter.mp on
    change i = j at tag
    subst i
    have inOld := image_subset_image pairs inNew
    exact (sublist_prefixRank_le simple sub hx).trans
      (le_sup (f := fun a => (pieces j).idxOf a.2)
        (mem_filter.mpr ⟨inOld,rfl,(sub j).subset hx⟩))
  have suffixCost (j : J) :
      extensionSuffixLength reduced (new.image Prod.snd) j ≤ extensionSuffixLength pieces (old.image Prod.snd) j := by
    apply Finset.sup_le
    rintro ⟨i,x⟩ on
    obtain ⟨inNew,tag,hx⟩ := mem_filter.mp on
    change i = j at tag
    subst i
    have inOld := image_subset_image pairs inNew
    exact (sublist_suffixRank_le simple sub hx).trans
      (le_sup (f := fun a => (pieces j).length - ((pieces j).idxOf a.2 + 1))
        (mem_filter.mpr ⟨inOld,rfl,(sub j).subset hx⟩))
  exact sum_le_sum fun c _ => min_le_min (sum_le_sum fun j _ => prefixCost j)
    (sum_le_sum fun j _ => suffixCost j)

end Grouped

end OnlineReachabilityPreservers
