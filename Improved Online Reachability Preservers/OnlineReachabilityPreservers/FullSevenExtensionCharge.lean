import OnlineReachabilityPreservers.FullSevenContiguousExtensionCleaning

/-! Exact accounting for overlapping extension deletions on each piece. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

section
variable {J V : Type*} [DecidableEq J] [LinearOrder V]

/-- The longest nominated prefix in this piece. Nonoccurring nominations
have no effect. -/
def extensionPrefixLength (pieces : J → List V) (starts : Finset (J × V)) (j : J) : ℕ :=
  (starts.filter fun a => a.1 = j ∧ a.2 ∈ pieces j).sup fun a => (pieces j).idxOf a.2

/-- The longest nominated suffix in this piece. -/
def extensionSuffixLength (pieces : J → List V) (ends : Finset (J × V)) (j : J) : ℕ :=
  (ends.filter fun a => a.1 = j ∧ a.2 ∈ pieces j).sup
    fun a => (pieces j).length - ((pieces j).idxOf a.2 + 1)

theorem extensionPrefixLength_le (pieces : J → List V) (starts : Finset (J × V)) (j : J) :
    extensionPrefixLength pieces starts j ≤ (pieces j).length := by
  unfold extensionPrefixLength
  exact Finset.sup_le fun _a ha => (List.idxOf_lt_length_of_mem (mem_filter.mp ha).2.2).le

theorem extensionSuffixLength_le (pieces : J → List V) (ends : Finset (J × V)) (j : J) :
    extensionSuffixLength pieces ends j ≤ (pieces j).length :=
  Finset.sup_le fun _a _ => Nat.sub_le _ _

/-- A mark lies within the longest prefix or suffix of its own piece. -/
theorem mem_crossedExtensionDeletions_iff_extreme_ranks (pieces : J → List V)
    (starts ends : Finset (J × V)) (j : J) (v : V) :
    (j,v) ∈ crossedExtensionDeletions pieces starts ends ↔ v ∈ pieces j ∧
      ((pieces j).idxOf v < extensionPrefixLength pieces starts j ∨
        (pieces j).length - extensionSuffixLength pieces ends j ≤ (pieces j).idxOf v) := by
  rw [mem_crossedExtensionDeletions]
  constructor
  · rintro (⟨x,choice,step⟩ | ⟨y,choice,step⟩)
    · exact ⟨step.1,Or.inl (Finset.lt_sup_iff.mpr
        ⟨(j,x),mem_filter.mpr ⟨choice,rfl,step.2.1⟩,step.2.2⟩)⟩
    · have inNominations : (j,y) ∈ ends.filter (fun a => a.1 = j ∧ a.2 ∈ pieces j) :=
        mem_filter.mpr ⟨choice,rfl,step.1⟩
      have large : (pieces j).length - ((pieces j).idxOf y + 1) ≤ extensionSuffixLength pieces ends j :=
        le_sup (f := fun a => (pieces j).length - ((pieces j).idxOf a.2 + 1)) inNominations
      have less := step.2.2
      exact ⟨step.2.1,Or.inr (by omega)⟩
  · rintro ⟨on,early | late⟩
    · obtain ⟨⟨i,x⟩,chosen,less⟩ := Finset.lt_sup_iff.mp early
      obtain ⟨selected,same,existsX⟩ := mem_filter.mp chosen
      change i = j at same
      subst i
      exact Or.inl ⟨x,selected,on,existsX,less⟩
    · have inRange := List.idxOf_lt_length_of_mem on
      have enough : (pieces j).length - ((pieces j).idxOf v + 1) < extensionSuffixLength pieces ends j := by
        omega
      obtain ⟨⟨i,y⟩,chosen,large⟩ := Finset.lt_sup_iff.mp enough
      obtain ⟨selected,same,existsY⟩ := mem_filter.mp chosen
      change i = j at same
      subst i
      change (pieces j).length - ((pieces j).idxOf v + 1) <
        (pieces j).length - ((pieces j).idxOf y + 1) at large
      exact Or.inr ⟨y,selected,existsY,on,by omega⟩

/-- Each piece pays only for its two most extensive nominations.
Overlap is counted once, including when the whole piece is erased. -/
theorem crossedExtensionDeletions_card_eq [Fintype J] (pieces : J → List V)
    (simple : ∀ j, (pieces j).Nodup) (starts ends : Finset (J × V)) :
    (crossedExtensionDeletions pieces starts ends).card =
      ∑ j, min (pieces j).length (extensionPrefixLength pieces starts j + extensionSuffixLength pieces ends j) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := (univ : Finset J)) (by simp)]
  apply sum_congr rfl
  intro j _
  let row := pieces j
  let A := extensionPrefixLength pieces starts j
  let B := extensionSuffixLength pieces ends j
  let kept := Ico A (row.length-B)
  let removed := range row.length \ kept
  have keptFits : kept ⊆ range row.length := by
    intro r hr
    exact mem_range.mpr ((mem_Ico.mp hr).2.trans_le (Nat.sub_le _ _))
  have count : removed.card = min row.length (A+B) := by
    rw [card_sdiff_of_subset keptFits,card_range,Nat.card_Ico]
    omega
  rw [←count]
  refine card_bij (fun x _ => row.idxOf x.2) ?_ ?_ ?_
  · rintro ⟨i,v⟩ h
    obtain ⟨mark,same⟩ := mem_filter.mp h
    change i = j at same
    subst i
    obtain ⟨on,extreme⟩ := (mem_crossedExtensionDeletions_iff_extreme_ranks pieces starts ends j v).mp mark
    refine mem_sdiff.mpr ⟨mem_range.mpr (List.idxOf_lt_length_of_mem on),?_⟩
    intro within
    exact extreme.elim (Nat.not_lt_of_ge (mem_Ico.mp within).1)
      (Nat.not_le_of_gt (mem_Ico.mp within).2)
  · rintro ⟨i,v⟩ hx ⟨l,w⟩ hy equal
    obtain ⟨markV,eqV⟩ := mem_filter.mp hx
    obtain ⟨markW,eqW⟩ := mem_filter.mp hy
    change i = j at eqV
    change l = j at eqW
    subst i
    subst l
    have onV := ((mem_crossedExtensionDeletions_iff_extreme_ranks pieces starts ends j v).mp markV).1
    have onW := ((mem_crossedExtensionDeletions_iff_extreme_ranks pieces starts ends j w).mp markW).1
    exact Prod.ext rfl (congrArg Subtype.val
      ((pathPositions row (simple j)).injective (Fin.ext equal) :
        (⟨v,onV⟩ : {u // u ∈ row}) = ⟨w,onW⟩))
  · intro r hr
    obtain ⟨inside,outside⟩ := mem_sdiff.mp hr
    let v := (pathPositions row (simple j)).symm ⟨r,mem_range.mp inside⟩
    have rank : row.idxOf v.val = r :=
      congrArg Fin.val ((pathPositions row (simple j)).apply_symm_apply _)
    refine ⟨(j,v.val),mem_filter.mpr ⟨?_,rfl⟩,rank⟩
    apply (mem_crossedExtensionDeletions_iff_extreme_ranks pieces starts ends j v.val).mpr
    refine ⟨v.property,?_⟩
    have noInterval : ¬ (A≤r ∧ r<row.length-B) := fun both => outside (mem_Ico.mpr both)
    change row.idxOf v.val < A ∨ row.length-B ≤ row.idxOf v.val
    omega

end

section Grouped

variable {I J V C : Type*} [DecidableEq J] [LinearOrder V] [DecidableEq C]
variable [Fintype J] [Fintype V] [Fintype C]

/-- In each group of pieces pay the cheaper of marking all starts and
marking all ends. Repeated nominations on one piece incur just one length. -/
noncomputable def groupedExtensionCharge (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (group : J → C) : ℕ :=
  let pairs := extendibleCrossingPairs paths pieces parent
  ∑ c, min
    (∑ j ∈ univ.filter (fun j => group j = c), extensionPrefixLength pieces (pairs.image Prod.fst) j)
    (∑ j ∈ univ.filter (fun j => group j = c), extensionSuffixLength pieces (pairs.image Prod.snd) j)

/-- A group can choose starts or ends independently whenever
every extendible crossed return has both endpoint pieces in the same group. -/
theorem exists_crossedTwoStepExtensionCover_of_grouped_charge
    (paths : I → List V) (pieces : J → List V) (parent : J → I)
    (simple : ∀ j, (pieces j).Nodup) (group : J → C)
    (grouped : ∀ e ∈ extendibleCrossingPairs paths pieces parent, group e.1.1 = group e.2.1) :
    ∃ starts ends : Finset (J × V), CrossedTwoStepExtensionCover paths pieces parent starts ends ∧
      (crossedExtensionDeletions pieces starts ends).card = groupedExtensionCharge paths pieces parent group := by
  let pairs := extendibleCrossingPairs paths pieces parent
  let left := pairs.image Prod.fst
  let right := pairs.image Prod.snd
  let A := extensionPrefixLength pieces left
  let B := extensionSuffixLength pieces right
  let rows (c : C) := univ.filter (fun j => group j = c)
  let cheaper (c : C) := (∑ j ∈ rows c, A j) ≤ ∑ j ∈ rows c, B j
  let starts := left.filter (fun a => cheaper (group a.1))
  let ends := right.filter (fun a => ¬cheaper (group a.1))
  refine ⟨starts,ends,?_,?_⟩
  · intro i j a c x y z apart same aOther cOther distinct _ _ reverse first last extendLeft extendRight
    let e := ((i,x),(j,y))
    have pair : e ∈ pairs := by
      simp only [pairs,extendibleCrossingPairs,mem_filter,mem_univ,true_and]
      exact ⟨apart,same,reverse,extendLeft,extendRight,a,c,z,aOther,cOther,distinct,first,last⟩
    by_cases usePrefix : cheaper (group i)
    · exact Or.inl (mem_filter.mpr ⟨mem_image.mpr ⟨e,pair,rfl⟩,usePrefix⟩)
    · have sameGroup : group i = group j := grouped e pair
      exact Or.inr (mem_filter.mpr ⟨mem_image.mpr ⟨e,pair,rfl⟩,sameGroup ▸ usePrefix⟩)
  · rw [crossedExtensionDeletions_card_eq pieces simple starts ends]
    have localCharge (j : J) :
        min (pieces j).length (extensionPrefixLength pieces starts j + extensionSuffixLength pieces ends j) =
          if cheaper (group j) then A j else B j := by
      by_cases usePrefix : cheaper (group j)
      · have prefixPaid : extensionPrefixLength pieces starts j = A j := by
          unfold extensionPrefixLength A
          congr 1
          ext x
          simp only [starts,mem_filter]
          exact ⟨fun ⟨⟨hx,_⟩,tail⟩ => ⟨hx,tail⟩,
            fun ⟨hx,same,on⟩ => ⟨⟨hx,same.symm ▸ usePrefix⟩,same,on⟩⟩
        have suffixPaid : extensionSuffixLength pieces ends j = 0 := by
          have empty : ends.filter (fun a => a.1 = j ∧ a.2 ∈ pieces j) = ∅ := by
            ext x
            simp only [ends,mem_filter,notMem_empty,iff_false]
            rintro ⟨⟨_,no⟩,same,_⟩
            exact no (same.symm ▸ usePrefix)
          simp only [extensionSuffixLength,empty,sup_empty,Nat.bot_eq_zero]
        rw [prefixPaid,suffixPaid,Nat.add_zero,ite_eq_left usePrefix]
        exact min_eq_right (extensionPrefixLength_le pieces left j)
      · have prefixPaid : extensionPrefixLength pieces starts j = 0 := by
          have empty : starts.filter (fun a => a.1 = j ∧ a.2 ∈ pieces j) = ∅ := by
            ext x
            simp only [starts,mem_filter,notMem_empty,iff_false]
            rintro ⟨⟨_,yes⟩,same,_⟩
            exact usePrefix (same ▸ yes)
          simp only [extensionPrefixLength,empty,sup_empty,Nat.bot_eq_zero]
        have suffixPaid : extensionSuffixLength pieces ends j = B j := by
          unfold extensionSuffixLength B
          congr 1
          ext x
          simp only [ends,mem_filter]
          exact ⟨fun ⟨⟨hx,_⟩,tail⟩ => ⟨hx,tail⟩,
            fun ⟨hx,same,on⟩ => ⟨⟨hx,same.symm ▸ usePrefix⟩,same,on⟩⟩
        rw [prefixPaid,suffixPaid,Nat.zero_add,ite_eq_right usePrefix]
        exact min_eq_right (extensionSuffixLength_le pieces right j)
    simp_rw [localCharge]
    rw [←Finset.sum_fiberwise (s := (univ : Finset J)) (g := group)]
    apply sum_congr rfl
    intro c _
    change (∑ j ∈ rows c, if cheaper (group j) then A j else B j) =
      min (∑ j ∈ rows c, A j) (∑ j ∈ rows c, B j)
    by_cases usePrefix : cheaper c
    · rw [min_eq_left usePrefix]
      exact sum_congr rfl fun j hj => ite_eq_left ((mem_filter.mp hj).2.symm ▸ usePrefix)
    · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge usePrefix))]
      exact sum_congr rfl fun j hj => ite_eq_right ((mem_filter.mp hj).2.symm ▸ usePrefix)

end Grouped

/-- With unique intersections and consecutive blocks, the grouped cost
may be charged independently to each original row. -/
theorem regularization_list_frozen_full_seven_of_parent_extension_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (budget : let M := ∑ i, (paths i).length
      groupedExtensionCharge paths (splitListPaths paths (4*M/p)) Sigma.fst Sigma.fst ≤ M/3) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_contiguous_extension_cover paths simple free hn hp dense long
    (splitListPaths_no_one_step_return_of_unique_intersections paths simple unique _) ?_
  let L := 4*(∑ i, (paths i).length)/p
  let J := ListBlockIndex paths L
  let pieces := splitListPaths paths L
  let parent := fun i : J => i.fst
  obtain ⟨starts,ends,cover,cost⟩ := exists_crossedTwoStepExtensionCover_of_grouped_charge
    paths pieces parent (fun i => List.filter_sublist.nodup (simple i.fst)) parent (by
      intro e he
      simp only [extendibleCrossingPairs,mem_filter,mem_univ,true_and] at he
      exact he.2.1)
  exact ⟨starts,ends,cover,cost.le.trans budget⟩

end OnlineReachabilityPreservers
