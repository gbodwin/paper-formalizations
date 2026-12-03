import OnlineReachabilityPreservers.FullSevenExtensionCharge

/-! Charge each later block at most once for its longest repair prefix. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

private theorem laterBlockSlots_card_le {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) {width : ℕ} (widthPos : 0 < width) :
    ((univ : Finset (ListBlockIndex paths width)).filter (fun j => 0<j.snd.val)).card ≤
      (∑ i, (paths i).length)/width := by
  let J := ListBlockIndex paths width
  let first : Fin p ↪ J := ⟨fun i => ⟨i,⟨0,Nat.zero_lt_succ _⟩⟩,
    fun _ _ eq => congrArg Sigma.fst eq⟩
  let firsts := (univ : Finset (Fin p)).map first
  have firstCount : firsts.card = p := by simp [firsts]
  have bound : Fintype.card J ≤ p + (∑ i, (paths i).length)/width := by
    simpa only [J,Fintype.card_fin,List.toFinset_card_of_nodup (simple _)] using
      (blockIndex_card_precise (fun i => (paths i).toFinset) widthPos)
  have difference : ((univ : Finset J).filter (fun j => 0<j.snd.val)) = univ \ firsts := by
    ext j
    have identifies : j ∈ firsts ↔ j.snd.val = 0 := by
      constructor
      · intro found
        obtain ⟨i,_,rfl⟩ := mem_map.mp found
        rfl
      · intro zero
        obtain ⟨i,b⟩ := j
        exact mem_map.mpr ⟨i,mem_univ _,congrArg (Sigma.mk i) (Fin.ext zero.symm)⟩
    simp only [mem_filter,mem_univ,true_and,mem_sdiff,identifies,Nat.pos_iff_ne_zero]
  rw [difference,card_sdiff_of_subset (subset_univ _),card_univ,firstCount]
  change Fintype.card J - p ≤ _
  exact Nat.sub_le_of_le_add (bound.trans_eq (Nat.add_comm _ _))

private theorem backwardBlock_lt {n p width : ℕ} {paths : Fin p → List (Fin n)}
    {i j : ListBlockIndex paths width} {x y : Fin n}
    (apart : i ≠ j) (same : i.fst = j.fst)
    (onX : x ∈ splitListPaths paths width i) (onY : y ∈ splitListPaths paths width j)
    (back : Before paths i.fst y x) : j.snd.val < i.snd.val := by
  have atX := (mem_localPathBlock.mp onX).2
  have atY : (paths i.fst).idxOf y/width = j.snd.val :=
    same.symm ▸ (mem_localPathBlock.mp onY).2
  have earlier := Nat.div_le_div_right (c := width) back.2.2.le
  rw [atX,atY] at earlier
  have distinct : j.snd.val ≠ i.snd.val := by
    intro equal
    apply apart
    rcases i with ⟨a,s⟩
    rcases j with ⟨b,t⟩
    change a = b at same
    subst b
    exact congrArg (Sigma.mk a) (Fin.ext equal.symm)
  exact lt_of_le_of_ne earlier distinct

/-- Only noninitial blocks receive a prefix nomination. If each nominated
prefix is bounded by `margin`, the exact union costs at most `margin`
times the number of extra block slots. -/
theorem exists_contiguous_crossedExtensionCover_of_prefix_bound {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    {width margin : ℕ} (widthPos : 0<width)
    (fits : let pieces := splitListPaths paths width
      ∀ e ∈ extendibleCrossingPairs paths pieces Sigma.fst, (pieces e.1.1).idxOf e.1.2 ≤ margin) :
    let pieces := splitListPaths paths width
    ∃ starts : Finset (ListBlockIndex paths width × Fin n),
      CrossedTwoStepExtensionCover paths pieces Sigma.fst starts ∅ ∧
      (crossedExtensionDeletions pieces starts ∅).card ≤ margin*((∑ i, (paths i).length)/width) := by
  let J := ListBlockIndex paths width
  let pieces := splitListPaths paths width
  let pairs := extendibleCrossingPairs paths pieces Sigma.fst
  let starts := pairs.image Prod.fst
  let later := (univ : Finset J).filter (fun j => 0<j.snd.val)
  have notFirst (e : (J × Fin n) × (J × Fin n)) (he : e ∈ pairs) : 0<e.1.1.snd.val := by
    rcases e with ⟨⟨i,x⟩,⟨j,y⟩⟩
    simp only [pairs,extendibleCrossingPairs,mem_filter,mem_univ,true_and] at he
    obtain ⟨apart,same,back,⟨u,hx⟩,⟨w,hy⟩,_⟩ := he
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (backwardBlock_lt apart same hx.2.1 hy.1 back)
  refine ⟨starts,?_,?_⟩
  · intro i j a c x y z apart same aOther cOther distinct _ _ reverse first last extendLeft extendRight
    refine Or.inl (mem_image.mpr ⟨((i,x),(j,y)),?_,rfl⟩)
    simp only [pairs,extendibleCrossingPairs,mem_filter,mem_univ,true_and]
    exact ⟨apart,same,reverse,extendLeft,extendRight,a,c,z,aOther,cOther,distinct,first,last⟩
  · rw [crossedExtensionDeletions_card_eq pieces (fun j => List.filter_sublist.nodup (simple j.fst))]
    have onlyPrefixes (j : J) : extensionSuffixLength pieces ∅ j = 0 := by
      simp [extensionSuffixLength]
    have noInitial (j : J) (notLater : j ∉ later) : extensionPrefixLength pieces starts j = 0 := by
      have empty : starts.filter (fun a => a.1 = j ∧ a.2 ∈ pieces j) = ∅ := by
        ext x
        simp only [mem_filter,notMem_empty,iff_false]
        rintro ⟨hx,same,_⟩
        obtain ⟨e,he,rfl⟩ := mem_image.mp hx
        exact notLater (mem_filter.mpr ⟨mem_univ _,same ▸ notFirst e he⟩)
      simp only [extensionPrefixLength,empty,sup_empty,Nat.bot_eq_zero]
    have localCap (j : J) : extensionPrefixLength pieces starts j ≤ margin := by
      unfold extensionPrefixLength
      apply Finset.sup_le
      intro a ha
      obtain ⟨inStarts,same,_⟩ := mem_filter.mp ha
      obtain ⟨e,he,rfl⟩ := mem_image.mp inStarts
      exact same ▸ fits e he
    simp_rw [onlyPrefixes,Nat.add_zero,min_eq_right (extensionPrefixLength_le pieces starts _)]
    calc
      (∑ j : J, extensionPrefixLength pieces starts j) =
          ∑ j ∈ later, extensionPrefixLength pieces starts j := by
        symm
        exact sum_filter_of_ne (fun j _ h => by_contra fun notLater =>
          h (noInitial j (fun member => notLater (mem_filter.mp member).2)))
      _ ≤ ∑ _j ∈ later, margin := sum_le_sum fun j _ => localCap j
      _ = margin*later.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (laterBlockSlots_card_le paths simple widthPos)

private theorem idxOf_localPathBlock_le_mod {V : Type*} [LinearOrder V] (row : List V)
    (simple : row.Nodup) {width block : ℕ} {x : V} (inside : x ∈ localPathBlock row width block) :
    (localPathBlock row width block).idxOf x ≤ row.idxOf x % width := by
  let piece := localPathBlock row width block
  let r := piece.idxOf x
  let t := row.idxOf x % width
  have pos : r < piece.length := List.idxOf_lt_length_of_mem inside
  have pieceSimple : piece.Nodup := List.filter_sublist.nodup simple
  let prev (j : Fin r) := piece[j.val]'(j.isLt.trans pos)
  have comesBefore (j : Fin r) : row.idxOf (prev j) < row.idxOf x := by
    let rows : Unit → List V := fun _ => row
    let blocks : Unit → List V := fun _ => piece
    have h : Before blocks () (prev j) x := by
      have rank : piece.idxOf (prev j) = j.val := pieceSimple.idxOf_getElem _ _
      exact ⟨List.getElem_mem _,inside,rank.symm ▸ j.isLt⟩
    exact (listBefore_of_sublist (paths := rows) (cut := blocks) simple List.filter_sublist h).2.2
  have inBlock (j : Fin r) : row.idxOf (prev j)/width = block :=
    (mem_localPathBlock.mp (List.getElem_mem (j.isLt.trans pos))).2
  have xBlock := (mem_localPathBlock.mp inside).2
  have modLess (j : Fin r) : row.idxOf (prev j)%width<t := by
    change row.idxOf (prev j)%width < row.idxOf x%width
    have atPrev := Nat.mod_add_div (row.idxOf (prev j)) width
    have atX := Nat.mod_add_div (row.idxOf x) width
    rw [inBlock j] at atPrev
    rw [xBlock] at atX
    have earlier := comesBefore j
    omega
  let inject (j : Fin r) : Fin t := ⟨row.idxOf (prev j)%width,modLess j⟩
  have distinct : Function.Injective inject := by
    intro i j equal
    have same : row.idxOf (prev i)%width = row.idxOf (prev j)%width := congrArg Fin.val equal
    have atFirst := Nat.mod_add_div (row.idxOf (prev i)) width
    have atLast := Nat.mod_add_div (row.idxOf (prev j)) width
    rw [inBlock i] at atFirst
    rw [inBlock j] at atLast
    have origRank : row.idxOf (prev i) = row.idxOf (prev j) := by omega
    have onRow (k : Fin r) : prev k ∈ row :=
      (mem_localPathBlock.mp (List.getElem_mem (k.isLt.trans pos))).1
    have sameLabel : prev i = prev j := congrArg Subtype.val
      ((pathPositions row simple).injective (Fin.ext origRank) :
        (⟨prev i,onRow i⟩ : {v // v ∈ row}) = ⟨prev j,onRow j⟩)
    have rank (k : Fin r) : piece.idxOf (prev k) = k.val := pieceSimple.idxOf_getElem _ _
    exact Fin.ext ((rank i).symm.trans ((congrArg piece.idxOf sameLabel).trans (rank j)))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective inject distinct

private theorem contiguous_extension_start_rank_le {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    {width margin : ℕ} (widthPos : 0<width)
    (span : ∀ e ∈ extendibleCrossingPairs paths (splitListPaths paths width) Sigma.fst,
      (paths e.1.1.fst).idxOf e.1.2 - (paths e.1.1.fst).idxOf e.2.2 ≤ margin+2)
    (e : (ListBlockIndex paths width × Fin n) × (ListBlockIndex paths width × Fin n))
    (he : e ∈ extendibleCrossingPairs paths (splitListPaths paths width) Sigma.fst) :
    (splitListPaths paths width e.1.1).idxOf e.1.2 ≤ margin := by
  have route := span e he
  rcases e with ⟨⟨i,x⟩,⟨j,y⟩⟩
  simp only [extendibleCrossingPairs,mem_filter,mem_univ,true_and] at he
  obtain ⟨apart,same,back,⟨u,hx⟩,⟨w,hy⟩,_⟩ := he
  change (paths i.fst).idxOf x - (paths i.fst).idxOf y ≤ margin+2 at route
  have atX := (mem_localPathBlock.mp hx.2.1).2
  have blockBefore := backwardBlock_lt apart same hx.2.1 hy.1 back
  have afterEnd : Before paths i.fst y w := same.symm ▸
    listBefore_of_sublist (paths := fun j : ListBlockIndex paths width => paths j.fst)
      (simple j.fst) List.filter_sublist hy
  have atW : (paths i.fst).idxOf w/width = j.snd.val :=
    same.symm ▸ (mem_localPathBlock.mp hy.2.1).2
  have wBound : (paths i.fst).idxOf w < width*i.snd.val := by
    calc
      _ < ((paths i.fst).idxOf w/width+1)*width := by
        simpa only [Nat.add_mul,Nat.one_mul] using (Nat.lt_div_mul_add (a := (paths i.fst).idxOf w) widthPos)
      _ = width*(j.snd.val+1) := by rw [atW,Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ blockBefore
  have rank := Nat.mod_add_div ((paths i.fst).idxOf x) width
  rw [atX] at rank
  have localBound := idxOf_localPathBlock_le_mod (paths i.fst) (simple i.fst) hx.2.1
  change (localPathBlock (paths i.fst) width i.snd.val).idxOf x ≤ margin
  have modBound : (paths i.fst).idxOf x % width≤margin := by
    have ordered := back.2.2
    have endExtends := afterEnd.2.2
    omega
  exact localBound.trans modBound

/-- At an extendible backward return across consecutive blocks, all vertices
preceding the start in its block lie strictly inside the backward span. -/
theorem contiguous_crossedExtensionCover_of_original_span {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    {width margin : ℕ} (widthPos : 0<width)
    (span : ∀ e ∈ extendibleCrossingPairs paths (splitListPaths paths width) Sigma.fst,
      (paths e.1.1.fst).idxOf e.1.2 - (paths e.1.1.fst).idxOf e.2.2 ≤ margin+2) :
    let pieces := splitListPaths paths width
    ∃ starts : Finset (ListBlockIndex paths width × Fin n),
      CrossedTwoStepExtensionCover paths pieces Sigma.fst starts ∅ ∧
      (crossedExtensionDeletions pieces starts ∅).card ≤ margin*((∑ i, (paths i).length)/width) :=
  exists_contiguous_crossedExtensionCover_of_prefix_bound paths simple widthPos
    (contiguous_extension_start_rank_le paths simple widthPos span)

/-- A backward span of at most `margin+2` on the extendible crossed two-step
returns pays for extension deletion if three times the margin fits
the original width. The pieces also need the opposite-return test. -/
theorem regularization_list_frozen_full_seven_of_contiguous_extension_span {n p margin : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (fits : 3*margin≤4*(∑ i, (paths i).length)/p)
    (opposite : let L := 4*(∑ i, (paths i).length)/p
      NoCrossedParentReturnUpTo paths (splitListPaths paths L) Sigma.fst 1)
    (span : let L := 4*(∑ i, (paths i).length)/p
      ∀ e ∈ extendibleCrossingPairs paths (splitListPaths paths L) Sigma.fst,
        (paths e.1.1.fst).idxOf e.1.2 - (paths e.1.1.fst).idxOf e.2.2 ≤ margin+2) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_contiguous_extension_cover
    paths simple free hn hp dense long opposite ?_
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  let pieces := splitListPaths paths L
  have widthPos : 0 < L := (four_average_width hp long).1
  obtain ⟨starts,cover,cost⟩ := contiguous_crossedExtensionCover_of_original_span
    paths simple widthPos span
  have bound : 3*(crossedExtensionDeletions pieces starts ∅).card ≤ M := calc
    _ ≤ 3*(margin*(M/L)) := Nat.mul_le_mul_left _ cost
    _ = (3*margin)*(M/L) := (Nat.mul_assoc _ _ _).symm
    _ ≤ L*(M/L) := Nat.mul_le_mul_right _ fits
    _ ≤ M := Nat.mul_div_le _ _
  exact ⟨starts,∅,cover,(Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm] using bound)⟩

/-- The span certificate preserves distinct nonempty witnesses for
distinct nonempty original rows. -/
theorem regularization_literal_frozen_full_seven_of_contiguous_extension_span {n p margin : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (fits : 3*margin≤4*(∑ i, (paths i).length)/p)
    (opposite : let L := 4*(∑ i, (paths i).length)/p
      NoCrossedParentReturnUpTo paths (splitListPaths paths L) Sigma.fst 1)
    (span : let L := 4*(∑ i, (paths i).length)/p
      ∀ e ∈ extendibleCrossingPairs paths (splitListPaths paths L) Sigma.fst,
        (paths e.1.1.fst).idxOf e.1.2 - (paths e.1.1.fst).idxOf e.2.2 ≤ margin+2) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_contiguous_extension_span paths simple free hn hp dense long
        fits opposite span

/-- Bound the original rank distance of a crossed one-step return. -/
def CrossedOneStepReturnOriginalSpanLE {I J V : Type*} [DecidableEq V]
    (paths : I → List V) (pieces : J → List V) (parent : J → I) (margin : ℕ) : Prop :=
  ∀ ⦃i j q : J⦄ ⦃x y : V⦄, i ≠ j → parent i = parent j → parent i ≠ parent q →
    x ∈ pieces i → y ∈ pieces j → Before paths (parent i) y x → Before pieces q x y →
      (paths (parent i)).idxOf x - (paths (parent i)).idxOf y ≤ margin

/-- Delete the first `margin` vertices of each noninitial block. -/
def contiguousLaterPrefixDeletions {n p : ℕ} (paths : Fin p → List (Fin n)) (width margin : ℕ) :
    Finset (ListBlockIndex paths width × Fin n) :=
  ((univ : Finset (ListBlockIndex paths width)).filter (fun j => 0<j.snd.val)).biUnion
    (fun j => ((splitListPaths paths width j).take margin).toFinset.image (j, ·))

theorem mem_contiguousLaterPrefixDeletions {n p width margin : ℕ} {paths : Fin p → List (Fin n)}
    {j : ListBlockIndex paths width} {v : Fin n} :
    (j,v) ∈ contiguousLaterPrefixDeletions paths width margin ↔
      0<j.snd.val ∧ v∈splitListPaths paths width j ∧ (splitListPaths paths width j).idxOf v < margin := by
  simp only [contiguousLaterPrefixDeletions,mem_biUnion,mem_filter,mem_univ,true_and,mem_image,
    List.mem_toFinset,Prod.mk.injEq]
  constructor
  · rintro ⟨i,later,w,within,rfl,rfl⟩
    have on := List.mem_of_mem_take within
    exact ⟨later,on,(List.mem_take_iff_idxOf_lt on).mp within⟩
  · rintro ⟨later,on,within⟩
    exact ⟨j,later,v,(List.mem_take_iff_idxOf_lt on).mpr within,rfl,rfl⟩

theorem contiguousLaterPrefixDeletions_card_le {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) {width margin : ℕ} (widthPos : 0<width) :
    (contiguousLaterPrefixDeletions paths width margin).card ≤ margin*((∑ i, (paths i).length)/width) := by
  let later := (univ : Finset (ListBlockIndex paths width)).filter (fun j => 0<j.snd.val)
  calc
    _ ≤ ∑ j ∈ later, (((splitListPaths paths width j).take margin).toFinset.image (j, ·)).card :=
      card_biUnion_le
    _ ≤ ∑ _j ∈ later, margin := sum_le_sum fun j _ => card_image_le.trans
      ((List.toFinset_card_le _).trans (List.length_take.trans_le (min_le_left _ _)))
    _ = margin*later.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (laterBlockSlots_card_le paths simple widthPos)

private theorem contiguous_opposite_start_rank_lt {n p width margin : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (widthPos : 0<width)
    {i j : ListBlockIndex paths width} {x y : Fin n}
    (apart : i ≠ j) (same : i.fst = j.fst)
    (onX : x ∈ splitListPaths paths width i) (onY : y ∈ splitListPaths paths width j)
    (back : Before paths i.fst y x)
    (span : (paths i.fst).idxOf x - (paths i.fst).idxOf y ≤ margin) :
    (splitListPaths paths width i).idxOf x < margin := by
  have blockBefore := backwardBlock_lt apart same onX onY back
  have atX := (mem_localPathBlock.mp onX).2
  have atY : (paths i.fst).idxOf y/width = j.snd.val :=
    same.symm ▸ (mem_localPathBlock.mp onY).2
  have rank := Nat.mod_add_div ((paths i.fst).idxOf x) width
  rw [atX] at rank
  have yBound : (paths i.fst).idxOf y < width*i.snd.val := calc
    _ < ((paths i.fst).idxOf y/width+1)*width := by
      simpa only [Nat.add_mul,Nat.one_mul] using (Nat.lt_div_mul_add (a := (paths i.fst).idxOf y) widthPos)
    _ = width*(j.snd.val+1) := by rw [atY,Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt blockBefore)
  have smaller : (paths i.fst).idxOf x % width < margin := by omega
  exact (idxOf_localPathBlock_le_mod (paths i.fst) (simple i.fst) onX).trans_lt smaller

/-- The same prefix trim removes the starts of short opposite returns
and all predecessors of the starts of short extendible two-step returns. -/
theorem fullSevenReturnErasureSafe_of_contiguous_joint_spans {n p width margin : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (widthPos : 0 < width)
    (oppositeSpan : CrossedOneStepReturnOriginalSpanLE paths (splitListPaths paths width) Sigma.fst margin)
    (extensionSpan : ∀ e ∈ extendibleCrossingPairs paths (splitListPaths paths width) Sigma.fst,
      (paths e.1.1.fst).idxOf e.1.2 - (paths e.1.1.fst).idxOf e.2.2 ≤ margin+2) :
    FullSevenReturnErasureSafe paths (splitListPaths paths width) Sigma.fst
      (contiguousLaterPrefixDeletions paths width margin) := by
  let J := ListBlockIndex paths width
  let pieces := splitListPaths paths width
  let parent (i : J) := i.fst
  let pairs := extendibleCrossingPairs paths pieces parent
  let starts := pairs.image Prod.fst
  let deleted := contiguousLaterPrefixDeletions paths width margin
  let kept := erasePieceIncidences pieces deleted
  have pieceSimple (i : J) : (pieces i).Nodup := List.filter_sublist.nodup (simple i.fst)
  have steps {i x y} (step : Before pieces i x y) : Before paths (parent i) x y :=
    listBefore_of_sublist (paths := fun j : J => paths j.fst) (simple i.fst) List.filter_sublist step
  have cover : CrossedTwoStepExtensionCover paths pieces parent starts ∅ := by
    intro i j a c x y z apart same aOther cOther distinct _ _ back first last extendLeft extendRight
    refine Or.inl (mem_image.mpr ⟨((i,x),(j,y)),?_,rfl⟩)
    simp only [pairs,extendibleCrossingPairs,mem_filter,mem_univ,true_and]
    exact ⟨apart,same,back,extendLeft,extendRight,a,c,z,aOther,cOther,distinct,first,last⟩
  refine fullSevenReturnErasureSafe_of_joint_extension_cover (paths := paths) parent
    pieceSimple (fun {_ _ _} h => steps h)
    (fun {_ _} apart same => (listBlocks_ordered paths width apart same).imp id
      (fun backward {_ _} x y => backward y x)) starts ∅ cover deleted ?_ ?_
  · rintro ⟨i,u⟩ marked
    obtain ⟨x,nominate,before⟩ := (mem_crossedExtensionDeletions.mp marked).resolve_right
      (fun ⟨_,impossible,_⟩ => notMem_empty _ impossible)
    obtain ⟨e,he,first⟩ := mem_image.mp nominate
    have rank := contiguous_extension_start_rank_le paths simple widthPos extensionSpan e he
    obtain ⟨⟨j,v⟩,⟨k,y⟩⟩ := e
    change (j,v) = (i,x) at first
    cases first
    simp only [pairs,extendibleCrossingPairs,mem_filter,mem_univ,true_and] at he
    obtain ⟨apart,same,back,_,⟨w,last⟩,_⟩ := he
    exact mem_contiguousLaterPrefixDeletions.mpr ⟨
      Nat.lt_of_le_of_lt (Nat.zero_le _) (backwardBlock_lt apart same before.2.1 last.1 back),
      before.1,before.2.2.trans_le rank⟩
  · intro i j d apart same small v a other _ start finish back along
    have casesD : d = 0 ∨ d = 1 := by omega
    rcases casesD with rfl | rfl
    · exact listBefore_ne back (congrArg v (Fin.ext rfl))
    · have onX := mem_erasePieceIncidences.mp start
      have onY := mem_erasePieceIncidences.mp finish
      have edge : Before pieces (a 0) (v 0) (v 1) :=
        listBefore_of_sublist (pieceSimple (a 0)) (erasePieceIncidences_sublist pieces deleted _) (along 0)
      have span := oppositeSpan apart same (other 0) onX.1 onY.1 back edge
      have rank := contiguous_opposite_start_rank_lt paths simple widthPos apart same onX.1 onY.1 back span
      exact onX.2 (mem_contiguousLaterPrefixDeletions.mpr ⟨
        Nat.lt_of_le_of_lt (Nat.zero_le _) (backwardBlock_lt apart same onX.1 onY.1 back),
        onX.1,rank⟩)

/-- Original-average full-seven cleaning from one shared prefix mask.
The one-step span may be at most the margin, and the extendible two-step
span may be two larger. Both are paid from the same one-third budget. -/
theorem regularization_list_frozen_full_seven_of_contiguous_joint_spans {n p margin : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (fits : 3*margin≤4*(∑ i, (paths i).length)/p)
    (oppositeSpan : let L := 4*(∑ i, (paths i).length)/p
      CrossedOneStepReturnOriginalSpanLE paths (splitListPaths paths L) Sigma.fst margin)
    (extensionSpan : let L := 4*(∑ i, (paths i).length)/p
      ∀ e ∈ extendibleCrossingPairs paths (splitListPaths paths L) Sigma.fst,
        (paths e.1.1.fst).idxOf e.1.2 - (paths e.1.1.fst).idxOf e.2.2 ≤ margin+2) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_contiguous_erasure paths simple free hn hp dense long ?_
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  let J := ListBlockIndex paths L
  let pieces := splitListPaths paths L
  let deleted := contiguousLaterPrefixDeletions paths L margin
  have widthPos : 0 < L := (four_average_width hp long).1
  have safe := fullSevenReturnErasureSafe_of_contiguous_joint_spans paths simple widthPos oppositeSpan extensionSpan
  have steps {i x y} (step : Before pieces i x y) : Before paths i.fst x y :=
    listBefore_of_sublist (paths := fun j : J => paths j.fst) (simple i.fst) List.filter_sublist step
  have repaired := fullBridgeFree_after_seven_return_erasure (fun i : J => i.fst)
    (fun i => List.filter_sublist.nodup (simple i.fst))
    (fun {_ _ _} h => steps h) (fun {_ _ _} => splitListPaths_disjoint) free deleted safe
  have paid : 3*deleted.card ≤ M := calc
    _ ≤ 3*(margin*(M/L)) := Nat.mul_le_mul_left _ (contiguousLaterPrefixDeletions_card_le paths simple widthPos)
    _ = (3*margin)*(M/L) := (Nat.mul_assoc _ _ _).symm
    _ ≤ L*(M/L) := Nat.mul_le_mul_right _ fits
    _ ≤ M := Nat.mul_div_le _ _
  exact ⟨deleted,repaired,(card_le_card inter_subset_right).trans
    ((Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm] using paid))⟩

/-- The shared prefix repair also gives a distinct nonempty witness
for distinct nonempty original rows. -/
theorem regularization_literal_frozen_full_seven_of_contiguous_joint_spans {n p margin : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (fits : 3*margin≤4*(∑ i, (paths i).length)/p)
    (oppositeSpan : let L := 4*(∑ i, (paths i).length)/p
      CrossedOneStepReturnOriginalSpanLE paths (splitListPaths paths L) Sigma.fst margin)
    (extensionSpan : let L := 4*(∑ i, (paths i).length)/p
      ∀ e ∈ extendibleCrossingPairs paths (splitListPaths paths L) Sigma.fst,
        (paths e.1.1.fst).idxOf e.1.2 - (paths e.1.1.fst).idxOf e.2.2 ≤ margin+2) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_contiguous_joint_spans paths simple free hn hp dense long
        fits oppositeSpan extensionSpan

end OnlineReachabilityPreservers
