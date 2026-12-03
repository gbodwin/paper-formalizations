import OnlineReachabilityPreservers.FullSevenSequentialRepair

/-! Repair oppositely oriented rows by erasing only the overlap at their cuts. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

theorem list_idxOf_reverse_of_nodup {V : Type*} [DecidableEq V] {row : List V}
    (simple : row.Nodup) {x : V} (on : x ∈ row) :
    row.reverse.idxOf x = row.length - 1 - row.idxOf x := by
  have rank := List.idxOf_lt_length_of_mem on
  have atRank : row[row.idxOf x] = x := List.getElem_idxOf rank
  let i := row.length - 1 - row.idxOf x
  have fit : i < row.reverse.length := by simp only [i,List.length_reverse]; omega
  have mirror : row.length - 1 - i = row.idxOf x := by dsimp [i]; omega
  have atMirror : row.reverse[i] = x := by
    rw [List.getElem_reverse]
    simpa only [mirror] using atRank
  simpa only [atMirror] using (List.nodup_reverse.mpr simple).idxOf_getElem i fit

/-- If a row has at most two nonempty blocks, a comparison crossing its cut can
appear in a single reverse block only through the overlap at the cut.
That overlap is invariant in rank under reversing the row. -/
theorem mirror_crossing_earlier_rank {V : Type*} [DecidableEq V] {row : List V}
    {x y : V} {width : ℕ}
    (simple : row.Nodup) (onX : x ∈ row) (onY : y ∈ row) (order : row.idxOf y < row.idxOf x)
    (widthPos : 0 < width) (atMostTwo : row.length ≤ 2*width)
    (crosses : row.idxOf x / width ≠ row.idxOf y / width)
    (together : row.reverse.idxOf x / width = row.reverse.idxOf y / width) :
    (row.length-width ≤ row.idxOf y ∧ row.idxOf y < width) ∧
      (row.length-width ≤ row.reverse.idxOf y ∧ row.reverse.idxOf y < width) := by
  have xFit := List.idxOf_lt_length_of_mem onX
  have yFit := List.idxOf_lt_length_of_mem onY
  have xBlock : row.idxOf x / width < 2 := (Nat.div_lt_iff_lt_mul widthPos).mpr
    (xFit.trans_le (by omega))
  have yBlock : row.idxOf y / width < row.idxOf x / width :=
    lt_of_le_of_ne (Nat.div_le_div_right order.le) crosses.symm
  have xNonneg := Nat.zero_le (row.idxOf x / width)
  have yNonneg := Nat.zero_le (row.idxOf y / width)
  have xIsLate : row.idxOf x / width = 1 := by omega
  have yIsEarly : row.idxOf y / width = 0 := by omega
  have xLate : width ≤ row.idxOf x := by
    simpa only [one_mul,xIsLate] using Nat.div_mul_le_self (row.idxOf x) width
  have yEarly : row.idxOf y < width := by
    simpa only [one_mul] using (Nat.div_lt_iff_lt_mul widthPos).mp
      (show row.idxOf y / width < 1 from yIsEarly ▸ Nat.zero_lt_one)
  have xMirror : row.reverse.idxOf x < width := by rw [list_idxOf_reverse_of_nodup simple onX]; omega
  have yMirror : row.reverse.idxOf y < width := by
    have eq : row.reverse.idxOf y / width = 0 := together.symm.trans (Nat.div_eq_of_lt xMirror)
    simpa only [one_mul] using (Nat.div_lt_iff_lt_mul widthPos).mp
      (show row.reverse.idxOf y / width < 1 from eq ▸ Nat.zero_lt_one)
  have symmetry := list_idxOf_reverse_of_nodup simple onY
  omega


/-- Occupied cells on selected rows whose ranks lie in the overlap of
the first block and the reflection of the first block. -/
noncomputable def mirrorMiddleMask {n p : ℕ} (paths : Fin p → List (Fin n)) (width : ℕ)
    (selected : Finset (Fin p)) : Finset (ListBlockIndex paths width × Fin n) := by
  classical
  exact univ.filter fun a =>
    a.1.fst ∈ selected ∧ a.2 ∈ splitListPaths paths width a.1 ∧
      (paths a.1.fst).length-width ≤ (paths a.1.fst).idxOf a.2 ∧ (paths a.1.fst).idxOf a.2 < width

/-- When opposite comparisons come from a row and its exact reverse,
one can repair both directions at the earlier endpoint. At most two
nonempty blocks per row suffice. The selection must hit every reverse pair. -/
theorem crossedOppositeIncidenceCover_of_mirror_middle {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    {width : ℕ} (widthPos : 0 < width) (selected : Finset (Fin p))
    (pair : ∀ ⦃i q x y⦄, i ≠ q → Before paths i y x → Before paths q x y →
      paths q = (paths i).reverse ∧ (paths i).length ≤ 2*width ∧ (i ∈ selected ∨ q ∈ selected)) :
    CrossedOppositeIncidenceCover paths (splitListPaths paths width) Sigma.fst
      (mirrorMiddleMask paths width selected) := by
  intro i j q x y apart same other onX onY back reverse
  obtain ⟨reflect,short,hit⟩ := pair other back (splitPath_step simple reverse)
  have targetY : y ∈ paths i.fst := back.1
  have targetX : x ∈ paths i.fst := back.2.1
  have across : (paths i.fst).idxOf x / width ≠ (paths i.fst).idxOf y / width := by
    intro equal
    have atX := (mem_localPathBlock.mp onX).2
    have atY := (mem_localPathBlock.mp onY).2
    have transfer := congrArg (fun r => (paths r).idxOf y / width) same
    exact apart (same_path_block same (atX.symm.trans (equal.trans (transfer.trans atY))))
  have together : (paths i.fst).reverse.idxOf x / width =
      (paths i.fst).reverse.idxOf y / width := by
    rw [← reflect]
    exact (mem_localPathBlock.mp reverse.1).2.trans (mem_localPathBlock.mp reverse.2.1).2.symm
  obtain ⟨early,earlyOnMirror⟩ := mirror_crossing_earlier_rank (simple i.fst) targetX targetY
    back.2.2 widthPos short across together
  rcases hit with left | right
  · right; right; left
    simp only [mirrorMiddleMask,mem_filter,mem_univ,true_and]
    rw [← same]
    exact ⟨left,by simpa only [same] using onY,early⟩
  · right; right; right
    simp only [mirrorMiddleMask,mem_filter,mem_univ,true_and]
    refine ⟨right,reverse.2.1,?_⟩
    simpa only [reflect,List.length_reverse] using earlyOnMirror

/-- The selected rows of common length pay only for the overlap ranks. -/
theorem mirrorMiddleMask_card_le {n p : ℕ} (paths : Fin p → List (Fin n)) (width length : ℕ)
    (selected : Finset (Fin p)) (common : ∀ i ∈ selected, (paths i).length = length) :
    (mirrorMiddleMask paths width selected).card ≤ selected.card * (width-(length-width)) := by
  let positions := selected ×ˢ Ico (length-width) width
  have card : positions.card = selected.card * (width-(length-width)) := by
    simp [positions,Nat.card_Ico]
  rw [← card]
  refine card_le_card_of_injOn (fun a : ListBlockIndex paths width × Fin n =>
    (a.1.fst,(paths a.1.fst).idxOf a.2)) ?_ ?_
  · rintro ⟨i,x⟩ on
    change (i,x) ∈ mirrorMiddleMask paths width selected at on
    simp only [mirrorMiddleMask,mem_filter,mem_univ,true_and] at on
    exact mem_product.mpr ⟨on.1,mem_Ico.mpr ⟨(common i.fst on.1) ▸ on.2.2.1,on.2.2.2⟩⟩
  · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy eq
    change (i,x) ∈ mirrorMiddleMask paths width selected at hx
    change (j,y) ∈ mirrorMiddleMask paths width selected at hy
    simp only [mirrorMiddleMask,mem_filter,mem_univ,true_and] at hx hy
    have same : i.fst = j.fst := congrArg Prod.fst eq
    have onX := mem_localPathBlock.mp hx.2.1
    have onY := mem_localPathBlock.mp hy.2.1
    have sameRank : (paths i.fst).idxOf x = (paths i.fst).idxOf y := by
      rw [same]
      simpa only [same] using congrArg Prod.snd eq
    obtain rfl : x = y := (List.idxOf_inj onX.1).mp sameRank
    have sameBlock : i.snd.val = j.snd.val := by
      exact onX.2.symm.trans ((congrArg (fun r => (paths r).idxOf x / width) same).trans onY.2)
    exact Prod.ext (same_path_block same sameBlock) rfl

end OnlineReachabilityPreservers
