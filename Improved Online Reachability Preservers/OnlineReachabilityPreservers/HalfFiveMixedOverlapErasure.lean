import OnlineReachabilityPreservers.HalfFiveFittedRowRepair
import OnlineReachabilityPreservers.HalfFiveLaterReverseContacts

/-! Separate short and long opposite overlaps by erasing incidences they share. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

private def overlapSize (rows : Fin p → List V) (i j : Fin p) : ℕ :=
  ((rows i).toFinset ∩ (rows j).toFinset).card

private def hasLongOpposite (rows : Fin p → List V) (i : Fin p) (x : V) : Prop :=
  ∃ j, OppositeAtVertex rows x i j ∧ 8 ≤ overlapSize rows i j

private def hasShortOpposite (rows : Fin p → List V) (i : Fin p) (x : V) : Prop :=
  ∃ j, OppositeAtVertex rows x i j ∧ overlapSize rows i j ≤ 3

private noncomputable def longPairs (rows : Fin p → List V) : Finset (Fin p × Fin p) := by
  classical
  exact (orderedOppositePairs rows).filter fun a => 8 ≤ overlapSize rows a.1 a.2

private noncomputable def longOppositeCells (rows : Fin p → List V) : Finset (Fin p × V) := by
  classical
  exact (pieceIncidences rows univ).filter fun z => hasLongOpposite rows z.1 z.2

/-- Occupied incidences participating in both a short and a long opposite overlap. -/
noncomputable def mixedShortLongOppositeCells (rows : Fin p → List V) : Finset (Fin p × V) := by
  classical
  exact (longOppositeCells rows).filter fun z => hasShortOpposite rows z.1 z.2

private noncomputable def longReverseChargeCells (rows : Fin p → List V) : Finset (Fin p × V) := by
  classical
  exact (longOppositeCells rows).filter fun z =>
    ∃ j, LaterReversePartner rows z.2 z.1 j ∧ 8 ≤ overlapSize rows z.1 j

/-- Erased incidences that were charged by a later long opposite partner. -/
noncomputable def mixedShortLongChargedCells (rows : Fin p → List V) : Finset (Fin p × V) :=
  longReverseChargeCells rows ∩ mixedShortLongOppositeCells rows

theorem mixedShortLongChargedCells_subset (rows : Fin p → List V) :
    mixedShortLongChargedCells rows ⊆ mixedShortLongOppositeCells rows := inter_subset_right

/-- Count charges from only the long opposite pairs. Each is charged
to a distinct incidence with a later long reverse partner. -/
private theorem seven_mul_longPairs_le_card_longReverseChargeCells (rows : Fin p → List V)
    (free : HalfBridgeFree (Before rows) 3) :
    7 * (longPairs rows).card ≤ (longReverseChargeCells rows).card := by
  classical
  let pairs := longPairs rows
  let charges (a : Fin p × Fin p) := (univ : Finset V).filter (fun x => LaterReversePartner rows x a.1 a.2)
  have counted : 7 * pairs.card ≤ (pairs.sigma charges).card := by
    rw [card_sigma]
    calc
      _ = ∑ _ ∈ pairs, 7 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun a on => by
        have opposite := (mem_filter.mp on).1
        obtain ⟨x, early, pair⟩ := mem_orderedOppositePairs.mp opposite
        have xOn : x ∈ (rows a.1).toFinset ∩ (rows a.2).toFinset :=
          mem_inter.mpr ⟨List.mem_toFinset.mpr pair.mem_both.1, List.mem_toFinset.mpr pair.mem_both.2⟩
        have size := (mem_filter.mp on).2
        rw [show (charges a).card = overlapSize rows a.1 a.2 - 1 from
          laterReversePartner_card_eq_common_sub_one (fun _ h => free (h.trans (by decide))) early ⟨x, xOn⟩]
        omega
  refine counted.trans ?_
  apply card_le_card_of_injOn (fun z : Σ _ : Fin p × Fin p, V => (z.1.1, z.2))
  · intro z on
    have long := (mem_filter.mp (mem_sigma.mp on).1).2
    obtain ⟨early, y, left, right⟩ := (mem_filter.mp (mem_sigma.mp on).2).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _, left.2.1⟩,
      z.1.2, ⟨y, Or.inr ⟨right, left⟩⟩, long⟩, z.1.2, ⟨early, y, left, right⟩, long⟩
  · rintro ⟨⟨i,j⟩,x⟩ one ⟨⟨i',j'⟩,x'⟩ two same
    have iEq : i = i' := congrArg Prod.fst same
    have xEq : x = x' := congrArg Prod.snd same
    subst i'
    subst x'
    have jEq := laterReversePartner_unique free (by decide)
      (mem_filter.mp (mem_sigma.mp one).2).2 (mem_filter.mp (mem_sigma.mp two).2).2
    change j = j' at jEq
    subst j'
    rfl

/-- Erase incidences shared by short and long opposite overlaps. The
surviving long pairs are charged to their original incidences, even if
the erasure shortens those pairs. -/
theorem exists_partner_repair_after_charged_mixed_overlap_erasure (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (width : ∀ a ∈ orderedOppositePairs rows,
      ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 3 ∨
        8 ≤ ((rows a.1).toFinset ∩ (rows a.2).toFinset).card) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      12 * (∑ i, (rows i).length) ≤
        21 * (∑ i, (kept i).length) + 12 * (mixedShortLongOppositeCells rows).card +
          2 * (mixedShortLongChargedCells rows).card := by
  classical
  let deleted := mixedShortLongOppositeCells rows
  let clean := erasePieceIncidences rows deleted
  let block i x := decide (hasLongOpposite rows i x)
  let side := oppositeBlockRows clean block
  have cleanSub (i : Fin p) : (clean i).Sublist (rows i) := erasePieceIncidences_sublist _ _ _
  have cleanSimple (i : Fin p) : (clean i).Nodup := (cleanSub i).nodup (simple i)
  have sideSub (b : Bool) (i : Fin p) : (side b i).Sublist (clean i) := List.filter_sublist
  have sideMem {b : Bool} {i : Fin p} {x : V} (on : x ∈ side b i) : x ∈ clean i ∧ block i x = b := by
    simpa only [side, oppositeBlockRows, List.mem_filter, decide_eq_true_eq] using on
  have mixedMem {i : Fin p} {x : V} (on : x ∈ rows i)
      (long : hasLongOpposite rows i x) (short : hasShortOpposite rows i x) : (i, x) ∈ deleted :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _, on⟩, long⟩, short⟩
  have liftOpposite {subrows : Fin p → List V} (sub : ∀ i, (subrows i).Sublist (rows i))
      {i j : Fin p} {x : V} (h : OppositeAtVertex subrows x i j) : OppositeAtVertex rows x i j := by
    obtain ⟨y, direction⟩ := h
    have lift {a : Fin p} {s t : V} (step : Before subrows a s t) : Before rows a s t :=
      listBefore_of_sublist (simple a) (sub a) step
    exact ⟨y, direction.imp (fun ⟨xy, yx⟩ => ⟨lift xy, lift yx⟩)
      (fun ⟨xy, yx⟩ => ⟨lift xy, lift yx⟩)⟩
  have sizeComm (i j : Fin p) : overlapSize rows i j = overlapSize rows j i := by
    simp only [overlapSize, inter_comm]
  have shortBlock {i : Fin p} {x : V} (on : x ∈ clean i) (short : hasShortOpposite rows i x) :
      block i x = false := by
    obtain ⟨orig, keep⟩ := mem_erasePieceIncidences.mp on
    have notLong : ¬ hasLongOpposite rows i x := fun long => keep (mixedMem orig long short)
    simp [block, notLong]
  have closed : OppositeComparisonsStayInBlocks clean block := by
    intro i j x y forward backward
    have atX : OppositeAtVertex rows x i j := liftOpposite cleanSub ⟨y, Or.inl ⟨forward, backward⟩⟩
    have atY : OppositeAtVertex rows y i j := liftOpposite cleanSub ⟨x, Or.inr ⟨backward, forward⟩⟩
    have kind : overlapSize rows i j ≤ 3 ∨ 8 ≤ overlapSize rows i j := by
      rcases lt_or_gt_of_ne atX.ne_rows with early | late
      · exact width (i, j) (mem_orderedOppositePairs.mpr ⟨x, early, atX⟩)
      · rw [sizeComm i j]
        exact width (j, i) (mem_orderedOppositePairs.mpr ⟨x, late, atX.symm⟩)
    rcases kind with short | long
    · have short' := (sizeComm i j) ▸ short
      have ix := shortBlock forward.1 ⟨j, atX, short⟩
      have iy := shortBlock forward.2.1 ⟨j, atY, short⟩
      have jx := shortBlock backward.2.1 ⟨i, atX.symm, short'⟩
      have jy := shortBlock backward.1 ⟨i, atY.symm, short'⟩
      simp only [ix, iy, jx, jy, and_self]
    · have long' := (sizeComm i j) ▸ long
      have ix : hasLongOpposite rows i x := ⟨j, atX, long⟩
      have iy : hasLongOpposite rows i y := ⟨j, atY, long⟩
      have jx : hasLongOpposite rows j x := ⟨i, atX.symm, long'⟩
      have jy : hasLongOpposite rows j y := ⟨i, atY.symm, long'⟩
      simp [block, ix, iy, jx, jy]
  have origin {b : Bool} {a : Fin p × Fin p} (on : a ∈ orderedOppositePairs (side b)) :
      ∃ x, x ∈ side b a.1 ∧ a.1 < a.2 ∧ OppositeAtVertex rows x a.1 a.2 := by
    obtain ⟨x, early, pair⟩ := mem_orderedOppositePairs.mp on
    exact ⟨x, pair.mem_both.1, early, liftOpposite (fun i => (sideSub b i).trans (cleanSub i)) pair⟩
  have shortSize : ∀ a ∈ orderedOppositePairs (side false),
      ((side false a.1).toFinset ∩ (side false a.2).toFinset).card ≤ 3 := by
    intro a on
    obtain ⟨x, inSide, early, pair⟩ := origin on
    have kind := width a (mem_orderedOppositePairs.mpr ⟨x, early, pair⟩)
    have small : overlapSize rows a.1 a.2 ≤ 3 := kind.resolve_right fun large => by
      have long : hasLongOpposite rows a.1 x := ⟨a.2, pair, large⟩
      simpa [block, long] using (sideMem inSide).2
    apply le_trans (card_le_card (s := ((side false a.1).toFinset ∩ (side false a.2).toFinset))
      (t := ((rows a.1).toFinset ∩ (rows a.2).toFinset)) ?_) small
    intro y here
    obtain ⟨first, second⟩ := mem_inter.mp here
    exact mem_inter.mpr ⟨List.mem_toFinset.mpr
      (((sideSub false a.1).trans (cleanSub a.1)).subset (List.mem_toFinset.mp first)),
      List.mem_toFinset.mpr (((sideSub false a.2).trans (cleanSub a.2)).subset (List.mem_toFinset.mp second))⟩
  have longSize : orderedOppositePairs (side true) ⊆ longPairs rows := by
    intro a on
    obtain ⟨x, inSide, early, pair⟩ := origin on
    have orig := mem_orderedOppositePairs.mpr ⟨x, early, pair⟩
    have large : 8 ≤ overlapSize rows a.1 a.2 := (width a orig).resolve_left fun small => by
      have eq := shortBlock (sideMem inSide).1 ⟨a.2, pair, small⟩
      exact Bool.noConfusion ((sideMem inSide).2.symm.trans eq)
    exact mem_filter.mpr ⟨orig, large⟩
  have sideSimple (b : Bool) (i : Fin p) : (side b i).Nodup := (sideSub b i).nodup (cleanSimple i)
  have sideFree (b : Bool) : HalfBridgeFree (Before (side b)) 3 :=
    localOrderAdmissible_of_sublist (half := true) simple (fun i => (sideSub b i).trans (cleanSub i)) free
  obtain ⟨left, subLeft, uniqueLeft, massLeft⟩ :=
    exists_partner_repair_of_bounded_opposite_pairs (side false) (sideSimple false) (sideFree false) 2 shortSize
  obtain ⟨right, subRight, uniqueRight, massRight⟩ :=
    exists_local_opposite_partner_sublists_of_branching_count (side true) (sideSimple true)
  have count := (multipleLaterPartnerCount_le_pairs (side true) (sideFree true) (by decide)).trans
    (card_le_card longSize)
  have cost := seven_mul_longPairs_le_card_longReverseChargeCells rows free
  have cardLong : (pieceIncidences (side true) univ) = longOppositeCells rows \ deleted := by
    ext z
    rcases z with ⟨i, x⟩
    simp only [mem_pieceIncidences, mem_univ, true_and, mem_sdiff]
    constructor
    · intro on
      obtain ⟨kept, color⟩ := sideMem on
      obtain ⟨here, out⟩ := mem_erasePieceIncidences.mp kept
      exact ⟨mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _, here⟩,
        of_decide_eq_true color⟩, out⟩
    · rintro ⟨on, out⟩
      obtain ⟨here, long⟩ := mem_filter.mp on
      have kept := mem_erasePieceIncidences.mpr ⟨(mem_pieceIncidences.mp here).2, out⟩
      simp only [side, oppositeBlockRows, List.mem_filter, decide_eq_true_eq]
      exact ⟨kept, decide_eq_true long⟩
  have mixedWithin : deleted ⊆ longOppositeCells rows := filter_subset _ _
  have longMass : (longReverseChargeCells rows).card ≤
      (∑ i, (side true i).length) + (mixedShortLongChargedCells rows).card := by
    rw [← pieceIncidences_card (sideSimple true) univ, cardLong,
      ← card_sdiff_add_card_inter (longReverseChargeCells rows) deleted]
    exact Nat.add_le_add_right (card_le_card (sdiff_subset_sdiff_left deleted (filter_subset _ _))) _
  have addClean := sum_oppositeBlockRows_mass clean cleanSimple block
  change (∑ b, ∑ i, (side b i).length) = _ at addClean
  rw [Fintype.sum_bool] at addClean
  have deletedWithin : deleted ⊆ pieceIncidences rows univ := mixedWithin.trans (filter_subset _ _)
  have addOrig := erasePieceIncidences_mass_add_loss simple univ deleted
  rw [inter_eq_right.mpr deletedWithin] at addOrig
  change (∑ i, (clean i).length) + deleted.card = ∑ i, (rows i).length at addOrig
  let pieces : Bool → Fin p → List V := fun b => if b then right else left
  have piecesSub (b : Bool) (i : Fin p) : (pieces b i).Sublist (side b i) := by
    cases b
    · exact subLeft i
    · exact subRight i
  have piecesUnique (b : Bool) : UniqueOppositePartnersAtVertices (pieces b) := by
    cases b
    · exact uniqueLeft
    · exact uniqueRight
  obtain ⟨kept, sub, unique, retained⟩ := merge_blockwise_opposite_repairs clean cleanSimple block closed pieces
    (fun b i => (piecesSub b i).trans (sideSub b i))
    (fun b i x on => (sideMem ((piecesSub b i).subset on)).2) piecesUnique
  rw [Fintype.sum_bool] at retained
  change (∑ i, (kept i).length) = (∑ i, (right i).length) + ∑ i, (left i).length at retained
  exact ⟨kept, fun i => (sub i).trans (cleanSub i), unique, by
    change 12 * (∑ i, (rows i).length) ≤ 21 * (∑ i, (kept i).length) + 12 * deleted.card +
      2 * (mixedShortLongChargedCells rows).card
    omega⟩

/-- Erasure bound charging all mixed incidences in both repairs. -/
theorem exists_partner_repair_after_mixed_overlap_erasure (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (width : ∀ a ∈ orderedOppositePairs rows,
      ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 3 ∨
        8 ≤ ((rows a.1).toFinset ∩ (rows a.2).toFinset).card) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      12 * (∑ i, (rows i).length) ≤
        21 * (∑ i, (kept i).length) + 14 * (mixedShortLongOppositeCells rows).card := by
  obtain ⟨kept, sub, unique, mass⟩ := exists_partner_repair_after_charged_mixed_overlap_erasure
    rows simple free width
  have charged := card_le_card (mixedShortLongChargedCells_subset rows)
  exact ⟨kept, sub, unique, by omega⟩

/-- Short and long opposite overlaps can coexist when few incidences
participate in overlaps of both lengths. -/
theorem regularization_list_frozen_half_five_of_mixed_overlap_erasure {n : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (width : ∀ a ∈ orderedOppositePairs rows,
      ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 3 ∨
        8 ≤ ((rows a.1).toFinset ∩ (rows a.2).toFinset).card)
    (credit : 224 * (mixedShortLongOppositeCells rows).card ≤ 3 * (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 1000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_nine_sixteenths_partner_mass rows simple free hn hp dense long
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept, sub, unique, mass⟩ := exists_partner_repair_after_mixed_overlap_erasure rows simple freeThree width
  exact ⟨kept, sub, unique, by omega⟩

/-- The mixed-overlap erasure criterion for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_mixed_overlap_erasure {n : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (width : ∀ a ∈ orderedOppositePairs rows,
      ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 3 ∨
        8 ≤ ((rows a.1).toFinset ∩ (rows a.2).toFinset).card)
    (credit : 224 * (mixedShortLongOppositeCells rows).card ≤ 3 * (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 1000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 1000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_mixed_overlap_erasure
        rows (fun i => (valid i).2) free hn hp dense long width credit)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
