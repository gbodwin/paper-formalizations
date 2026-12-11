import OnlineReachabilityPreservers.HalfSixOriginalEarlyReturnCharge

/-! Independently shift the block boundaries of each original row. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- Index the consecutive blocks after adding a row-specific rank offset. -/
abbrev ShiftedHalfSixBlockIndex {n r : ℕ} (rows : Fin r → List (Fin n)) (L : ℕ)
    (offset : Fin r → ℕ) :=
  Σₗ i : Fin r, Fin (((rows i).length+offset i)/L+1)

/-- Keep the labels in one shifted block in their original order. -/
def shiftedHalfSixBlocks {n r : ℕ} (rows : Fin r → List (Fin n)) (L : ℕ)
    (offset : Fin r → ℕ) (j : ShiftedHalfSixBlockIndex rows L offset) : List (Fin n) :=
  (rows j.fst).filter fun v => decide (((rows j.fst).idxOf v+offset j.fst)/L = j.snd.val)

private theorem mem_shiftedHalfSixBlocks {n r L : ℕ} {rows : Fin r → List (Fin n)}
    {offset : Fin r → ℕ} {j : ShiftedHalfSixBlockIndex rows L offset} {v : Fin n} :
    v ∈ shiftedHalfSixBlocks rows L offset j ↔
      v ∈ rows j.fst ∧ ((rows j.fst).idxOf v+offset j.fst)/L = j.snd.val := by
  simp [shiftedHalfSixBlocks]

private theorem shiftedHalfSixBlocks_disjoint {n r L : ℕ} {rows : Fin r → List (Fin n)}
    {offset : Fin r → ℕ} {i j : ShiftedHalfSixBlockIndex rows L offset} {x : Fin n}
    (different : i ≠ j) (parent : i.fst = j.fst)
    (first : x ∈ shiftedHalfSixBlocks rows L offset i)
    (second : x ∈ shiftedHalfSixBlocks rows L offset j) : False := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  change i = j at parent
  subst j
  have qa := (mem_shiftedHalfSixBlocks.mp first).2
  have qb := (mem_shiftedHalfSixBlocks.mp second).2
  obtain rfl := Fin.ext (qa.symm.trans qb)
  exact different rfl

private theorem shiftedHalfSixBlocks_separated {n r L : ℕ} {rows : Fin r → List (Fin n)}
    {offset : Fin r → ℕ} {i j : ShiftedHalfSixBlockIndex rows L offset}
    (different : i ≠ j) (parent : i.fst = j.fst) :
    (∀ ⦃x y⦄, x ∈ shiftedHalfSixBlocks rows L offset i → y ∈ shiftedHalfSixBlocks rows L offset j →
      Before rows i.fst x y) ∨
    (∀ ⦃x y⦄, x ∈ shiftedHalfSixBlocks rows L offset i → y ∈ shiftedHalfSixBlocks rows L offset j →
      Before rows i.fst y x) := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  change i = j at parent
  subst j
  have blocksDiff : a ≠ b := fun eq => different (eq ▸ rfl)
  rcases lt_or_gt_of_ne blocksDiff with order | order
  · left
    intro x y hx hy
    obtain ⟨xOn, xBlock⟩ := mem_shiftedHalfSixBlocks.mp hx
    obtain ⟨yOn, yBlock⟩ := mem_shiftedHalfSixBlocks.mp hy
    refine ⟨xOn,yOn,?_⟩
    by_contra! reversed
    have div := Nat.div_le_div_right (Nat.add_le_add_right reversed (offset i)) (c := L)
    rw [xBlock, yBlock] at div
    exact order.not_ge div
  · right
    intro x y hx hy
    obtain ⟨xOn, xBlock⟩ := mem_shiftedHalfSixBlocks.mp hx
    obtain ⟨yOn, yBlock⟩ := mem_shiftedHalfSixBlocks.mp hy
    refine ⟨yOn,xOn,?_⟩
    by_contra! reversed
    have div := Nat.div_le_div_right (Nat.add_le_add_right reversed (offset i)) (c := L)
    rw [xBlock, yBlock] at div
    exact order.not_ge div

private theorem shiftedHalfSixBlocks_length {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → ℕ) (simple : ∀ i, (rows i).Nodup)
    (positive : 0 < L) (j : ShiftedHalfSixBlockIndex rows L offset) :
    (shiftedHalfSixBlocks rows L offset j).length ≤ L := by
  have simpleBlock : (shiftedHalfSixBlocks rows L offset j).Nodup :=
    List.filter_sublist.nodup (simple j.fst)
  rw [← List.toFinset_card_of_nodup simpleBlock]
  have bound := card_le_card_of_injOn (s := (shiftedHalfSixBlocks rows L offset j).toFinset)
    (t := range L) (fun v => ((rows j.fst).idxOf v+offset j.fst)%L) ?_ ?_
  · simpa only [card_range] using bound
  · intro v _
    exact mem_range.mpr (Nat.mod_lt _ positive)
  · intro a ha b hb eq
    obtain ⟨aOn,aBlock⟩ := mem_shiftedHalfSixBlocks.mp (List.mem_toFinset.mp ha)
    obtain ⟨_,bBlock⟩ := mem_shiftedHalfSixBlocks.mp (List.mem_toFinset.mp hb)
    have first := Nat.mod_add_div ((rows j.fst).idxOf a+offset j.fst) L
    have second := Nat.mod_add_div ((rows j.fst).idxOf b+offset j.fst) L
    change ((rows j.fst).idxOf a+offset j.fst)%L = ((rows j.fst).idxOf b+offset j.fst)%L at eq
    rw [aBlock] at first
    rw [bBlock] at second
    exact (List.idxOf_inj aOn).mp (by omega)

private theorem shiftedHalfSixBlocks_size {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → ℕ) (simple : ∀ i, (rows i).Nodup) :
    (∑ j : ShiftedHalfSixBlockIndex rows L offset, (shiftedHalfSixBlocks rows L offset j).length) =
      ∑ i, (rows i).length := by
  change (∑ j : (Σ i : Fin r, Fin (((rows i).length+offset i)/L+1)),
    (shiftedHalfSixBlocks rows L offset j).length) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  let tag (v : Fin n) := ((rows i).idxOf v+offset i)/L
  let count := ((rows i).length+offset i)/L+1
  have fit {v : Fin n} (on : v ∈ rows i) : tag v < count :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.add_le_add_right (List.idxOf_lt_length_of_mem on).le _))
  have countEq := card_eq_sum_card_fiberwise (s := (rows i).toFinset) (t := range count)
    (f := tag) (fun v h => mem_range.mpr (fit (List.mem_toFinset.mp h)))
  let piece (q : ℕ) := (rows i).filter fun v => decide (tag v = q)
  have same (q : ℕ) : (((rows i).toFinset.filter fun v => tag v = q)).card = (piece q).length := by
    rw [← List.toFinset_card_of_nodup (List.filter_sublist.nodup (simple i))]
    congr 1
    ext v
    simp [mem_filter]
  change (∑ q : Fin count, (piece q.val).length) = (rows i).length
  calc
    _ = ∑ q ∈ range count, (piece q).length := Fin.sum_univ_eq_sum_range _ _
    _ = (rows i).toFinset.card := by
      rw [countEq]
      exact sum_congr rfl fun q _ => (same q).symm
    _ = _ := List.toFinset_card_of_nodup (simple i)

private theorem shiftedHalfSixBlocks_degree {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → ℕ) (v : Fin n) :
    (occurrences (fun i => (shiftedHalfSixBlocks rows L offset i).toFinset) v).card ≤
      (occurrences (fun i => (rows i).toFinset) v).card := by
  let marks (i : ShiftedHalfSixBlockIndex rows L offset) := (shiftedHalfSixBlocks rows L offset i).toFinset
  have listMem {i : ShiftedHalfSixBlockIndex rows L offset} (present : i ∈ occurrences marks v) :
      v ∈ shiftedHalfSixBlocks rows L offset i := List.mem_toFinset.mp ((mem_occurrences (marks := marks)).mp present)
  apply card_le_card_of_injOn (fun i : ShiftedHalfSixBlockIndex rows L offset => i.fst)
  · intro i hi
    exact mem_occurrences.mpr (List.mem_toFinset.mpr (mem_shiftedHalfSixBlocks.mp (listMem hi)).1)
  · intro a ha b hb equal
    by_contra different
    exact shiftedHalfSixBlocks_disjoint different equal (listMem ha) (listMem hb)

/-- Cover a cross-block opposite only if its reverse pair stays together
at the other row's chosen offset. -/
def ShiftedContiguousOppositeCover {n r : ℕ} (rows : Fin r → List (Fin n)) (L : ℕ)
    (offset : Fin r → ℕ) (original : Finset (Fin r × Fin n)) : Prop :=
  ∀ i q x y, i ≠ q → Before rows i x y → Before rows q y x →
    ((rows i).idxOf x+offset i)/L ≠ ((rows i).idxOf y+offset i)/L →
    ((rows q).idxOf y+offset q)/L = ((rows q).idxOf x+offset q)/L →
    (i,x) ∈ original ∨ (i,y) ∈ original ∨ (q,y) ∈ original ∨ (q,x) ∈ original

/-- Independent offsets leave sibling blocks separated. The combined
original-incidence cover therefore suffices at the shifted boundaries,
with the erased cells specified by the source mask. -/
theorem halfSix_erase_shifted_contiguous_of_crossing_covers_with_marks
    {n r L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (offset : Fin r → ℕ)
    (original : Finset (Fin r × Fin n))
    (oppositeCover : ShiftedContiguousOppositeCover rows L offset original)
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      ((rows i).idxOf x+offset i)/L ≠ ((rows i).idxOf y+offset i)/L →
      (i,x) ∈ original ∨ (i,y) ∈ original) :
    let pieces := shiftedHalfSixBlocks rows L offset
    ∃ deleted ⊆ pieceIncidences pieces univ, deleted.card ≤ original.card ∧
      (∀ j x, (j,x) ∈ deleted ↔ x ∈ pieces j ∧ (j.fst,x) ∈ original) ∧
      HalfBridgeFree (Before (erasePieceIncidences pieces deleted)) 6 ∧
      (∑ j, (erasePieceIncidences pieces deleted j).length) + deleted.card = ∑ i, (rows i).length := by
  let J := ShiftedHalfSixBlockIndex rows L offset
  let pieces := shiftedHalfSixBlocks rows L offset
  let parent (j : J) := j.fst
  have mono : Monotone parent := by
    intro i j le
    rcases Sigma.Lex.le_def.mp le with h | ⟨h,_⟩
    · exact h.le
    · exact h.le
  obtain ⟨deleted,inside,card,marked,safe,tally⟩ :=
    halfSix_erase_separated_blocks_of_crossing_covers_with_marks rows simple half pieces parent mono
      (fun i x => ((rows i).idxOf x+offset i)/L) (fun j => j.snd.val)
      (fun _ _ => mem_shiftedHalfSixBlocks) (fun _ => List.filter_sublist)
      (fun {_ _ _} => shiftedHalfSixBlocks_disjoint)
      (fun {_ _} => shiftedHalfSixBlocks_separated) original oppositeCover covers
  exact ⟨deleted,inside,card,marked,safe,tally.trans (shiftedHalfSixBlocks_size rows offset simple)⟩

/-- Independent offsets leave sibling blocks separated. The combined
original-incidence cover therefore suffices at the shifted boundaries. -/
theorem halfSix_erase_shifted_contiguous_of_crossing_covers
    {n r L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (offset : Fin r → ℕ)
    (original : Finset (Fin r × Fin n))
    (oppositeCover : ShiftedContiguousOppositeCover rows L offset original)
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      ((rows i).idxOf x+offset i)/L ≠ ((rows i).idxOf y+offset i)/L →
      (i,x) ∈ original ∨ (i,y) ∈ original) :
    let pieces := shiftedHalfSixBlocks rows L offset
    ∃ deleted ⊆ pieceIncidences pieces univ, deleted.card ≤ original.card ∧
      HalfBridgeFree (Before (erasePieceIncidences pieces deleted)) 6 ∧
      (∑ j, (erasePieceIncidences pieces deleted j).length) + deleted.card = ∑ i, (rows i).length := by
  obtain ⟨deleted,inside,card,_,safe,tally⟩ :=
    halfSix_erase_shifted_contiguous_of_crossing_covers_with_marks
      rows simple half offset original oppositeCover covers
  exact ⟨deleted,inside,card,safe,tally⟩

/-- Count the nonempty blocks of the shifted consecutive split. -/
def occupiedShiftedHalfSixBlockCount {n r : ℕ} (rows : Fin r → List (Fin n)) (L : ℕ) (offset : Fin r → ℕ) : ℕ :=
  (univ.filter fun j : ShiftedHalfSixBlockIndex rows L offset => shiftedHalfSixBlocks rows L offset j ≠ []).card

/-- The fitted output pays at most the rounded incidence charges on
the occupied vertex and row supports and the size of the mask. -/
theorem regularization_list_output_average_half_six_of_shifted_contiguous_cover_rounded
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (offset : Fin r → ℕ)
    (positive : 0 < L) (rowFit : occupiedShiftedHalfSixBlockCount rows L offset ≤ p)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (original : Finset (Fin r × Fin n))
    (oppositeCover : ShiftedContiguousOppositeCover rows L offset original)
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      ((rows i).idxOf x+offset i)/L ≠ ((rows i).idxOf y+offset i)/L →
      (i,x) ∈ original ∨ (i,y) ∈ original) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (∑ i, (clean i).length) +
        (original.card+((D-1)/4)*vertices.card+((L-1)/4)*occupiedShiftedHalfSixBlockCount rows L offset) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let J := ShiftedHalfSixBlockIndex rows L offset
  let pieces := shiftedHalfSixBlocks rows L offset
  obtain ⟨deleted,_,cost,safe,ledger⟩ :=
    halfSix_erase_shifted_contiguous_of_crossing_covers rows simple half offset original oppositeCover covers
  let kept := erasePieceIncidences pieces deleted
  have sub (i : J) : (kept i).Sublist (pieces i) := erasePieceIncidences_sublist pieces deleted i
  have occupied (i : J) (v : Fin n) (on : v ∈ kept i) : v ∈ vertices :=
    support i.fst v (mem_shiftedHalfSixBlocks.mp ((sub i).subset on)).1
  have keptDegree (v : Fin n) : (occurrences (fun i => (kept i).toFinset) v).card ≤ D := by
    apply le_trans (card_le_card (show occurrences (fun i => (kept i).toFinset) v ⊆
      occurrences (fun i => (pieces i).toFinset) v from ?_)) ((shiftedHalfSixBlocks_degree rows offset v).trans (degree v))
    intro i on
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp
      ((mem_occurrences (marks := fun j => (kept j).toFinset)).mp on))))
  let active : Finset J := univ.filter fun j => pieces j ≠ []
  have count : active.card = occupiedShiftedHalfSixBlockCount rows L offset := rfl
  obtain ⟨v,vf,q,qf,clean,valid,allowed,retained,within,caps⟩ :=
    regularization_list_output_average_rounded_peel_charge_after_caps_on_support (half := true) (k := 6)
      kept (fun i => (sub i).nodup (List.filter_sublist.nodup (simple i.fst))) safe
      vertices active (by simpa using card_le_univ vertices)
      (count.le.trans rowFit) occupied
      (fun i live => mem_filter.mpr ⟨mem_univ _,fun empty =>
        live (List.sublist_nil.mp (empty ▸ sub i))⟩)
      (fun i => (sub i).length_le.trans (shiftedHalfSixBlocks_length rows offset simple positive i)) keptDegree

  have total : (∑ j, (kept j).length) + deleted.card = M := ledger
  have enough : M ≤ (∑ i, (clean i).length) +
      (original.card+((D-1)/4)*vertices.card+((L-1)/4)*occupiedShiftedHalfSixBlockCount rows L offset) := by
    rw [← count]
    omega
  exact ⟨v,vf,q,qf,clean,valid,allowed,enough,within.trans (by omega),caps⟩

/-- The additive cover and support charges bound the fitted output's mass loss. -/
theorem regularization_list_output_average_half_six_of_shifted_contiguous_cover_additive
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (offset : Fin r → ℕ)
    (positive : 0 < L) (rowFit : occupiedShiftedHalfSixBlockCount rows L offset ≤ p)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (original : Finset (Fin r × Fin n))
    (oppositeCover : ShiftedContiguousOppositeCover rows L offset original)
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      ((rows i).idxOf x+offset i)/L ≠ ((rows i).idxOf y+offset i)/L →
      (i,x) ∈ original ∨ (i,y) ∈ original) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      4*M ≤ 4*(∑ i, (clean i).length) +
        (4*original.card+D*vertices.card+L*occupiedShiftedHalfSixBlockCount rows L offset) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,valid,allowed,retained,within,caps⟩ :=
    regularization_list_output_average_half_six_of_shifted_contiguous_cover_rounded
      rows simple half offset positive rowFit vertices support degree original oppositeCover covers
  have scaled := Nat.mul_le_mul_left 4 retained
  have widthCharge (width support : ℕ) : 4*(((width-1)/4)*support) ≤ width*support := by
    rw [← Nat.mul_assoc,Nat.mul_comm 4]
    exact Nat.mul_le_mul_right _ ((Nat.div_mul_le_self (width-1) 4).trans (Nat.sub_le _ _))
  have chargeD := widthCharge D vertices.card
  have chargeL := widthCharge L (occupiedShiftedHalfSixBlockCount rows L offset)
  refine ⟨v,vf,q,qf,clean,valid,allowed,?_,within,caps⟩
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at scaled
  omega

/-- For independently shifted consecutive blocks, one mask covers crossing corner links and
surviving opposite comparisons. Charge the covering support
and the nonempty block count to obtain the output-average caps. -/
theorem regularization_list_output_average_half_six_of_shifted_contiguous_covers
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (offset : Fin r → ℕ)
    (positive : 0 < L) (rowFit : occupiedShiftedHalfSixBlockCount rows L offset ≤ p)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (original : Finset (Fin r × Fin n))
    (oppositeCover : ShiftedContiguousOppositeCover rows L offset original)
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      ((rows i).idxOf x+offset i)/L ≠ ((rows i).idxOf y+offset i)/L →
      (i,x) ∈ original ∨ (i,y) ∈ original)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*original.card + 16*(D*vertices.card + L*occupiedShiftedHalfSixBlockCount rows L offset) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,valid,allowed,retained,within,caps⟩ :=
    regularization_list_output_average_half_six_of_shifted_contiguous_cover_additive
      rows simple half offset positive rowFit vertices support degree original oppositeCover covers
  have scaled := Nat.mul_le_mul_left 16 retained
  have ret : (∑ i, (rows i).length) ≤ 64*(∑ i, (clean i).length) := by
    rw [Nat.mul_add] at scaled
    nlinarith only [scaled, chargeBudget]
  exact ⟨v,vf,q,qf,clean,valid,allowed,ret,within,caps⟩

/-- The combined shifted consecutive cover gives a distinct nonempty witness. -/
theorem regularization_literal_output_average_half_six_of_shifted_contiguous_covers
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (offset : Fin r → ℕ)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < L) (rowFit : occupiedShiftedHalfSixBlockCount rows L offset ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (original : Finset (Fin r × Fin n))
    (oppositeCover : ShiftedContiguousOppositeCover rows L offset original)
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      ((rows i).idxOf x+offset i)/L ≠ ((rows i).idxOf y+offset i)/L →
      (i,x) ∈ original ∨ (i,y) ∈ original)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*original.card + 16*(D*vertices.card + L*occupiedShiftedHalfSixBlockCount rows L offset) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 64) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_shifted_contiguous_covers
        rows simple half offset positive rowFit vertices support degree original oppositeCover covers chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

/-- Apply a mask on original incidences to every shifted block. -/
def maskedShiftedHalfSixBlocks {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → ℕ) (original : Finset (Fin r × Fin n))
    (j : ShiftedHalfSixBlockIndex rows L offset) : List (Fin n) :=
  (shiftedHalfSixBlocks rows L offset j).filter fun x => decide ((j.fst,x) ∉ original)

theorem maskedShiftedHalfSixBlocks_sublist {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → ℕ) (original : Finset (Fin r × Fin n))
    (j : ShiftedHalfSixBlockIndex rows L offset) :
    (maskedShiftedHalfSixBlocks rows offset original j).Sublist (shiftedHalfSixBlocks rows L offset j) :=
  List.filter_sublist

/-- Applying the source mask after a shifted split never increases a degree. -/
theorem maskedShiftedHalfSixBlocks_degree_le {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → ℕ) (original : Finset (Fin r × Fin n)) (v : Fin n) :
    (occurrences (fun j => (maskedShiftedHalfSixBlocks rows (L := L) offset original j).toFinset) v).card ≤
      (occurrences (fun i => (rows i).toFinset) v).card := by
  refine (card_le_card (t := occurrences
    (fun j => (shiftedHalfSixBlocks rows L offset j).toFinset) v) ?_).trans
      (shiftedHalfSixBlocks_degree rows offset v)
  intro j on
  have marked := ((mem_occurrences (marks := fun j : ShiftedHalfSixBlockIndex rows L offset =>
    (maskedShiftedHalfSixBlocks rows offset original j).toFinset)).mp on)
  exact mem_occurrences.mpr (List.mem_toFinset.mpr
    ((maskedShiftedHalfSixBlocks_sublist rows offset original j).subset (List.mem_toFinset.mp marked)))

/-- The specified source mask produces this concrete family of blocks
and costs at most its cardinality in mass. -/
theorem halfSix_masked_shifted_contiguous_cover
    {n r L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (offset : Fin r → ℕ)
    (original : Finset (Fin r × Fin n))
    (oppositeCover : ShiftedContiguousOppositeCover rows L offset original)
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      ((rows i).idxOf x+offset i)/L ≠ ((rows i).idxOf y+offset i)/L →
      (i,x) ∈ original ∨ (i,y) ∈ original) :
    let after := maskedShiftedHalfSixBlocks rows (L := L) offset original
    HalfBridgeFree (Before after) 6 ∧
      (∑ j, (after j).length) ≤ (∑ i, (rows i).length) ∧
      (∑ i, (rows i).length) ≤ (∑ j, (after j).length) + original.card := by
  let pieces := shiftedHalfSixBlocks rows L offset
  obtain ⟨deleted,_,cost,marks,safe,ledger⟩ :=
    halfSix_erase_shifted_contiguous_of_crossing_covers_with_marks
      rows simple half offset original oppositeCover covers
  have equal : erasePieceIncidences pieces deleted = maskedShiftedHalfSixBlocks rows offset original := by
    funext j
    unfold erasePieceIncidences maskedShiftedHalfSixBlocks
    apply List.filter_congr
    intro x on
    have hit : (j,x) ∈ deleted ↔ (j.fst,x) ∈ original :=
      ⟨fun h => ((marks j x).mp h).2, fun h => (marks j x).mpr ⟨on,h⟩⟩
    simp only [hit]
  rw [equal] at safe ledger
  exact ⟨safe,by omega,by omega⟩

/-- The actual vertex support of the shifted and masked family. -/
def maskedShiftedHalfSixVertices {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → ℕ) (original : Finset (Fin r × Fin n)) : Finset (Fin n) :=
  univ.biUnion fun j => (maskedShiftedHalfSixBlocks rows (L := L) offset original j).toFinset

/-- The actual row support of the shifted and masked family. -/
def maskedShiftedHalfSixOccupied {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → ℕ) (original : Finset (Fin r × Fin n)) :
    Finset (ShiftedHalfSixBlockIndex rows L offset) :=
  univ.filter fun j => maskedShiftedHalfSixBlocks rows offset original j ≠ []

/-- Charge only the supports that are occupied after erasure. The row
budget likewise applies after the mask. -/
theorem regularization_list_output_average_half_six_of_shifted_contiguous_cover_surviving_support
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (offset : Fin r → ℕ)
    (positive : 0 < L) (original : Finset (Fin r × Fin n))
    (rowFit : (maskedShiftedHalfSixOccupied rows (L := L) offset original).card ≤ p)
    (degree : ∀ v, (occurrences
      (fun j => (maskedShiftedHalfSixBlocks rows (L := L) offset original j).toFinset) v).card ≤ D)
    (oppositeCover : ShiftedContiguousOppositeCover rows L offset original)
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      ((rows i).idxOf x+offset i)/L ≠ ((rows i).idxOf y+offset i)/L →
      (i,x) ∈ original ∨ (i,y) ∈ original) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (∑ i, (clean i).length) +
        (original.card+((D-1)/4)*(maskedShiftedHalfSixVertices rows (L := L) offset original).card+
          ((L-1)/4)*(maskedShiftedHalfSixOccupied rows (L := L) offset original).card) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let after := maskedShiftedHalfSixBlocks rows (L := L) offset original
  let vertices := maskedShiftedHalfSixVertices rows (L := L) offset original
  let occupied := maskedShiftedHalfSixOccupied rows (L := L) offset original
  obtain ⟨safe,upper,within⟩ :=
    halfSix_masked_shifted_contiguous_cover rows simple half offset original oppositeCover covers
  have sub (j : ShiftedHalfSixBlockIndex rows L offset) :
      (after j).Sublist (shiftedHalfSixBlocks rows L offset j) :=
    maskedShiftedHalfSixBlocks_sublist rows offset original j
  obtain ⟨v,vf,q,qf,clean,valid,allowed,retained,tally,caps⟩ :=
    regularization_list_output_average_rounded_peel_charge_after_caps_on_support (half := true) (k := 6)
      after (fun j => (sub j).nodup (List.filter_sublist.nodup (simple j.fst))) safe
      vertices occupied (by simpa using card_le_univ vertices) rowFit
      (fun j x live => mem_biUnion.mpr ⟨j,mem_univ _,List.mem_toFinset.mpr live⟩)
      (fun j live => mem_filter.mpr ⟨mem_univ _, live⟩)
      (fun j => (sub j).length_le.trans (shiftedHalfSixBlocks_length rows offset simple positive j)) degree
  dsimp only [after,vertices,occupied] at retained tally
  exact ⟨v,vf,q,qf,clean,valid,allowed,by omega,tally.trans upper,caps⟩



/-- The shifted blocks partition the incidences in each simple row.
A mask on occupied incidences therefore removes exactly its size. -/
theorem maskedShiftedHalfSixBlocks_mass_add_mask_card {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (offset : Fin r → ℕ) (mask : Finset (Fin r × Fin n)) (occupied : mask ⊆ pieceIncidences rows univ) :
    (∑ j, (maskedShiftedHalfSixBlocks rows (L := L) offset mask j).length) + mask.card =
      ∑ i, (rows i).length := by
  let J := ShiftedHalfSixBlockIndex rows L offset
  let kept := maskedShiftedHalfSixBlocks rows (L := L) offset mask
  have keptSimple : ∀ j : J, (kept j).Nodup := fun j =>
    (maskedShiftedHalfSixBlocks_sublist rows offset mask j).nodup (List.filter_sublist.nodup (simple j.fst))
  have memKept {j : J} {x : Fin n} :
      x ∈ kept j ↔ x ∈ shiftedHalfSixBlocks rows L offset j ∧ (j.fst,x) ∉ mask := by
    simp [kept, maskedShiftedHalfSixBlocks]
  have count : (pieceIncidences kept univ).card = (pieceIncidences rows univ \ mask).card := by
    apply Finset.card_bij (fun (cell : J × Fin n) _ => (cell.1.fst,cell.2))
    · intro cell present
      obtain ⟨inBlock, notMasked⟩ := memKept.mp (mem_pieceIncidences.mp present).2
      exact mem_sdiff.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _, (mem_shiftedHalfSixBlocks.mp inBlock).1⟩,
        notMasked⟩
    · intro a aKept b bKept equal
      have label : a.2 = b.2 := congrArg (fun cell : Fin r × Fin n => cell.2) equal
      have first := (memKept.mp (mem_pieceIncidences.mp aKept).2).1
      have second : a.2 ∈ shiftedHalfSixBlocks rows L offset b.1 :=
        label.symm ▸ (memKept.mp (mem_pieceIncidences.mp bKept).2).1
      have blocks : a.1 = b.1 := by
        by_contra different
        exact shiftedHalfSixBlocks_disjoint different (congrArg (fun cell : Fin r × Fin n => cell.1) equal) first second
      exact Prod.ext blocks label
    · intro cell present
      obtain ⟨inRow, notMasked⟩ := mem_sdiff.mp present
      have on := (mem_pieceIncidences.mp inRow).2
      let tag : J := ⟨cell.1,⟨((rows cell.1).idxOf cell.2+offset cell.1)/L,
        Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.add_le_add_right (List.idxOf_lt_length_of_mem on).le _))⟩⟩
      have inBlock : cell.2 ∈ shiftedHalfSixBlocks rows L offset tag :=
        mem_shiftedHalfSixBlocks.mpr ⟨on,rfl⟩
      exact ⟨(tag,cell.2),mem_pieceIncidences.mpr ⟨mem_univ _,memKept.mpr ⟨inBlock,notMasked⟩⟩,rfl⟩
  rw [← pieceIncidences_card keptSimple, count, card_sdiff_of_subset occupied,
    Nat.sub_add_cancel (card_le_card occupied), pieceIncidences_card simple]

/-- Applying the mask cannot increase the length of a shifted block. -/
theorem maskedShiftedHalfSixBlocks_length_le {n r L : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (offset : Fin r → ℕ)
    (mask : Finset (Fin r × Fin n)) (positive : 0 < L) (j : ShiftedHalfSixBlockIndex rows L offset) :
    (maskedShiftedHalfSixBlocks rows offset mask j).length ≤ L :=
  (maskedShiftedHalfSixBlocks_sublist rows offset mask j).length_le.trans
    (shiftedHalfSixBlocks_length rows offset simple positive j)

end OnlineReachabilityPreservers
