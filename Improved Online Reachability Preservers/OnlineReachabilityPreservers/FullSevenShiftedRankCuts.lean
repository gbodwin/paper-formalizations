import OnlineReachabilityPreservers.FullSevenContiguousRepair

/-! Independently shift width cuts without losing the frozen cut budget. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

section Shifted

variable {I : Type*} [DecidableEq I] [Fintype I]
variable (len : I → ℕ)

/-- Shift the first cut independently on each overlong row. Rows of
length at most the width keep a single piece. -/
def shiftedRankCuts {L : ℕ} (offset : I → Fin L) : Finset (Σ i, Fin (len i)) :=
  univ.filter fun c => L < len c.1 ∧ (c.2.val+1+(offset c.1).val) % L = 0 ∧ c.2.val+1 < len c.1

omit [DecidableEq I] in
/-- Adding the offset converts cuts to ordinary width cuts of extended
rows. The extension on each overlong row is shorter than that row. -/
theorem shiftedRankCuts_card {L : ℕ} (positive : 0 < L) (offset : I → Fin L) :
    (shiftedRankCuts len offset).card ≤ (2*(∑ i, len i))/L := by
  classical
  let expanded (i : I) := if L < len i then len i + (offset i).val else len i
  let shifted := shiftedRankCuts len offset
  let extend (c : shifted) : baseRankCuts expanded L := by
    have condition := (mem_filter.mp c.property).2
    have long := condition.1
    have modular := condition.2.1
    have interior := condition.2.2
    have fit : c.val.2.val + (offset c.val.1).val < expanded c.val.1 := by
      dsimp only [expanded]
      rw [ite_eq_left long]
      omega
    refine ⟨⟨c.val.1, ⟨c.val.2.val + (offset c.val.1).val, fit⟩⟩, ?_⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · simpa only [Nat.add_right_comm c.val.2.val (offset c.val.1).val 1] using modular
    · change c.val.2.val + (offset c.val.1).val + 1 < expanded c.val.1
      dsimp only [expanded]
      rw [ite_eq_left long]
      omega
  have injective : Function.Injective extend := by
    rintro ⟨⟨i, r⟩, inR⟩ ⟨⟨j, s⟩, inS⟩ eq
    have row := congrArg (fun c : baseRankCuts expanded L => c.val.1) eq
    change i = j at row
    subst j
    have same := congrArg (fun c : baseRankCuts expanded L => c.val.2.val) eq
    change r.val + (offset i).val = s.val + (offset i).val at same
    exact Subtype.ext (congrArg (Sigma.mk i) (Fin.ext (by omega)))
  have counts : shifted.card ≤ (baseRankCuts expanded L).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective extend injective
  have total : (∑ i, expanded i) ≤ 2*(∑ i, len i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases long : L < len i
    · have offsetLt := (offset i).isLt
      dsimp only [expanded]
      rw [ite_eq_left long]
      omega
    · dsimp only [expanded]
      rw [ite_eq_right long]
      omega
  exact (counts.trans (baseRankCuts_card expanded positive)).trans (Nat.div_le_div_right total)

/-- Two positions of a long row are in the same shifted piece precisely
when their shifted quotients agree. -/
theorem rankBlock_shifted_eq_iff_equal_div {L : ℕ} (positive : 0 < L) (offset : I → Fin L)
    {i : I} (long : L < len i) {r s : Fin (len i)} (order : r ≤ s) :
    rankBlock len (shiftedRankCuts len offset) i r = rankBlock len (shiftedRankCuts len offset) i s ↔
      (r.val+(offset i).val)/L = (s.val+(offset i).val)/L := by
  constructor
  · intro equal
    have increasing : (r.val+(offset i).val)/L ≤ (s.val+(offset i).val)/L :=
      Nat.div_le_div_right (Nat.add_le_add_right order _)
    by_contra! remainder
    let firstCut := ((r.val+(offset i).val)/L+1)*L
    have left : r.val+(offset i).val < firstCut := by
      simpa only [firstCut, Nat.mul_comm] using Nat.lt_mul_div_succ (r.val+(offset i).val) positive
    have right : firstCut ≤ s.val+(offset i).val := by
      exact (Nat.le_div_iff_mul_le positive).mp (by omega)
    let c : Fin (len i) := ⟨firstCut-(offset i).val-1, by
      have room := s.isLt
      omega⟩
    have cutFits : c.val+1+(offset i).val = firstCut := by
      dsimp only [c]
      omega
    have inCuts : (⟨i, c⟩ : Σ j, Fin (len j)) ∈ shiftedRankCuts len offset := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, long, ?_, ?_⟩
      · change (c.val+1+(offset i).val)%L = 0
        rw [cutFits]
        exact Nat.mul_mod_left _ _
      · change c.val+1 < len i
        have room := s.isLt
        omega
    have rc : r ≤ c := by change r.val ≤ c.val; dsimp only [c]; omega
    have cs : c < s := by change c.val < s.val; dsimp only [c]; omega
    exact (rankBlock_lt_of_cut len rc cs inCuts).ne equal
  · intro quotients
    unfold rankBlock
    congr 1
    ext item
    constructor
    · rintro on
      obtain ⟨cut, same, early⟩ := mem_filter.mp on
      exact mem_filter.mpr ⟨cut, same, early.trans_le order⟩
    · rintro on
      obtain ⟨cut, same, early⟩ := mem_filter.mp on
      refine mem_filter.mpr ⟨cut, same, ?_⟩
      obtain ⟨j, c⟩ := item
      change j = i at same
      subst j
      by_contra! later
      have cutZero : (c.val+1+(offset i).val)%L = 0 := (mem_filter.mp cut).2.2.1
      let boundary := c.val+1+(offset i).val
      have exactMultiple : boundary = boundary/L*L := by
        have h := Nat.mod_add_div boundary L
        change boundary % L = 0 at cutZero
        rw [cutZero, zero_add, Nat.mul_comm] at h
        exact h.symm
      have lower : r.val + (offset i).val < boundary := by
        change r.val ≤ c.val at later
        dsimp only [boundary]
        omega
      have upper : boundary ≤ s.val + (offset i).val := by
        change c.val < s.val at early
        dsimp only [boundary]
        omega
      have small : (r.val+(offset i).val)/L < boundary/L := by
        apply (Nat.div_lt_iff_lt_mul positive).mpr
        rwa [← exactMultiple]
      exact small.not_ge (quotients ▸ Nat.div_le_div_right upper)

end Shifted

section ShiftedPieces

variable {I : Type*} [Fintype I]

/-- Shifted cuts keep the width limit even though the first and last
pieces may be shorter than the width. -/
theorem packedPathPiece_shifted_length {V : Type*} [DecidableEq V] [LinearOrder I]
    {paths : I → List V} (simple : ∀ i, (paths i).Nodup) (indexes : PackedPathRanks paths)
    {L : ℕ} (positive : 0 < L) (offset : I → Fin L)
    (j : PackedBlockIndex (shiftedRankCuts (fun i => (paths i).length) offset)) :
    (packedPathPiece indexes _ j).length ≤ L := by
  let len (i : I) := (paths i).length
  let cuts := shiftedRankCuts len offset
  let part := packedPathPiece indexes cuts j
  by_cases short : len j.fst ≤ L
  · exact List.filter_sublist.length_le.trans short
  have long := Nat.lt_of_not_ge short
  have notes (x : part.toFinset) : x.val ∈ paths j.fst ∧
      packedPathBlock indexes cuts j.fst x.val = j.snd.val :=
    (mem_packedPathPiece indexes cuts j x.val).mp (List.mem_toFinset.mp x.property)
  let rank (x : part.toFinset) := indexes.rank j.fst ⟨x.val,(notes x).1⟩
  let slot (x : part.toFinset) : Fin L :=
    ⟨((rank x).val+(offset j.fst).val)%L, Nat.mod_lt _ positive⟩
  have injective : Function.Injective slot := by
    intro x y same
    have one := (notes x).2
    have two := (notes y).2
    rw [packedPathBlock_mem indexes cuts (notes x).1] at one
    rw [packedPathBlock_mem indexes cuts (notes y).1] at two
    have sameBlock := one.trans two.symm
    have sameQuotient : ((rank x).val+(offset j.fst).val)/L = ((rank y).val+(offset j.fst).val)/L := by
      rcases le_total (rank x) (rank y) with forward | backward
      · exact (rankBlock_shifted_eq_iff_equal_div len positive offset long forward).mp sameBlock
      · exact ((rankBlock_shifted_eq_iff_equal_div len positive offset long backward).mp sameBlock.symm).symm
    have sameResidue := congrArg Fin.val same
    change ((rank x).val+(offset j.fst).val)%L = ((rank y).val+(offset j.fst).val)%L at sameResidue
    have fromX := Nat.mod_add_div ((rank x).val+(offset j.fst).val) L
    have fromY := Nat.mod_add_div ((rank y).val+(offset j.fst).val) L
    rw [sameQuotient, sameResidue] at fromX
    have ranksEq : rank x = rank y := Fin.ext (Nat.add_right_cancel (fromX.symm.trans fromY))
    exact Subtype.ext (congrArg (fun t : {v : V // v ∈ paths j.fst} => t.val)
      ((indexes.rank j.fst).injective ranksEq))
  have bound := Fintype.card_le_of_injective slot injective
  rwa [Fintype.card_coe, Fintype.card_fin,
    List.toFinset_card_of_nodup (packedPathPiece_simple simple indexes cuts j)] at bound

/-- In the dense range any offsets on the long rows fit the existing
consecutive-cut allowance at the original width. -/
theorem shiftedRankCuts_frozen_budget {p : ℕ} (len : Fin p → ℕ) (positive : 0 < p)
    (dense : 8*p ≤ ∑ i, len i) (offset : Fin p → Fin (4*(∑ i, len i)/p)) :
    31*(shiftedRankCuts len offset).card ≤ 16*p := by
  let M := ∑ i, len i
  let L := 4*M/p
  have widthPositive : 0 < L := (four_average_width positive (by omega : p ≤ ∑ i, len i)).1
  have room : 4*M < p*(L+1) := Nat.lt_mul_div_succ _ positive
  rw [Nat.mul_add, Nat.mul_one] at room
  have enough : 31*(2*M) ≤ (16*p)*L := by
    have eq : (16*p)*L = 16*(p*L) := by ring
    omega
  have charge := shiftedRankCuts_card len widthPositive offset
  apply Nat.le_of_mul_le_mul_right _ widthPositive
  calc
    _ = 31*((shiftedRankCuts len offset).card*L) := by ring
    _ ≤ 31*(((2*M)/L)*L) := Nat.mul_le_mul_left 31 (Nat.mul_le_mul_right L charge)
    _ ≤ 31*(2*M) := Nat.mul_le_mul_left 31 (Nat.div_mul_le_self _ _)
    _ ≤ _ := enough

end ShiftedPieces
/-- A span of length `b-a` crosses a shifted boundary for at most that
many of the `L` possible offsets. -/
theorem shifted_div_cross_card {L a b : ℕ} (positive : 0 < L) (ordered : a ≤ b) :
    ((univ : Finset (Fin L)).filter
      (fun t => (a+t.val)/L ≠ (b+t.val)/L)).card ≤ min L (b-a) := by
  classical
  let bad := (univ : Finset (Fin L)).filter (fun t => (a+t.val)/L ≠ (b+t.val)/L)
  have all : bad.card ≤ L := (card_le_univ _).trans_eq (Fintype.card_fin _)
  apply le_min all
  by_cases wide : L ≤ b-a
  · exact all.trans wide
  have short : b-a < L := by omega
  have residue (t : bad) : L-(b-a) ≤ (a+t.val.val)%L := by
    by_contra! before
    have low : (a+t.val.val)%L+(b-a) < L := by omega
    have noCarry := Nat.add_div_eq_of_add_mod_lt
      (show (a+t.val.val)%L + (b-a)%L < L by rwa [Nat.mod_eq_of_lt short])
    have sumEq : a+t.val.val+(b-a) = b+t.val.val := by omega
    rw [sumEq, Nat.div_eq_of_lt short, Nat.add_zero] at noCarry
    exact (mem_filter.mp t.property).2 noCarry.symm
  let code (t : bad) : Ico (L-(b-a)) L :=
    ⟨(a+t.val.val)%L, mem_Ico.mpr ⟨residue t, Nat.mod_lt _ positive⟩⟩
  have injective : Function.Injective code := by
    intro x y eq
    have same : a+x.val.val ≡ a+y.val.val [MOD L] := congrArg Subtype.val eq
    have canceled := Nat.ModEq.add_left_cancel' a same
    change x.val.val%L = y.val.val%L at canceled
    rw [Nat.mod_eq_of_lt x.val.isLt, Nat.mod_eq_of_lt y.val.isLt] at canceled
    exact Subtype.ext (Fin.ext canceled)
  have count := Fintype.card_le_of_injective code injective
  rw [Fintype.card_coe, Fintype.card_coe, Nat.card_Ico] at count
  change bad.card ≤ b-a
  omega

/-- Some offset crosses no more intervals than the total truncated
span divided by the width. The bound counts each labelled interval once. -/
theorem exists_shifted_offset_with_crossing_bound {A : Type*} [DecidableEq A]
    {L : ℕ} (positive : 0 < L) (items : Finset A) (lo hi : A → ℕ)
    (ordered : ∀ a ∈ items, lo a ≤ hi a) :
    ∃ t : Fin L, L*(items.filter (fun a => (lo a+t.val)/L ≠ (hi a+t.val)/L)).card ≤
      ∑ a ∈ items, min L (hi a-lo a) := by
  classical
  let crosses (t : Fin L) (a : A) := (lo a+t.val)/L ≠ (hi a+t.val)/L
  let tally (t : Fin L) := (items.filter (crosses t)).card
  obtain ⟨t, _, least⟩ := exists_min_image (univ : Finset (Fin L)) tally
    ⟨⟨0, positive⟩, mem_univ _⟩
  refine ⟨t, ?_⟩
  have total : (∑ u : Fin L, tally u) = ∑ a ∈ items, ((univ : Finset (Fin L)).filter (fun u => crosses u a)).card := by
    calc
      _ = ∑ u : Fin L, ∑ a ∈ items, if crosses u a then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro u _
        rw [← sum_filter]
        simp [tally]
      _ = ∑ a ∈ items, ∑ u : Fin L, if crosses u a then (1:ℕ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro a _
        rw [← sum_filter]
        simp
  change L*tally t ≤ _
  calc
    _ = ∑ u : Fin L, tally t := by simp
    _ ≤ ∑ u : Fin L, tally u := sum_le_sum fun u _ => least u (mem_univ _)
    _ ≤ _ := by
      rw [total]
      exact sum_le_sum fun a inItems => shifted_div_cross_card positive (ordered a inItems)

/-- Independent offsets for labelled rows preserve the same total
crossing bound as in the single-row argument. -/
theorem exists_row_offsets_with_crossing_bound {A I : Type*} [Fintype I] [DecidableEq A]
    {L : ℕ} (positive : 0 < L) (items : Finset A) (row : A → I) (lo hi : A → ℕ)
    (ordered : ∀ a ∈ items, lo a ≤ hi a) :
    ∃ offset : I → Fin L,
      L*(items.filter (fun a => (lo a+(offset (row a)).val)/L ≠
        (hi a+(offset (row a)).val)/L)).card ≤ ∑ a ∈ items, min L (hi a-lo a) := by
  classical
  let inRow (i : I) := items.filter fun a => row a = i
  have rowChoice (i : I) :=
    exists_shifted_offset_with_crossing_bound positive (inRow i) lo hi
      (fun a on => ordered a (mem_filter.mp on).1)
  choose offset bounded using rowChoice
  refine ⟨offset, ?_⟩
  let crosses (a : A) := (lo a+(offset (row a)).val)/L ≠ (hi a+(offset (row a)).val)/L
  have rowTally (i : I) :
      ((items.filter crosses).filter fun a => row a = i).card =
      ((inRow i).filter fun a => (lo a+(offset i).val)/L ≠ (hi a+(offset i).val)/L).card := by
    congr 1
    ext a
    simp only [inRow, mem_filter, crosses]
    constructor
    · rintro ⟨⟨on, cut⟩, h⟩
      exact ⟨⟨on,h⟩, h ▸ cut⟩
    · rintro ⟨⟨on,h⟩, cut⟩
      exact ⟨⟨on, h.symm ▸ cut⟩, h⟩
  change L*(items.filter crosses).card ≤ _
  calc
    _ = L*(∑ i : I, ((items.filter crosses).filter fun a => row a = i).card) := by
      simp only [card_eq_sum_ones]
      rw [sum_fiberwise_of_maps_to (g := row) (fun _ _ => mem_univ _)]
    _ = ∑ i : I, L*((items.filter crosses).filter fun a => row a = i).card := by rw [mul_sum]
    _ ≤ ∑ i : I, ∑ a ∈ inRow i, min L (hi a-lo a) :=
      sum_le_sum fun i _ => rowTally i ▸ bounded i
    _ = _ := sum_fiberwise_of_maps_to (g := row) (fun _ _ => mem_univ _) _

end OnlineReachabilityPreservers
