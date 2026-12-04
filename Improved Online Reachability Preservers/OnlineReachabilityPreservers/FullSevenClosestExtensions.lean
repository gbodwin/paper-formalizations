import OnlineReachabilityPreservers.FullSevenMaskedExtensionPhases

/-! Compute the closing phases from the nearest surviving extension
on each end of the comparison in the original ranks. -/

namespace OnlineReachabilityPreservers

open Finset

variable {I V : Type*} [DecidableEq V] [LinearOrder I]

/-- Ranks of surviving possible forward extensions of the earlier endpoint. -/
noncomputable def TriangleShiftPattern.forwardClosingExtensionRanks (t : TriangleShiftPattern I V)
    (paths : I → List V) (initial : Finset (I × V)) : Finset ℕ := by
  classical
  let row := paths t.closing
  exact (row.toFinset.filter fun w => (t.closing, w) ∉ initial ∧ row.idxOf t.x < row.idxOf w).image row.idxOf

/-- Ranks of surviving possible backward extensions of the later endpoint. -/
noncomputable def TriangleShiftPattern.backwardClosingExtensionRanks (t : TriangleShiftPattern I V)
    (paths : I → List V) (initial : Finset (I × V)) : Finset ℕ := by
  classical
  let row := paths t.closing
  exact (row.toFinset.filter fun u => (t.closing, u) ∉ initial ∧ row.idxOf u < row.idxOf t.y).image row.idxOf

theorem TriangleShiftPattern.mem_forwardClosingExtensionRanks (t : TriangleShiftPattern I V)
    (paths : I → List V) (initial : Finset (I × V)) (r : ℕ) :
    let row := paths t.closing
    r ∈ t.forwardClosingExtensionRanks paths initial ↔
      ∃ w ∈ row, (t.closing,w) ∉ initial ∧ row.idxOf t.x < r ∧ row.idxOf w = r := by
  classical
  simp only [forwardClosingExtensionRanks, mem_image, mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨w, ⟨on, kept, after⟩, rfl⟩
    exact ⟨w, on, kept, after, rfl⟩
  · rintro ⟨w, on, kept, after, rfl⟩
    exact ⟨w, ⟨on, kept, after⟩, rfl⟩

theorem TriangleShiftPattern.mem_backwardClosingExtensionRanks (t : TriangleShiftPattern I V)
    (paths : I → List V) (initial : Finset (I × V)) (r : ℕ) :
    let row := paths t.closing
    r ∈ t.backwardClosingExtensionRanks paths initial ↔
      ∃ u ∈ row, (t.closing,u) ∉ initial ∧ r < row.idxOf t.y ∧ row.idxOf u = r := by
  classical
  simp only [backwardClosingExtensionRanks, mem_image, mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨u, ⟨on, kept, before⟩, rfl⟩
    exact ⟨u, on, kept, before, rfl⟩
  · rintro ⟨u, on, kept, before, rfl⟩
    exact ⟨u, ⟨on, kept, before⟩, rfl⟩

/-- A phase needs only the nearest surviving extension on each closing side. -/
theorem TriangleShiftPattern.maskedExtendedClosingPhases_eq_of_closest_extensions
    (t : TriangleShiftPattern I V) (paths : I → List V) (initial : Finset (I × V)) (L : ℕ)
    (forward : (t.forwardClosingExtensionRanks paths initial).Nonempty)
    (backward : (t.backwardClosingExtensionRanks paths initial).Nonempty) :
    let row := paths t.closing
    let a := (t.forwardClosingExtensionRanks paths initial).min' forward
    let b := (t.backwardClosingExtensionRanks paths initial).max' backward
    t.maskedExtendedClosingPhases paths initial L =
      shiftedCrossingPhases L row.length a b ∩
        shiftedTogetherPhases L row.length (row.idxOf t.x) a ∩
        shiftedTogetherPhases L row.length b (row.idxOf t.y) := by
  classical
  dsimp only
  let row := paths t.closing
  let x := row.idxOf t.x
  let y := row.idxOf t.y
  let a := (t.forwardClosingExtensionRanks paths initial).min' forward
  let b := (t.backwardClosingExtensionRanks paths initial).max' backward
  have aMem : a ∈ t.forwardClosingExtensionRanks paths initial := min'_mem _ _
  have bMem : b ∈ t.backwardClosingExtensionRanks paths initial := max'_mem _ _
  obtain ⟨wa, waOn, waKeep, xa, waRank⟩ := (t.mem_forwardClosingExtensionRanks paths initial a).mp aMem
  obtain ⟨ub, ubOn, ubKeep, by', ubRank⟩ := (t.mem_backwardClosingExtensionRanks paths initial b).mp bMem
  ext phase
  constructor
  · intro selected
    obtain ⟨base, ⟨w,wOn,wKeep,wAfter,wJoin⟩, u,uOn,uKeep,uBefore,uJoin⟩ := mem_filter.mp selected
    have aLe : a ≤ row.idxOf w := min'_le _ _ ((t.mem_forwardClosingExtensionRanks paths initial _).mpr
      ⟨w,wOn,wKeep,wAfter,rfl⟩)
    have bGe : row.idxOf u ≤ b := le_max' _ _ ((t.mem_backwardClosingExtensionRanks paths initial _).mpr
      ⟨u,uOn,uKeep,uBefore,rfl⟩)
    have aJoin : (x+phase.val)/L = (a+phase.val)/L := le_antisymm
      (Nat.div_le_div_right (Nat.add_le_add_right xa.le _))
      ((Nat.div_le_div_right (Nat.add_le_add_right aLe _)).trans_eq wJoin.symm)
    have bJoin : (b+phase.val)/L = (y+phase.val)/L := le_antisymm
      (Nat.div_le_div_right (Nat.add_le_add_right by'.le _))
      (uJoin.symm.le.trans (Nat.div_le_div_right (Nat.add_le_add_right bGe _)))
    have cross := (mem_filter.mp base).1
    change phase ∈ shiftedCrossingPhases L row.length x y at cross
    have long : L < row.length := by
      by_contra short
      simp [shiftedCrossingPhases, short] at cross
    rw [shiftedCrossingPhases, ite_eq_left long] at cross
    refine mem_inter.mpr ⟨mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [shiftedCrossingPhases, ite_eq_left long]
      exact mem_filter.mpr ⟨mem_univ _, aJoin ▸ bJoin ▸ (mem_filter.mp cross).2⟩
    · rw [shiftedTogetherPhases, ite_eq_left long]
      exact mem_filter.mpr ⟨mem_univ _,aJoin⟩
    · rw [shiftedTogetherPhases, ite_eq_left long]
      exact mem_filter.mpr ⟨mem_univ _,bJoin⟩
  · intro selected
    obtain ⟨first, joinB⟩ := mem_inter.mp selected
    obtain ⟨cross, joinA⟩ := mem_inter.mp first
    change phase ∈ shiftedCrossingPhases L row.length a b at cross
    change phase ∈ shiftedTogetherPhases L row.length x a at joinA
    change phase ∈ shiftedTogetherPhases L row.length b y at joinB
    have long : L < row.length := by
      by_contra short
      simp [shiftedCrossingPhases, short] at cross
    rw [shiftedCrossingPhases, ite_eq_left long] at cross
    rw [shiftedTogetherPhases, ite_eq_left long] at joinA joinB
    have aq := (mem_filter.mp joinA).2
    have bq := (mem_filter.mp joinB).2
    have xLen : x+1 < row.length := (Nat.succ_le_of_lt xa).trans_lt
      (waRank ▸ List.idxOf_lt_length_of_mem waOn)
    have yPos : 0 < y := (Nat.zero_le b).trans_lt by'
    have xJoin : (x+phase.val)/L = (x+1+phase.val)/L := le_antisymm
      (Nat.div_le_div_right (Nat.add_le_add_right (Nat.le_succ x) _))
      ((Nat.div_le_div_right (Nat.add_le_add_right (Nat.succ_le_of_lt xa) _)).trans_eq aq.symm)
    have yJoin : (y-1+phase.val)/L = (y+phase.val)/L := le_antisymm
      (Nat.div_le_div_right (Nat.add_le_add_right (Nat.sub_le y 1) _))
      (bq.symm.le.trans (Nat.div_le_div_right (Nat.add_le_add_right (Nat.le_sub_one_of_lt by') _)))
    have crossing : phase ∈ shiftedCrossingPhases L row.length x y := by
      rw [shiftedCrossingPhases, ite_eq_left long]
      exact mem_filter.mpr ⟨mem_univ _, aq.symm ▸ bq ▸ (mem_filter.mp cross).2⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨crossing,xLen,yPos,xJoin,yJoin⟩,
      ⟨wa,waOn,waKeep,waRank.symm ▸ xa,waRank.symm ▸ aq⟩,
      ⟨ub,ubOn,ubKeep,ubRank.symm ▸ by',ubRank.symm ▸ bq⟩⟩

/-- An empty side leaves no phase with both extensions. -/
theorem TriangleShiftPattern.maskedExtendedClosingPhases_eq_empty_of_no_extensions
    (t : TriangleShiftPattern I V) (paths : I → List V) (initial : Finset (I × V)) (L : ℕ)
    (missing : ¬ (t.forwardClosingExtensionRanks paths initial).Nonempty ∨
      ¬ (t.backwardClosingExtensionRanks paths initial).Nonempty) :
    t.maskedExtendedClosingPhases paths initial L = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro phase on
  obtain ⟨_, ⟨w,wOn,wKept,wAfter,_⟩, u,uOn,uKept,uBefore,_⟩ := mem_filter.mp on
  rcases missing with none | none
  · exact none ⟨_, (t.mem_forwardClosingExtensionRanks paths initial _).mpr ⟨w,wOn,wKept,wAfter,rfl⟩⟩
  · exact none ⟨_, (t.mem_backwardClosingExtensionRanks paths initial _).mpr ⟨u,uOn,uKept,uBefore,rfl⟩⟩

/-- If the whole comparison spans at most one block width, a cut between
the neighboring extensions is the only cut within the comparison. -/
theorem TriangleShiftPattern.maskedExtendedClosingPhases_card_of_short_span
    (t : TriangleShiftPattern I V) (paths : I → List V) (initial : Finset (I × V))
    {L : ℕ} (positive : 0 < L)
    (forward : (t.forwardClosingExtensionRanks paths initial).Nonempty)
    (backward : (t.backwardClosingExtensionRanks paths initial).Nonempty)
    (short : (paths t.closing).idxOf t.y ≤ (paths t.closing).idxOf t.x + L)
    (ordered : (t.forwardClosingExtensionRanks paths initial).min' forward ≤
      (t.backwardClosingExtensionRanks paths initial).max' backward) :
    (t.maskedExtendedClosingPhases paths initial L).card =
      if L < (paths t.closing).length
      then (t.backwardClosingExtensionRanks paths initial).max' backward -
        (t.forwardClosingExtensionRanks paths initial).min' forward
      else 0 := by
  classical
  let row := paths t.closing
  let x := row.idxOf t.x
  let y := row.idxOf t.y
  let a := (t.forwardClosingExtensionRanks paths initial).min' forward
  let b := (t.backwardClosingExtensionRanks paths initial).max' backward
  have xa : x < a := by
    obtain ⟨_, _, _, rank, _⟩ := (t.mem_forwardClosingExtensionRanks paths initial a).mp (min'_mem _ _)
    exact rank
  have by' : b < y := by
    obtain ⟨_, _, _, rank, _⟩ := (t.mem_backwardClosingExtensionRanks paths initial b).mp (max'_mem _ _)
    exact rank
  have crossEq : t.maskedExtendedClosingPhases paths initial L = shiftedCrossingPhases L row.length a b := by
    rw [t.maskedExtendedClosingPhases_eq_of_closest_extensions paths initial L forward backward]
    ext phase
    constructor
    · exact fun h => (mem_inter.mp (mem_inter.mp h).1).1
    · intro cross
      have long : L < row.length := by
        by_contra no
        change phase ∈ shiftedCrossingPhases L row.length a b at cross
        simp [shiftedCrossingPhases, no] at cross
      have xy : (y+phase.val)/L ≤ (x+phase.val)/L+1 := calc
        _ ≤ (x+phase.val+L)/L := Nat.div_le_div_right (by change y ≤ x+L at short; omega)
        _ = _ := Nat.add_div_right _ positive
      have xA : (x+phase.val)/L ≤ (a+phase.val)/L :=
        Nat.div_le_div_right (Nat.add_le_add_right xa.le _)
      have bY : (b+phase.val)/L ≤ (y+phase.val)/L :=
        Nat.div_le_div_right (Nat.add_le_add_right by'.le _)
      have ab : (a+phase.val)/L < (b+phase.val)/L := by
        have weak := Nat.div_le_div_right (c := L) (Nat.add_le_add_right ordered phase.val)
        rw [shiftedCrossingPhases, ite_eq_left long] at cross
        exact weak.lt_of_ne (mem_filter.mp cross).2
      have left : (x+phase.val)/L = (a+phase.val)/L := by omega
      have right : (b+phase.val)/L = (y+phase.val)/L := by omega
      refine mem_inter.mpr ⟨mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [shiftedCrossingPhases, ite_eq_left long]
        exact mem_filter.mpr ⟨mem_univ _,ab.ne⟩
      · rw [shiftedTogetherPhases, ite_eq_left long]
        exact mem_filter.mpr ⟨mem_univ _,left⟩
      · rw [shiftedTogetherPhases, ite_eq_left long]
        exact mem_filter.mpr ⟨mem_univ _,right⟩
  rw [crossEq, shiftedCrossingPhases_card positive ordered]
  have fit : b-a ≤ L := by change y ≤ x+L at short; omega
  rw [min_eq_right fit]

/-- Overlapping surviving extension spans leave no room for a closing cut. -/
theorem TriangleShiftPattern.maskedExtendedClosingPhases_eq_empty_of_overlapping_extensions
    (t : TriangleShiftPattern I V) (paths : I → List V) (initial : Finset (I × V)) (L : ℕ)
    (forward : (t.forwardClosingExtensionRanks paths initial).Nonempty)
    (backward : (t.backwardClosingExtensionRanks paths initial).Nonempty)
    (ordered : (paths t.closing).idxOf t.x ≤ (paths t.closing).idxOf t.y)
    (overlap : (t.backwardClosingExtensionRanks paths initial).max' backward ≤
      (t.forwardClosingExtensionRanks paths initial).min' forward) :
    t.maskedExtendedClosingPhases paths initial L = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro phase member
  rw [t.maskedExtendedClosingPhases_eq_of_closest_extensions paths initial L forward backward] at member
  obtain ⟨first, joinB⟩ := mem_inter.mp member
  obtain ⟨cross, joinA⟩ := mem_inter.mp first
  have long : L < (paths t.closing).length := by
    by_contra no
    simp [shiftedCrossingPhases, no] at cross
  rw [shiftedCrossingPhases, ite_eq_left long] at cross
  rw [shiftedTogetherPhases, ite_eq_left long] at joinA joinB
  exact (mem_filter.mp cross).2 (le_antisymm
    ((mem_filter.mp joinA).2.symm.le.trans
      ((Nat.div_le_div_right (Nat.add_le_add_right ordered phase.val)).trans (mem_filter.mp joinB).2.symm.le))
    (Nat.div_le_div_right (Nat.add_le_add_right overlap phase.val)))

end OnlineReachabilityPreservers
