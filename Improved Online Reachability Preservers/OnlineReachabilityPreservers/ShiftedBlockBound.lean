import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ModEq

/-! Counting the forbidden shifts of a consecutive block partition. -/

namespace OnlineReachabilityPreservers

open Finset

/-- Two shifted indices separate exactly when a block boundary lies
strictly after the first index and no later than the second. -/
theorem separating_shift_iff_boundary {D r a s : ℕ} (positive : 0 < D) :
    (r+s)/D < (a+s)/D ↔ ∃ t ∈ Ioc r a, D ∣ t+s := by
  constructor
  · intro separates
    let q := (r+s)/D+1
    let t := q*D - s
    have lower : r+s < q*D := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
    have upper : q*D ≤ a+s := (Nat.le_div_iff_mul_le positive).mp separates
    have exactCut : t+s = q*D := by dsimp [t]; omega
    exact ⟨t, mem_Ioc.mpr (by omega), q, by rw [exactCut, Nat.mul_comm]⟩
  · rintro ⟨t, on, q, boundary⟩
    rw [Nat.mul_comm] at boundary
    obtain ⟨lower, upper⟩ := mem_Ioc.mp on
    apply lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul positive).mpr
      (show r+s < q*D by omega))
    exact (Nat.le_div_iff_mul_le positive).mpr (by omega)

/-- The unique shift in `[0,D)` whose block boundary is at this index, for positive width. -/
def shiftAtBoundary (D t : ℕ) : ℕ := (D - (t % D)) % D

private theorem shiftAtBoundary_is_boundary {D t : ℕ} (positive : 0 < D) :
    D ∣ t + shiftAtBoundary D t := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  have reduced : t % D + (D - t % D) = D := by
    have bound := Nat.mod_lt t positive
    omega
  have combine := Nat.add_mod (t % D) (D - t % D) D
  rw [Nat.mod_mod] at combine
  rw [shiftAtBoundary, Nat.add_mod, Nat.mod_mod, ← combine, reduced, Nat.mod_self]

private theorem shift_eq_of_boundary {D s t : ℕ} (positive : 0 < D) (hs : s < D)
    (h : D ∣ t+s) : s = shiftAtBoundary D t :=
  (Nat.ModEq.add_left_cancel' t
    ((Nat.modEq_zero_iff_dvd.mpr h).trans
      (Nat.modEq_zero_iff_dvd.mpr (shiftAtBoundary_is_boundary positive)).symm)).eq_of_lt_of_lt
      hs (Nat.mod_lt _ positive)

/-- Separation of two ordered occurrence indices costs at most their
distance in the number of possible shifts of a block partition. -/
theorem card_separating_block_shifts_le (D r a : ℕ) (positive : 0 < D) :
    ((range D).filter fun s => (r+s)/D < (a+s)/D).card ≤ a-r := by
  classical
  let bad := (range D).filter fun s => (r+s)/D < (a+s)/D
  let cut (s : ℕ) := ((r+s)/D+1)*D - s
  have cutData {s : ℕ} (on : s ∈ bad) :
      cut s ∈ Ioc r a ∧ D ∣ cut s+s := by
    have separates := (mem_filter.mp on).2
    have lower : r+s < ((r+s)/D+1)*D := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
    have upper : ((r+s)/D+1)*D ≤ a+s := (Nat.le_div_iff_mul_le positive).mp separates
    have exactCut : cut s+s = ((r+s)/D+1)*D := by
      dsimp [cut]
      omega
    exact ⟨mem_Ioc.mpr (by omega), ⟨_, by rw [exactCut, Nat.mul_comm]⟩⟩
  have injective : Set.InjOn cut (bad : Set ℕ) := by
    intro s hs t ht eq
    have first := Nat.modEq_zero_iff_dvd.mpr (cutData hs).2
    have last := Nat.modEq_zero_iff_dvd.mpr (cutData ht).2
    have congruent := first.trans last.symm
    rw [eq] at congruent
    exact (Nat.ModEq.add_left_cancel' (cut t) congruent).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hs).1) (mem_range.mp (mem_filter.mp ht).1)
  have bound : bad.card ≤ (Ioc r a).card :=
    card_le_card_of_injOn cut (fun _ on => (cutData on).1) injective
  simpa only [Nat.card_Ioc] using bound

/-- A shift preserves every interval exactly when it misses their boundary offsets. -/
theorem block_shift_keeps_intervals_iff {A : Type*} [DecidableEq A]
    (intervals : Finset A) (lo hi : A → ℕ) {D : ℕ} (positive : 0 < D)
    (ordered : ∀ i ∈ intervals, lo i ≤ hi i) {s : ℕ} (hs : s < D) :
    (∀ i ∈ intervals, (lo i+s)/D = (hi i+s)/D) ↔
      s ∉ ((intervals.biUnion fun i => Ioc (lo i) (hi i)).image (shiftAtBoundary D)) := by
  classical
  constructor
  · intro eq on
    obtain ⟨t, place, rfl⟩ := mem_image.mp on
    obtain ⟨i, hiIn, onI⟩ := mem_biUnion.mp place
    exact ((separating_shift_iff_boundary positive).mpr
      ⟨t, onI, shiftAtBoundary_is_boundary positive⟩).ne (eq i hiIn)
  · intro outside i hiIn
    apply le_antisymm (Nat.div_le_div_right (Nat.add_le_add_right (ordered i hiIn) _))
    apply le_of_not_gt
    intro sep
    obtain ⟨t, onI, divides⟩ := (separating_shift_iff_boundary positive).mp sep
    exact outside (mem_image.mpr ⟨t, mem_biUnion.mpr ⟨i, hiIn, onI⟩,
      (shift_eq_of_boundary positive hs divides).symm⟩)

/-- Choose an allowable shift if the forbidden offsets do not fill the
allowable set. Count overlaps in the union of boundary positions once. -/
theorem exists_allowable_block_shift_iff {A : Type*} [DecidableEq A]
    (intervals : Finset A) (lo hi : A → ℕ) {D : ℕ} (positive : 0 < D)
    (allowed : Finset ℕ) (fits : allowed ⊆ range D)
    (ordered : ∀ i ∈ intervals, lo i ≤ hi i) :
    (∃ s ∈ allowed, ∀ i ∈ intervals, (lo i+s)/D = (hi i+s)/D) ↔
      (allowed ∩ ((intervals.biUnion fun i => Ioc (lo i) (hi i)).image (shiftAtBoundary D))).card <
        allowed.card := by
  classical
  let rejected := allowed ∩ ((intervals.biUnion fun i => Ioc (lo i) (hi i)).image (shiftAtBoundary D))
  change (∃ s ∈ allowed, _) ↔ rejected.card < allowed.card
  constructor
  · rintro ⟨s, hs, eq⟩
    have outside := (block_shift_keeps_intervals_iff intervals lo hi positive ordered
      (mem_range.mp (fits hs))).mp eq
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨inter_subset_left, fun same => outside (mem_inter.mp (same ▸ hs)).2⟩)
  · intro count
    obtain ⟨s, hs, outside⟩ := exists_mem_notMem_of_card_lt_card count
    exact ⟨s, hs, (block_shift_keeps_intervals_iff intervals lo hi positive ordered
      (mem_range.mp (fits hs))).mpr (fun on => outside (mem_inter.mpr ⟨hs,on⟩))⟩

/-- The union of interval boundary positions determines the distinct
forbidden shifts among all offsets of a block. -/
theorem exists_block_shift_iff_boundary_image_small {A : Type*} [DecidableEq A]
    (intervals : Finset A) (lo hi : A → ℕ) {D : ℕ} (positive : 0 < D)
    (ordered : ∀ i ∈ intervals, lo i ≤ hi i) :
    (∃ s < D, ∀ i ∈ intervals, (lo i+s)/D = (hi i+s)/D) ↔
      ((intervals.biUnion fun i => Ioc (lo i) (hi i)).image
        (fun t => (D - (t % D)) % D)).card < D := by
  classical
  let forbidden := (intervals.biUnion fun i => Ioc (lo i) (hi i)).image (shiftAtBoundary D)
  have contained : forbidden ⊆ range D := by
    intro s on
    obtain ⟨t, _, rfl⟩ := mem_image.mp on
    exact mem_range.mpr (Nat.mod_lt _ positive)
  change _ ↔ forbidden.card < D
  have choice := exists_allowable_block_shift_iff intervals lo hi positive (range D) (Subset.refl _) ordered
  change _ ↔ (range D ∩ forbidden).card < (range D).card at choice
  simpa only [mem_range, inter_eq_right.mpr contained, card_range] using choice

/-- A collection of intervals whose total length is below the width has
a common shift that keeps both endpoints of every interval together. -/
theorem exists_block_shift_of_short_intervals {A : Type*} [DecidableEq A]
    (intervals : Finset A) (lo hi : A → ℕ) {D : ℕ}
    (ordered : ∀ i ∈ intervals, lo i ≤ hi i)
    (charge : (∑ i ∈ intervals, (hi i - lo i)) < D) :
    ∃ s < D, ∀ i ∈ intervals, (lo i+s)/D = (hi i+s)/D := by
  classical
  have positive : 0 < D := Nat.pos_of_ne_zero (fun eq => by omega)
  let bad (i : A) := (range D).filter fun s => (lo i+s)/D < (hi i+s)/D
  have count : (intervals.biUnion bad).card < (range D).card := by
    rw [card_range]
    exact (card_biUnion_le.trans (sum_le_sum fun i _ =>
      card_separating_block_shifts_le D (lo i) (hi i) positive)).trans_lt charge
  obtain ⟨s, on, outside⟩ := exists_mem_notMem_of_card_lt_card count
  refine ⟨s, mem_range.mp on, fun i hiIn => ?_⟩
  apply le_antisymm (Nat.div_le_div_right (Nat.add_le_add_right (ordered i hiIn) _))
  exact le_of_not_gt fun sep => outside (mem_biUnion.mpr ⟨i, hiIn, mem_filter.mpr ⟨on, sep⟩⟩)

/-- Offsets below the remaining space in the final block do not change
the quotient of the last occurrence index. -/
theorem shifted_last_block_eq_iff {D u s : ℕ} (positive : 0 < D) :
    (u+s)/D = u/D ↔ s < D-u%D := by
  have bound := Nat.mod_lt u positive
  have add : u+s = (u%D+s)+D*(u/D) := by
    have original := Nat.mod_add_div u D
    omega
  have zero : (u%D+s)/D + u/D = u/D ↔ (u%D+s)/D = 0 := by omega
  rw [add, Nat.add_mul_div_left _ _ positive, zero, Nat.div_eq_zero_iff_lt positive]
  omega

/-- A residue shift adds exactly one final block when it crosses the
remaining space. -/
theorem shifted_last_block_count {D u s : ℕ} (positive : 0 < D) (fit : s < D) :
    (u+s)/D = u/D + if s < D-u%D then 0 else 1 := by
  split_ifs with small
  · simpa only [Nat.add_zero] using (shifted_last_block_eq_iff positive).mpr small
  · have bound := Nat.mod_lt u positive
    have add : u+s = (u%D+s)+D*(u/D) := by
      have original := Nat.mod_add_div u D
      omega
    have lower : 1 ≤ (u%D+s)/D := (Nat.le_div_iff_mul_le positive).mpr (by omega)
    have upper : (u%D+s)/D < 2 := (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
    rw [add, Nat.add_mul_div_left _ _ positive]
    omega

end OnlineReachabilityPreservers
