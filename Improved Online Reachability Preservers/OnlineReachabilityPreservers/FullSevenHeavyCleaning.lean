import OnlineReachabilityPreservers.FullSevenHeavyPieces

/-! Original caps after retaining three fifths with original centers. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Keep all pieces of long survivors and spend the remaining row budget
on short survivors. Centers are tested in the original family. -/
theorem regularization_list_frozen_full_seven_of_three_fifths {n p : ℕ}
    (paths kept : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7) (sub : ∀ i, (kept i).Sublist (paths i))
    (center : OriginalCenter paths kept)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (enough : 3*(∑ i, (paths i).length)≤5*(∑ i, (kept i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤48*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  by_cases low : M≤8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,cleanSimple,cleanFree,keep,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free.halfFree (by omega) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,cleanSimple,cleanFree,by omega,upper,caps⟩
  have room : 8*max n p≤M := (Nat.lt_of_not_ge low).le
  have roomP := (Nat.mul_le_mul_left 8 (le_max_right _ _)).trans room
  have nd (i : Fin p) := (sub i).nodup (simple i)
  have upper : (∑ i, (kept i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
  obtain ⟨indexes⟩ := exists_packedPathRanks paths simple
    (fun _ short => free (short.trans (by decide)))
  let L := 4*M/p
  have pos : 0<L := (four_average_width hp long).1
  have width : 31*M≤8*(L*p) := by
    have := four_average_width_product (M := M) hp
    unfold L
    omega
  obtain ⟨cuts,bound,legal,widths⟩ := survivor_packing_long simple sub free center indexes pos
  let pieces := survivorPiece kept indexes cuts
  let A := univ.filter fun i => L ≤ (kept i).length
  let H := ∑ i ∈ A, (kept i).length
  let B := H/L
  let heavy := univ.filter fun j : PackedBlockIndex cuts => j.fst ∈ A
  have rows : A.card ≤ B := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    simpa using (sum_le_sum (s := A) (f := fun _ => L) (g := fun i => (kept i).length)
      fun i hi => (mem_filter.mp hi).2)
  change cuts.card ≤ 2*B at bound
  have count : heavy.card ≤ 3*B := by
    have h : heavy.card ≤ A.card + cuts.card := packed_parent_count cuts A
    omega
  have cost : B*L ≤ ∑ j ∈ heavy, (pieces j).length :=
    (Nat.div_mul_le_self H L).trans_eq (survivor_parent_mass nd sub indexes cuts A).symm
  have all : Fintype.card (PackedBlockIndex cuts) ≤ p+2*B := by
    rw [packedBlockIndex_card,Fintype.card_fin]
    omega
  have total := survivorPiece_sum nd sub indexes cuts
  obtain ⟨S,budget,pay⟩ := trim_with_long_rows (fun j => (pieces j).length) heavy hp
    (hn.trans_le dense) enough upper total width cost count all
  let out (i : S) := pieces i.val
  have mass : (∑ i, (out i).length)=∑ j ∈ S, (pieces j).length :=
    S.sum_coe_sort (fun j => (pieces j).length)
  have cap : (∑ i, (out i).length) ≤ M := by
    rw [mass]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)).trans
      (total.trans_le upper)
  have paid : (27/50:ℝ)*M ≤ ((∑ i, (out i).length : ℕ):ℝ) := by
    rw [← mass] at pay
    have h : 27*(M:ℝ) ≤ 50*((∑ i, (out i).length : ℕ):ℝ) := by exact_mod_cast pay
    linarith
  have safe : BridgeFree (Before out) 7 := by
    intro k size
    exact ⟨fun bridge => (legal size).false
      (bridge.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step))⟩
  exact regularization_list_frozen_full_of_width_capped_rows (retention := 48) out
    (fun i => List.filter_sublist.nodup (nd i.val.fst)) safe hn hp
    ((Nat.mul_le_mul_left 8 (le_max_left _ _)).trans room) long (by decide)
    (by simpa only [Fintype.card_coe] using budget) (fun i => widths i.val) cap paid (by norm_num)

theorem regularization_list_frozen_full_seven_of_two_fifths_erasure {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7) (deleted : Finset (Fin p × Fin n))
    (center : OriginalCenter paths (erasePieceIncidences paths deleted))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (cost : 5*(pieceIncidences paths univ ∩ deleted).card≤2*(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤48*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_full_seven_of_three_fifths paths
    (erasePieceIncidences paths deleted) simple free (erasePieceIncidences_sublist paths deleted)
    center hn hp dense long
  have := erasePieceIncidences_mass_add_loss simple univ deleted
  omega

/-- The same two-fifths erasure condition gives a distinct nonempty
witness for literal input. -/
theorem regularization_literal_frozen_full_seven_of_two_fifths_erasure {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i≠[]) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7) (deleted : Finset (Fin p × Fin n))
    (center : OriginalCenter paths (erasePieceIncidences paths deleted))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (cost : 5*(pieceIncidences paths univ ∩ deleted).card≤2*(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤48*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 48)
    paths distinct nonempty simple free (by omega) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_two_fifths_erasure paths simple free deleted center hn hp dense long cost

end OnlineReachabilityPreservers
