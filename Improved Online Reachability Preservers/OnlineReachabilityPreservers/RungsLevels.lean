import OnlineReachabilityPreservers.RungsSelection

/-! A long row uses its chosen width or one of a small number of fine levels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Rungs
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L t j : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p}
    {T : Fin p → Finset (Fin n)}

def ceiling (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) :=
  Nat.log 2 ((rows i).length / L)

/-- Positive levels are indexed by the binary exponent of the block gap.
Compatible positions also get exponent zero. -/
noncomputable def levels (rows : Fin p → List (Fin n)) (L : ℕ)
    (T : Fin p → Finset (Fin n)) (i : Fin p) :=
  (T i).image fun x => rowScoreLevel rows i L x - 1

theorem bounded (rows : Fin p → List (Fin n)) (L : ℕ)
    (T : Fin p → Finset (Fin n)) (i : Fin p) :
    ∀ g ∈ levels rows L T i, g ≤ ceiling rows L i := by
  intro g h
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  unfold rowScoreLevel
  split
  · exact Nat.zero_le _
  rw [Nat.add_sub_cancel]
  exact Nat.log_mono_right ((Nat.sub_le ..).trans
    (Nat.div_le_div_right (show rowStartRank rows i (RowEarlyStart rows i x) ≤
      (rows i).length from Finset.sup_le fun _ _ => List.idxOf_le_length)))

/-- Include the borderline exponent j to account for rounding. -/
noncomputable def candidates (rows : Fin p → List (Fin n)) (L : ℕ)
    (T : Fin p → Finset (Fin n)) (i : Fin p) (j : ℕ) :=
  insert j ((levels rows L T i).filter (j < ·))

theorem few (h : ((levels rows L T i).filter (j < ·)).card < t) :
    (candidates rows L T i j).card ≤ t := by
  exact (card_insert_le ..).trans h

theorem options (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (pos : 0 < L) (sub : T i ⊆ (rows i).toFinset) (j : ℕ) :
    T i ⊆ ((range 2).biUnion (rowScoreClass rows i (L*2^j))) ∪
      (candidates rows L T i j).biUnion (fun g => rowScoreClass rows i L (g+1)) := by
  intro x hx
  have limit : (rows i).length / L < 2^(j+(ceiling rows L i + 1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  rcases halfSix_fine_or_coarse_level free unique safe i (sub hx) pos limit with h|h
  · exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le h),
      mem_filter.mpr ⟨sub hx,rfl⟩⟩)
  have lo := (mem_Icc.mp h).1
  let g := rowScoreLevel rows i L x - 1
  have mem : g ∈ levels rows L T i := mem_image.mpr ⟨x,hx,rfl⟩
  have bound : j ≤ g := by unfold g; omega
  have active : g ∈ candidates rows L T i j := by
    rcases bound.eq_or_lt with eq|lt
    · exact mem_insert.mpr (.inl eq.symm)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem,lt⟩))
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨g,active,mem_filter.mpr ⟨sub hx,by unfold g; omega⟩⟩)

end OnlineReachabilityPreservers.Rungs
