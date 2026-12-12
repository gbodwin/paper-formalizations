import OnlineReachabilityPreservers.HalfSixGridChoice

/-! Exact residual configuration for the two-width argument. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

noncomputable def gridMixed (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) :=
  (rows i).toFinset.filter fun x =>
    let W := gridWidth L (rows i).length
    let a := rowStartRank rows i (RowArcStart rows i x)
    let b := rowStartRank rows i (RowEarlyStart rows i x)
    0 < a ∧ a/W < b/W ∧ b/W = (rows i).idxOf x/W

theorem grid_split_cover (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (L : ℕ) (i : Fin p) :
    (rows i).length ≤ gridCommon rows L i + gridMissed rows L i + (gridMixed rows L i).card := by
  let W := gridWidth L (rows i).length
  let C := compatibleRowEndpoints rows i W
  let F := missedScorePositions rows i W
  have cover : (rows i).toFinset ⊆ C ∪ F ∪ gridMixed rows L i := by
    intro x hx
    by_cases common : x ∈ C
    · exact mem_union_left _ (mem_union_left _ common)
    let a := rowStartRank rows i (RowArcStart rows i x)
    let b := rowStartRank rows i (RowEarlyStart rows i x)
    have h : ¬ (a=0 ∨ b=0 ∨ a/W=b/W) := fun e => common (mem_filter.mpr ⟨hx,e⟩)
    have lo : a/W ≤ b/W := Nat.div_le_div_right
      (rowArcRank_le_earlyRank free unique safe (i := i) (z := x) (show 0<b by omega))
    have hi : b ≤ (rows i).idxOf x := by
      apply rowStartRank_le _ (List.mem_toFinset.mp hx)
      intro y hy xy
      exact xy.2.2.asymm hy.1.2.2
    rcases (Nat.div_le_div_right (c := W) hi).lt_or_eq with lt|eq
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,lo.trans_lt lt,lt⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hx,show 0<a by omega,show a/W<b/W by omega,eq⟩)
  rw [← List.toFinset_card_of_nodup (ss i)]
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))

theorem grid_credit {M : ℕ} (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B) (L : ℕ)
    (low : M ≤ 10*∑ i, (rows i).length)
    (few : 2*(∑ i, (gridMixed rows L i).card) ≤ ∑ i, (rows i).length) :
    M ≤ 20*((∑ i, gridCommon rows L i) + ∑ i, gridMissed rows L i) := by
  have h := sum_le_sum (s := univ) fun i _ => grid_split_cover ss free unique safe L i
  rw [sum_add_distrib,sum_add_distrib] at h
  omega

end OnlineReachabilityPreservers
