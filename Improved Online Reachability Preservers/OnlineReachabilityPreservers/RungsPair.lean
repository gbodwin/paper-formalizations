import OnlineReachabilityPreservers.RungsCharge

/-! Use the top width on short rows. On all others use the shared menu. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Rungs
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L t j : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p}
    {T : Fin p → Finset (Fin n)}

def exponent (w : Fin t → ℕ) : Fin t ⊕ Fin t → ℕ
  | .inl a => a.val
  | .inr b => w b

theorem largest (rows : Fin p → List (Fin n)) (i : Fin p) (W : ℕ) :
    ∃ c, ((range 2).biUnion (rowScoreClass rows i W)).card ≤
      2*(rowScoreClass rows i W c).card := by
  obtain ⟨c,_,best⟩ := exists_max_image (range 2)
    (fun k => (rowScoreClass rows i W k).card) (nonempty_range_iff.mpr (by decide))
  exact ⟨c,card_biUnion_le.trans ((sum_le_sum best).trans_eq
    (by rw [sum_const,card_range,smul_eq_mul]))⟩

theorem largest_fine (hi : j ≤ ceiling rows L i)
    (limit : ((levels rows L T i).filter (j < ·)).card < t) :
    ∃ g, j ≤ g ∧ g ≤ ceiling rows L i ∧
      ((candidates rows L T i j).biUnion fun k => rowScoreClass rows i L (k+1)).card ≤
        t * (rowScoreClass rows i L (g+1)).card := by
  let B := candidates rows L T i j
  obtain ⟨g,hg,best⟩ := exists_max_image B (fun k => (rowScoreClass rows i L (k+1)).card)
    ⟨j,mem_insert_self ..⟩
  have ok : j ≤ g ∧ g ≤ ceiling rows L i := by
    rcases mem_insert.mp hg with eq|hit
    · exact eq.symm ▸ (show j ≤ j ∧ j ≤ ceiling rows L i from ⟨le_rfl,hi⟩)
    exact ⟨(mem_filter.mp hit).2.le,bounded rows L T i g (mem_filter.mp hit).1⟩
  exact ⟨g,ok.1,ok.2,card_biUnion_le.trans ((sum_le_sum best).trans
    (by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ (few limit)))⟩

theorem pair (simple : (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (pos : 0 < L) (ht : 0 < t) (sub : T i ⊆ (rows i).toFinset)
    (w : Fin t → ℕ) (choose : t ≤ ceiling rows L i → ∃ b, t ≤ w b ∧
      w b ≤ ceiling rows L i ∧ ((levels rows L T i).filter (w b < ·)).card < t) :
    ∃ u : Fin t ⊕ Fin t, ∃ C F : ℕ, (T i).card ≤ 2*C + t*F ∧
      ChargedRowPack rows i (L*2^(exponent w u)) C (4*((rows i).length+L)) ∧
      ChargedRowPack rows i L F (2*((rows i).length/t)) := by
  by_cases high : t ≤ ceiling rows L i
  · obtain ⟨b,lo,hi,few'⟩ := choose high
    obtain ⟨c,co⟩ := largest rows i (L*2^(w b))
    obtain ⟨g,left,right,fi⟩ := largest_fine hi few'
    have bound := card_le_card (options free unique safe pos sub (w b))
    exact ⟨.inr b,_,_,bound.trans ((card_union_le ..).trans (Nat.add_le_add co fi)),
      coarse simple free unique safe pos hi c,
      fine simple free unique safe pos ht (lo.trans left) right⟩
  let H := ceiling rows L i
  obtain ⟨c,co⟩ := largest rows i (L*2^H)
  have covered : T i ⊆ (range 2).biUnion (rowScoreClass rows i (L*2^H)) := by
    intro x hx
    exact mem_biUnion.mpr ⟨_,mem_range.mpr
      (Nat.lt_succ_of_le (at_top (rows := rows) (i := i) (x := x) pos)),
      mem_filter.mpr ⟨sub hx,rfl⟩⟩
  exact ⟨.inl ⟨H,lt_of_not_ge high⟩,_,0,
    (card_le_card covered).trans (co.trans (Nat.le_add_right ..)),
    coarse simple free unique safe pos le_rfl c,ChargedRowPack.empty ..⟩

end OnlineReachabilityPreservers.Rungs
