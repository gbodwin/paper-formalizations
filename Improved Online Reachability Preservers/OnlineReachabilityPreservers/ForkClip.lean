import OnlineReachabilityPreservers.ForkCount

/-! Remove whole low-degree columns. The remaining columns retain
all their incident rows and the protected comparisons persist. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Fork
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ} {rows kept : Fin p → List (Fin n)}

theorem Protected.sublist (safe : Protected rows h) (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (kept i).Sublist (rows i)) : Protected kept h := by
  intro i x y a xy route nd off size
  have pass {j u v} (step : Before kept j u v) : Before rows j u v :=
    listBefore_of_sublist (ss j) (sub j) step
  have strong := safe (pass xy) (route.lift ss sub) nd off size
  refine ⟨xy,?_⟩
  intro u b v t start ib yv tail clean oi ob small
  exact strong.2 (start.imp_right pass) ib (pass yv) (tail.lift ss sub) clean oi ob small

theorem clip (ss : ∀ i, (rows i).Nodup) (D : ℕ) :
    ∃ out : Fin p → List (Fin n), (∀ i, (out i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ (∑ i, (out i).length)+n*(D+1) ∧ Rich out D := by
  let low (y : Fin n) := if (incident rows y).card ≤ D+1 then
    (incident rows y).image (fun i => (i,y)) else ∅
  let E := univ.biUnion low
  have pay : E.card ≤ n*(D+1) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => D+1) ?_).trans (by simp)
    intro y _
    unfold low
    split
    · exact card_image_le.trans (by assumption)
    simp
  let out := erasePieceIncidences rows E
  refine ⟨out,erasePieceIncidences_sublist rows E,?_,?_⟩
  · exact (erasePieceIncidences_mass_add_loss ss univ E).symm.trans_le
      (Nat.add_le_add le_rfl ((card_le_card inter_subset_right).trans pay))
  intro j z hz
  obtain ⟨m,off⟩ := mem_erasePieceIncidences.mp hz
  have high : ¬ (incident rows z).card ≤ D+1 := by
    intro small
    apply off
    refine mem_biUnion.mpr ⟨z,mem_univ _,?_⟩
    simp only [low,small,↓reduceIte]
    exact mem_image_of_mem _ (show j ∈ incident rows z from mem_filter.mpr ⟨mem_univ _,m⟩)
  apply le_trans (show D+2 ≤ (incident rows z).card by omega)
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,mem_erasePieceIncidences.mpr ⟨(mem_filter.mp hi).2,?_⟩⟩
  intro bad
  obtain ⟨y,_,hit⟩ := mem_biUnion.mp bad
  unfold low at hit
  split at hit
  · rename_i small
    obtain ⟨a,_,eq⟩ := mem_image.mp hit
    exact high ((Prod.mk.inj eq).2 ▸ small)
  simp at hit

end OnlineReachabilityPreservers.Detour.Fork
