import OnlineReachabilityPreservers.HarborColumn
import OnlineReachabilityPreservers.BeaconPurge

/-! The sources of earlier comparisons are retained in the original family. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Harbor
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {p D h : ℕ} {V : Type*} [LinearOrder V] [Fintype V] {rows : Fin p → List V}

theorem clip (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6) (T : ℕ) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ (∑ i, (kept i).length) + Fintype.card V*(2*T+1) ∧
      ∀ j z, z ∈ kept j → T ≤ (pool rows z j).card := by
  classical
  let pack (z) := (poor rows T z).image (fun i => (i,z))
  let E := univ.biUnion pack
  have cost : E.card ≤ Fintype.card V*(2*T+1) := by
    apply card_biUnion_le.trans
    exact (sum_le_sum fun z _ => card_image_le.trans (column (T := T) free z)).trans (by simp)
  refine ⟨erasePieceIncidences rows E,erasePieceIncidences_sublist rows E,
    (erasePieceIncidences_mass_add_loss ss univ E).symm.trans_le
      (Nat.add_le_add le_rfl ((card_le_card inter_subset_right).trans cost)),?_⟩
  intro j z hit
  obtain ⟨on,off⟩ := mem_erasePieceIncidences.mp hit
  by_contra! few
  exact off (mem_biUnion.mpr ⟨z,mem_univ _,mem_image.mpr
    ⟨j,mem_filter.mpr ⟨mem_univ _,on,few⟩,rfl⟩⟩)

omit [Fintype V] in
theorem external {j : Fin p} {z : V} (big : D+h+1 ≤ (pool rows z j).card)
    (i : Fin p) (B : Finset (Fin p)) (small : B.card ≤ h) :
    ∃ e : Fin D ↪ Fin p, ∀ d, e d ∉ B ∧ e d ≠ i ∧ z ∈ rows (e d) ∧
      e d < j ∧ Arc.Clear rows (e d) j z := by
  classical
  let A := pool rows z j \ insert i B
  have enough : D ≤ A.card := by
    have b : (pool rows z j).card ≤ A.card+(insert i B).card := card_le_card_sdiff_add_card
    have := card_insert_le i B
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥A) (by simpa using enough)
  refine ⟨g.trans (Function.Embedding.subtype _),fun d => ?_⟩
  obtain ⟨on,off⟩ := mem_sdiff.mp (g d).property
  simp only [mem_insert,not_or] at off
  exact ⟨off.2,off.1,(mem_filter.mp on).2⟩

end OnlineReachabilityPreservers.Detour.Harbor
