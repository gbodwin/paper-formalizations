import LightEFTSpanners.CorrectedPaidBudget

/-! If m ≤ q+1, every connectivity preserver has all input edges.
This is an exact short circuit of the measured purchase routine. -/
namespace LightEFTSpanners.SeedMatrix.Meter
open Finset SimpleGraph ConnectivityCuts Raw LightSpanners
variable {n q : ℕ} {xs : List (Row n)}

attribute [local instance] Classical.propDecidable

theorem small_unique (hv : Valid xs) (hm : xs.length ≤ q+1) (R : SimpleGraph (Fin n))
    (hR : IsFTConnectivityPreserver (graph xs) R q) : R = graph xs := by
  refine le_antisymm hR.1 ?_
  intro a b ha
  by_contra hb
  have hcut := edgeReachable_le_cut R ({a} : Set (Fin n))
    (hR.missing_edge_edgeReachable ha hb) (Set.mem_singleton _) (by simpa using ha.ne.symm)
  have hr : R.edgeFinset ⊂ (graph xs).edgeFinset := by
    refine ⟨edgeFinset_mono hR.1,fun hs => hb ?_⟩
    have he : s(a,b) ∈ (graph xs).edgeFinset := mem_edgeFinset.mpr ha
    exact mem_edgeFinset.mp (hs he)
  have hg : (graph xs).edgeFinset.card ≤ xs.length := by
    rw [← keys_eq hv]
    simpa only [keys,List.length_map] using List.toFinset_card_le (xs.map Row.key)
  have hc := hcut.trans (show (edges R {a}).card ≤ R.edgeFinset.card from card_filter_le _ _)
  exact (not_lt_of_ge (hg.trans hm)) (hc.trans_lt (card_lt_card hr))

theorem small_compute (hv : Valid xs) (hm : xs.length ≤ q+1) :
    compute xs q = (keys xs,0) := by
  have h := compute_spec hv q
  have he := small_unique hv hm _ h.2.1
  apply Prod.ext
  · rw [← h.1,he]; exact (keys_eq hv).symm
  · rfl

end LightEFTSpanners.SeedMatrix.Meter
