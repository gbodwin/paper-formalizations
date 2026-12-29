import Mathlib.Data.Rat.BigOperators
import LightEFTSpanners.CorrectedSeedRounding
import LightEFTSpanners.ConnectivityCuts
import LightEFTSpanners.ConnectivityOptimum
import LightSpanners.Greedy

/-! The uniform relative cut LP has requirement min(q+1, |δG(S)|).
Both directions use the actual unordered edge fault model. -/
namespace LightEFTSpanners.SeedRounding
open SimpleGraph LightSpanners Finset ConnectivityCuts
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

def cuts (G : SimpleGraph V) : Set (Finset (Sym2 V)) :=
  Set.range (edges G)

variable {G Q : SimpleGraph V} {q : ℕ}

theorem cut_inter (h : Q ≤ G) (S : Set V) :
    edges G S ∩ Q.edgeFinset = edges Q S := by
  ext e
  rw [mem_inter,edges,edges,mem_filter,mem_filter]
  exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨edgeFinset_mono h a.1,a.2⟩,a.1⟩⟩

theorem covers_of_preserver (h : IsFTConnectivityPreserver G Q q) :
    Covers (cuts G) (q+1) Q.edgeFinset := by
  rintro _ ⟨S,rfl⟩
  rw [cut_inter h.1]
  by_cases hl : q+1 ≤ (edges Q S).card
  · exact (min_le_left _ _).trans hl
  have hsub : edges G S ⊆ edges Q S := by
    rintro ⟨a,b⟩ he
    obtain ⟨hab,hcross⟩ := (mem_edges_pair G S a b).mp he
    apply (mem_edges_pair Q S a b).mpr
    refine ⟨?_,hcross⟩
    by_contra hn
    have hr := h.missing_edge_connected hab hn (edges Q S) (by omega)
    have hs := after_cut_reachable_sides Q S hr
    rcases hcross with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact hb (hs.mp ha)
    · exact ha (hs.mpr hb)
  exact (min_le_right _ _).trans (card_le_card hsub)

theorem preserver_of_covers (h : Q ≤ G) (hc : Covers (cuts G) (q+1) Q.edgeFinset) :
    IsFTConnectivityPreserver G Q q := by
  refine ⟨h,?_⟩
  intro F hF a b
  refine ⟨?_, Reachable.mono (afterFaults_mono h F)⟩
  rintro ⟨p⟩
  induction p with
  | nil => exact Reachable.refl _
  | @cons u v z huv _ ih =>
    apply Reachable.trans _ ih
    by_cases hm : Q.Adj u v
    · exact Adj.reachable ⟨hm,huv.2⟩
    have hr : Q.IsEdgeReachable (q+1) u v := by
      apply edgeReachable_of_cut_lower
      intro S hu hv
      have hb := hc (edges G S) ⟨S,rfl⟩
      rw [cut_inter h S] at hb
      have hss : edges Q S ⊂ edges G S := by
        refine ⟨?_,?_⟩
        · intro e he
          exact mem_filter.mpr ⟨edgeFinset_mono h (mem_filter.mp he).1,(mem_filter.mp he).2⟩
        · intro hsub
          exact hm ((mem_edges_pair Q S u v).mp (hsub ((mem_edges_pair G S u v).mpr
            ⟨huv.1,Or.inl ⟨hu,hv⟩⟩))).1
      have := card_lt_card hss
      omega
    apply hr
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Nat.lt_succ_of_le hF

theorem covered_iff (h : Q ≤ G) :
    Covers (cuts G) (q+1) Q.edgeFinset ↔ IsFTConnectivityPreserver G Q q :=
  ⟨preserver_of_covers h,covers_of_preserver⟩

theorem seed_preserver {w : Sym2 V → ℚ} {solve : Finset (Sym2 V) → Sym2 V → ℚ}
    (hs : SolverSpec G.edgeFinset (cuts G) (q+1) w solve)
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    let result := seed G.edgeFinset solve
    let H := edgeGraph result.1
    H.edgeFinset = result.1 ∧ IsFTConnectivityPreserver G H q ∧
      result.2 ≤ G.edgeFinset.card ∧
      ∀ R, IsFTConnectivityPreserver G R q →
        totalWeight H (fun e => (w e : ℝ)) ≤ 2*totalWeight R (fun e => (w e : ℝ)) := by
  obtain ⟨hsub,hc,hcalls,hcost⟩ := seed_spec hs hw
    (covers_of_preserver (self_connectivity_preserver G q))
  let H := edgeGraph (seed G.edgeFinset solve).1
  have he : H.edgeFinset = (seed G.edgeFinset solve).1 := by
    ext e
    rw [mem_edgeFinset,mem_edgeGraph]
    exact ⟨And.left,fun h => ⟨h,G.not_isDiag_of_mem_edgeFinset (hsub h)⟩⟩
  have hl : H ≤ G := by
    intro a b hab
    exact mem_edgeFinset.mp (hsub ((mem_edgeGraph _ s(a,b)).mp hab).1)
  refine ⟨he,preserver_of_covers hl (he.symm ▸ hc),hcalls,?_⟩
  intro R hr
  have h := hcost R.edgeFinset (edgeFinset_mono hr.1) (covers_of_preserver hr)
  rw [← he] at h
  unfold totalWeight
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hh
  exact hh

end LightEFTSpanners.SeedRounding
