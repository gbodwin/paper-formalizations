import LightEFTSpanners.CorrectedBoundedFlow
import LightEFTSpanners.CorrectedExactSeed

/-! Integer capacity tests for the actual unordered simple-graph
fault model. A symmetric capacity table contributes only its outgoing
orientation on a cut. -/
namespace LightEFTSpanners.Flow
open SimpleGraph Finset ConnectivityCuts
variable {n : ℕ}

def network (G : SimpleGraph (V n)) [DecidableRel G.Adj]
    (w : Sym2 (V n) → ℕ) : Capacity n :=
  tabulate fun a b => if G.Adj a b then w s(a,b) else 0

def connected (G : SimpleGraph (V n)) [DecidableRel G.Adj] (a b : V n) (k : ℕ) :=
  reaches (network G (fun _ => 1)) a b k

attribute [local instance] Classical.propDecidable

theorem network_cut (G : SimpleGraph (V n)) [DecidableRel G.Adj]
    (w : Sym2 (V n) → ℕ) (S : Finset (V n)) :
    cutValue (network G w) S = ∑ e ∈ edges G ↑S, w e := by
  simp only [cutValue,network,at_cell]
  rw [← sum_product',← sum_filter]
  apply sum_bij (fun p _ => s(p.1,p.2))
  · intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact (mem_edges_pair _ _ _ _).mpr ⟨he,Or.inl ⟨ha,mem_compl.mp hb⟩⟩
  · rintro ⟨a,b⟩ hab ⟨x,y⟩ hxy he
    obtain ⟨ha,_⟩ := mem_product.mp (mem_filter.mp hab).1
    obtain ⟨_,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
    rcases Sym2.eq_iff.mp he with h | h
    · exact Prod.ext h.1 h.2
    · exact False.elim ((mem_compl.mp hy) (h.1 ▸ ha))
  · rintro ⟨a,b⟩ he
    obtain ⟨hadj,hc⟩ := (mem_edges_pair _ _ _ _).mp he
    rcases hc with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_compl.mpr hb⟩,hadj⟩,rfl⟩
    · exact ⟨(b,a),mem_filter.mpr ⟨mem_product.mpr ⟨hb,mem_compl.mpr ha⟩,hadj.symm⟩,Sym2.eq_swap⟩
  · exact fun _ _ => rfl

theorem network_iff (G : SimpleGraph (V n)) [DecidableRel G.Adj]
    (w : Sym2 (V n) → ℕ) (a b : V n) (k : ℕ) :
    reaches (network G w) a b k = true ↔
      ∀ S : Set (V n), a ∈ S → b ∉ S → k ≤ ∑ e ∈ edges G S, w e := by
  rw [reaches_iff]
  constructor
  · intro h S ha hb
    have ht := h S.toFinset (by simpa using ha) (by simpa using hb)
    rwa [network_cut,Set.coe_toFinset] at ht
  · intro h S ha hb
    rw [network_cut]
    exact h _ ha hb

theorem connected_iff (G : SimpleGraph (V n)) [DecidableRel G.Adj] (a b : V n) (k : ℕ) :
    connected G a b k = true ↔ G.IsEdgeReachable k a b := by
  rw [connected,network_iff,edgeReachable_iff_cut_lower]
  simp

end LightEFTSpanners.Flow
