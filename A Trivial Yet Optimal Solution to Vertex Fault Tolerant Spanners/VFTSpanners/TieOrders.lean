import VFTSpanners.EdgeMain
import VFTSpanners.RealBounds

namespace VFTSpanners
open SimpleGraph Finset
open scoped ENNReal
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

/-- Every permutation of the input satisfying the weight order is allowed.
The recursions consume the tail first. -/
theorem all_orders (G : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ)
    (hk : 1 ≤ k) (hf : 1 ≤ f) (hw : ∀ e, 0 ≤ w e)
    (l : List (Sym2 V)) (hp : l.Perm G.edgeFinset.toList)
    (hs : l.Pairwise (fun e d => w d ≤ w e)) :
    let A := edgeGraph (greedyEdges w k f l)
    let B := edgeGraph (edgeGreedyEdges w k f l)
    let bound := 36*f^2*extremalEdges (max 2 (Fintype.card V/f)) (k+1)
    (A ≤ G ∧ (∀ F : Finset V, F.card ≤ f → ∀ u v,
      faultDistance A w F u v ≤ (k : ℝ≥0∞)*faultDistance G w F u v) ∧
      A.edgeFinset.card ≤ bound) ∧
    (B ≤ G ∧ (∀ F : Finset (Sym2 V), F.card ≤ f → ∀ u v,
      edgeFaultDistance B w F u v ≤ (k : ℝ≥0∞)*edgeFaultDistance G w F u v) ∧
      B.edgeFinset.card ≤ bound) := by
  intro A B bound
  have hm (e : Sym2 V) : e ∈ l ↔ e ∈ G.edgeSet := by rw [hp.mem_iff,mem_toList,mem_edgeFinset]
  have hl (e : Sym2 V) (he : e ∈ l) := G.not_isDiag_of_mem_edgeFinset
    (mem_edgeFinset.mpr ((hm e).mp he))
  have hnd := hp.nodup_iff.mpr G.edgeFinset.nodup_toList
  have aux (T : Finset (Sym2 V)) (ht : T ⊆ l.toFinset) :
      edgeGraph T ≤ G ∧ ∀ J : SimpleGraph V, J = edgeGraph T → J.edgeFinset = T := by
    constructor
    · apply edgeSet_subset_edgeSet.mp
      exact fun e he => (hm e).mp (List.mem_toFinset.mp (ht ((mem_edgeGraph T e).mp he).1))
    · rintro J rfl
      ext e
      rw [mem_edgeFinset,mem_edgeGraph]
      exact and_iff_left_of_imp (fun he => hl e (List.mem_toFinset.mp (ht he)))
  obtain ⟨ha,hca⟩ := aux _ (greedyEdges_subset w k f l)
  obtain ⟨hb,hcb⟩ := aux _ (edgeGreedyEdges_subset w k f l)
  have hv : IsVFTSpanner G A w k f := covered_edges_spanner ha
    (fun e he => greedyEdges_covered w k f hk hw l hl e ((hm e).mpr he))
  have he : IsEFTSpanner G B w k f := edgeCovered_edges_spanner hb
    (fun e he => edgeGreedyEdges_covered w k f hk hw l hl e ((hm e).mpr he))
  obtain ⟨D,hD,hd⟩ := greedy_blocking w k f hw l hnd hs hl
  obtain ⟨E,hE,he'⟩ := edgeGreedy_blocking w k f hw l hnd hs hl
  exact ⟨⟨ha,hv.distance_le hk,blocking_extremal_bound_paper A D _ _ hf hD
    (by rw [hca A rfl]; exact hd)⟩,⟨hb,he.distance_le hk,
      blocking_extremal_bound_paper B E _ _ hf hE (by rw [hcb B rfl]; exact he')⟩⟩

omit [DecidableEq V] in
theorem any_order_moore (H : SimpleGraph V) (r f : ℕ) (hr : 1 ≤ r) (hf : 1 ≤ f)
    (h : H.edgeFinset.card ≤ 36*f^2*extremalEdges (max 2 (Fintype.card V/f)) (2*r-1+1)) :
    (H.edgeFinset.card : ℝ) ≤ 72*(Fintype.card V : ℝ)^(1+1/(r : ℝ))*(f : ℝ)^(1-1/(r : ℝ)) := by
  apply real_bound_of_power_bound _ _ _ _ hr
  rw [show 2*r-1+1 = 2*r by omega] at h
  by_cases hn : 2*f ≤ Fintype.card V
  · exact moore_substitution _ _ _ _ 2 hf hr hn (mooreBound_two r hr) h
  · apply dense_fault_power_bound _ _ _ _ 2 hr (by decide) (by omega)
    have hc := H.card_edgeFinset_le_card_choose_two
    rw [Nat.choose_two_right] at hc
    exact hc.trans ((Nat.div_le_self _ _).trans
      (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

theorem all_orders_corollary (G : SimpleGraph V) (w : Sym2 V → ℝ) (r f : ℕ)
    (hr : 1 ≤ r) (hf : 1 ≤ f) (hw : ∀ e, 0 ≤ w e)
    (l : List (Sym2 V)) (hp : l.Perm G.edgeFinset.toList)
    (hs : l.Pairwise (fun e d => w d ≤ w e)) :
    let C := 72*(Fintype.card V : ℝ)^(1+1/(r : ℝ))*(f : ℝ)^(1-1/(r : ℝ))
    ((edgeGraph (greedyEdges w (2*r-1) f l)).edgeFinset.card : ℝ) ≤ C ∧
    ((edgeGraph (edgeGreedyEdges w (2*r-1) f l)).edgeFinset.card : ℝ) ≤ C := by
  obtain ⟨⟨_,_,ha⟩,⟨_,_,hb⟩⟩ := all_orders G w (2*r-1) f (by omega) hf hw l hp hs
  exact ⟨any_order_moore _ r f hr hf ha,any_order_moore _ r f hr hf hb⟩

end VFTSpanners
