import LightEFTSpanners.NativeResidualExtremal
import LightEFTSpanners.NativeCompleteInput

namespace LightEFTSpanners.NativeWeighted.Layers
open Finset SimpleGraph
open scoped NNReal
variable {V E : Type*} [Fintype V] [Fintype E]
variable {G : Graph V E} {w : E → ℝ≥0} {A H : Finset E} {q : ℕ}
variable {T : Fin (q+1) → Finset E} {t : ℝ≥0} {es : List E}
attribute [local instance] Classical.propDecidable

omit [Fintype E] in
/-- A single ordinary greedy pass seeded with just one member of the packing.
No shorter detour in this pass can be hidden behind a nonempty blocker. -/
theorem component_charge (i : Fin (q+1)) (hsub : T i ⊆ H)
    (ht : 2 < t+1) (hn : es.Nodup) (hsort : es.Pairwise (fun e d => w d ≤ w e))
    (U : Finset E) (hU : U ⊆ nativeGreedy G w t 0 (T i) es \ H)
    (c : (G.restrict (T i : Set E)).toSimpleGraph.ConnectedComponent) :
    (totalWeight w (componentCandidates G (T i) U c) : ℝ) ≤
      extremalLightness (Fintype.card V) ((t+1:ℝ≥0):ℝ) *
        (totalWeight w (componentForest G (T i) c) : ℝ) := by
  classical
  let C := componentCandidates G (T i) U c
  let F := componentForest G (T i) c
  let A := F ∪ C
  have hFT : F ⊆ T i := component_candidates_subset G (T i) (T i) c
  have hCU : C ⊆ U := component_candidates_subset G (T i) U c
  have hFA : F ⊆ A := subset_union_left
  have hends : ∀ e ∈ A, ∃ u v : G.vertexSet, G.IsLink e u.val v.val ∧
      u ∈ c.supp ∧ v ∈ c.supp := by
    intro e he
    rcases mem_union.mp he with hf | hc
    · exact ((mem_componentCandidates G (T i) (T i) c e).mp hf).2
    · exact ((mem_componentCandidates G (T i) U c e).mp hc).2
  have hAG : A ⊆ nativeGreedy G w t 0 (T i) es := by
    intro e he
    rcases mem_union.mp he with hf | hc
    · exact nativeGreedy_seed_subset G w t 0 (T i) es (hFT hf)
    · exact (mem_sdiff.mp (hU (hCU hc))).1
  obtain ⟨block,hblock,_⟩ := exists_traced_blockers G w t 0 (T i) es hsort
  have hclean : ∀ e ∈ A, e ∉ T i → Disjoint (block e) A := by
    intro e he hne
    have hzero := (hblock.sampling e (mem_sdiff.mpr ⟨hAG he,hne⟩)).1
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hzero)]
    simp
  have hcycle := hblock.clean_cycle hn hsort A hAG hclean
  have hconn := c.connected_toSimpleGraph
  have hspan := component_forest_spans G (T i) A c hconn hFA hends
  obtain ⟨K,R,hK,hforest,_,hKR,hRA,hnew,_,hbudget,hgirth⟩ :=
    exists_native_seed_prune G w A (T i) F (t+1) hspan hcycle
  have hKT := component_selected_tree G (T i) A K c hconn hFA hK hforest hends
  have hnative := native_component_extremal G w (T i) R K c hKR hKT
    (fun e he => hends e (hRA he)) (t+1) ht hgirth
  have hCR : C ⊆ R := by
    intro e he
    exact hnew (mem_sdiff.mpr ⟨mem_union_right _ he,
      fun hh => (mem_sdiff.mp (hU (hCU he))).2 (hsub hh)⟩)
  have hle : totalWeight w C ≤ totalWeight w R :=
    sum_le_sum_of_subset_of_nonneg hCR (fun _ _ _ => zero_le)
  exact (show (totalWeight w C : ℝ) ≤ (totalWeight w R : ℝ) by exact_mod_cast hle).trans
    (hnative.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hbudget)
      (extremalLightness_nonneg _ (by exact_mod_cast ht))))

/-- A projection of packed lifted forests may contain cycles. Only
reachability for omitted edges and congestion two are used. -/
structure Cover (G : Graph V E) (A H : Finset E) (q : ℕ) (T : Fin (q+1) → Finset E) : Prop where
  valid : A ⊆ inputEdges G
  seed : H ⊆ A
  subset : ∀ i, T i ⊆ H
  load : ∀ e, (univ.filter fun i => e ∈ T i).card ≤ 2
  paths : ∀ i e, e ∈ A → e ∉ H → ∀ u v : G.vertexSet, G.IsLink e u.val v.val →
    Nonempty (Walk G (T i) ∅ u v)

theorem partition (hb : Cover G A H q T) (i : Fin (q+1)) {U : Finset E} (hA : U ⊆ A \ H) :
    (∑ c, totalWeight w (componentCandidates G (T i) U c)) = totalWeight w U := by
  classical
  let C := componentCandidates G (T i) U
  have hc (e) (he : e ∈ U) : (HostCounting.hosts univ C e).card = 1 := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp (hA he)
    obtain ⟨u,v,hl⟩ := G.exists_isLink_of_mem_edgeSet (Set.mem_toFinset.mp (hb.valid ha))
    let a : G.vertexSet := ⟨u,hl.left_mem⟩
    let b : G.vertexSet := ⟨v,hl.right_mem⟩
    have hr := (walk_empty_iff_restrict G (T i) a b).mp (hb.paths i e ha hn a b hl)
    let c := (G.restrict (T i : Set E)).toSimpleGraph.connectedComponentMk a
    have hm : e ∈ C c := (mem_componentCandidates G _ _ _ _).mpr
      ⟨he,a,b,hl,rfl,ConnectedComponent.sound hr.symm⟩
    apply card_eq_one.mpr
    refine ⟨c,?_⟩
    ext d
    simp only [HostCounting.hosts,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun hd => component_candidate_unique G (T i) _ hd hm,fun heq => heq.symm ▸ hm⟩
  have hr : (∑ c, ∑ e ∈ C c, (w e : ℝ)) = ∑ e ∈ U, (w e : ℝ) := by
    rw [HostCounting.weighted_incidence univ U C (fun e => (w e : ℝ))
      (fun c _ => component_candidates_subset G (T i) U c)]
    exact sum_congr rfl fun e he => by rw [hc e he,Nat.cast_one,one_mul]
  unfold totalWeight
  exact_mod_cast hr

theorem charge (hb : Cover G A H q T) (i : Fin (q+1))
    (ht : 2 < t+1) (hn : es.Nodup) (hsort : es.Pairwise (fun e d => w d ≤ w e))
    (U : Finset E) (hU : U ⊆ nativeGreedy G w t 0 (T i) es \ H)
    (hA : U ⊆ A \ H) :
    (totalWeight w U : ℝ) ≤ extremalLightness (Fintype.card V) ((t+1:ℝ≥0):ℝ) *
        (totalWeight w (T i) : ℝ) := by
  classical
  have heq := partition (w:=w) hb i hA
  have hs := sum_le_sum (fun c (_ : c ∈ univ) => component_charge i (hb.subset i) ht hn hsort U hU c)
  rw [← mul_sum, ← NNReal.coe_sum, heq, ← NNReal.coe_sum] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast sum_component_forest_weights_le G w (T i))
    (extremalLightness_nonneg _ (by exact_mod_cast ht)))

end LightEFTSpanners.NativeWeighted.Layers
