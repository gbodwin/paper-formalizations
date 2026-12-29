import LightEFTSpanners.CorrectedExtremalBoundary
import LightEFTSpanners.NativeSquareRootOutput
import LightEFTSpanners.RoundedCompetition

/-! Extend the public 013fcd1d residual charging argument to threshold 2.
Only the supremum bound and its consequences change. Native simplicity was
already proved at threshold 2. The original graph, IDs, costs and algorithms
are reused unchanged. See generate.py for every source range. -/
namespace LightEFTSpanners
open SimpleGraph Finset LightSpanners
variable {V : Type*}
attribute [local instance] Classical.propDecidable
theorem boundary_nonnegative_extremal_tree_bound [Fintype V] {G T : SimpleGraph V}
    {w : Sym2 V → ℝ} {g : ℝ} {n : ℕ} (hTG : T ≤ G) (hT : T.IsTree)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hgirth : WeightedGirthAbove G w g)
    (hg : 2 ≤ g) (hcard : Fintype.card V ≤ n) :
    totalWeight G w ≤ extremalLightness n g * totalWeight T w := by
  classical
  have hL := corrected_extremalLightness_nonneg n hg
  by_cases hn : 2 ≤ Fintype.card V
  · have hbound : ∀ d : ℝ, 0 < d → totalWeight G w ≤
        extremalLightness n g * totalWeight T w + d *
          (extremalLightness n g * T.edgeFinset.card) := by
      intro d hd
      let wd := fun e => w e + d
      have hwd : ∀ e ∈ G.edgeSet, 0 < wd e := fun e he => by dsimp [wd]; linarith [hw e he]
      obtain ⟨K,hKG,hK,hbot⟩ := exists_bottleneck_spanning_tree G wd (hT.connected.mono hTG)
      have hmin := minimumSpanningTree_of_bottleneck hK hKG hbot
      have hKpos := tree_totalWeight_pos hK hn wd (fun e he => hwd e (edgeSet_mono hKG he))
      have hlight := corrected_lightness_le_extremal hmin hwd
        (nonnegative_girth_add_constant hw hgirth d hd.le) hg hn hcard
      have hmul : totalWeight G wd ≤ extremalLightness n g * totalWeight K wd :=
        (div_le_iff₀ hKpos).mp hlight
      have hupper := hmul.trans (mul_le_mul_of_nonneg_left (hmin.2.2 T hTG hT) hL)
      have hGsum : totalWeight G wd = totalWeight G w + G.edgeFinset.card*d := by
        simp [totalWeight,wd,sum_add_distrib,mul_comm]
      have hTsum : totalWeight T wd = totalWeight T w + T.edgeFinset.card*d := by
        simp [totalWeight,wd,sum_add_distrib,mul_comm]
      rw [hGsum,hTsum] at hupper
      have hcount : 0 ≤ (G.edgeFinset.card : ℝ) := by positivity
      nlinarith
    exact le_of_positive_linear_perturbation hbound
  · have hc : Fintype.card V ≤ 1 := by omega
    let : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hc
    have hGb : G = ⊥ := by
      ext u v
      simp [Subsingleton.elim u v]
    have hTb : T = ⊥ := le_bot_iff.mp (hGb ▸ hTG)
    subst G
    subst T
    have hz : totalWeight (⊥ : SimpleGraph V) w = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      simp only [mem_edgeFinset,edgeSet_bot,Set.mem_empty_iff_false] at he
    rw [hz]
    simp

end LightEFTSpanners

namespace LightEFTSpanners.NativeWeighted
open Finset SimpleGraph
open scoped NNReal
variable {V E W : Type*}
attribute [local instance] Classical.propDecidable
namespace NativeSimpleModel
variable {G : Graph V E} {R : Finset E} {j : W ↪ G.vertexSet}
theorem boundary_extremal_bound [Fintype W] (M : NativeSimpleModel G R j) (w : E → ℝ≥0)
    (K : Finset E) (hK : K ⊆ R) (hT : (M.project K).IsTree) (b : ℝ≥0)
    (hb : 2 ≤ b) (hg : NativeWeightedGirthAbove G R w b) (n : ℕ)
    (hcard : Fintype.card W ≤ n) :
    (totalWeight w R : ℝ) ≤ extremalLightness n (b:ℝ) * (totalWeight w K : ℝ) := by
  have h := boundary_nonnegative_extremal_tree_bound (M.project_mono hK) hT
    (fun e _ => M.weights_nonneg w e) (M.girth_project hg) (by exact_mod_cast hb) hcard
  rwa [M.totalWeight_project w Subset.rfl,M.totalWeight_project w hK] at h

end NativeSimpleModel
end LightEFTSpanners.NativeWeighted

namespace LightEFTSpanners.NativeWeighted
open Finset SimpleGraph
open scoped NNReal
variable {V E : Type*}
attribute [local instance] Classical.propDecidable

/-- The native pruned host is bounded using its actual component cardinality,
then the established exact-order extremal monotonicity. All weights may be zero. -/
theorem boundary_native_component_extremal [Fintype V] (G : Graph V E) (w : E → ℝ≥0)
    (T R K : Finset E) (c : (G.restrict (T : Set E)).toSimpleGraph.ConnectedComponent)
    (hKR : K ⊆ R) (hK : (((G.restrict (K : Set E)).toSimpleGraph).induce c.supp).IsTree)
    (hends : ∀ e ∈ R, ∃ x y : G.vertexSet, G.IsLink e x.val y.val ∧ x ∈ c.supp ∧ y ∈ c.supp)
    (b : ℝ≥0) (hb : 2 ≤ b) (hg : NativeWeightedGirthAbove G R w b) :
    (totalWeight w R : ℝ) ≤ extremalLightness (Fintype.card V) (b:ℝ) * (totalWeight w K : ℝ) := by
  classical
  let : Nonempty c := hK.connected.nonempty
  let j : c ↪ G.vertexSet := ⟨Subtype.val,Subtype.val_injective⟩
  have he : ∀ e ∈ R, ∃ u v : c, G.IsLink e (j u).val (j v).val := by
    intro e he
    obtain ⟨x,y,hl,hx,hy⟩ := hends e he
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,hl⟩
  let M := nativeSimpleModel G R j (hg.simple hb) he
  have hproj : M.project K = ((G.restrict (K : Set E)).toSimpleGraph).induce c.supp := by
    ext u v
    rw [M.project_adj hKR]
    constructor
    · rintro ⟨hne,e,he,hl⟩
      exact ⟨fun h => hne (Subtype.ext h),e,he,hl⟩
    · rintro ⟨hne,e,he,hl⟩
      exact ⟨fun h => hne (congrArg Subtype.val h),e,he,hl⟩
  have hcard : Fintype.card c ≤ Fintype.card V :=
    Fintype.card_le_of_injective (fun u : c => u.val.val)
      (Subtype.val_injective.comp Subtype.val_injective)
  exact M.boundary_extremal_bound w K hKR (hproj.symm ▸ hK) b hb hg _ hcard

end LightEFTSpanners.NativeWeighted

namespace LightEFTSpanners.NativeWeighted
open Finset SimpleGraph
open scoped NNReal
variable {V E : Type*}
attribute [local instance] Classical.propDecidable

/-- A residual-sampled component retains full-blocker cycle exclusion. The
accepted pruning and exact native extremal transport give the factor L+1. -/
theorem boundary_native_residual_component_bound [Fintype V] [Fintype E]
    {G : Graph V E} {w : E → ℝ≥0} {H : Finset E} {q : ℕ}
    {T : Fin (q+1) → Finset E} (hb : SeedForestBudget G w H q T)
    (t : ℝ≥0) (ht : 2 ≤ t+1) (f r : ℕ) (hr : 0 < r) (es : List E) (hn : es.Nodup)
    (hsort : es.Pairwise (fun e d => w d ≤ w e))
    (hH : H ⊆ inputEdges G) (hinput : ∀ e ∈ es, e ∈ inputEdges G)
    (U : Finset E) (hUS : U ⊆ nativeGreedy G w t f H es \ H)
    (block : E → Finset E) (hblock : TracedBlockers G w t f H es block)
    (hcap : ∀ e ∈ U, (block e \ H).card ≤ r)
    (i : Fin (q+1)) (c : (G.restrict (T i : Set E)).toSimpleGraph.ConnectedComponent) :
    (totalWeight w (componentCandidates G (T i)
      (hostCandidates U T block i) c) : ℝ) ≤
      4*(r:ℝ)*(extremalLightness (Fintype.card V) ((t+1:ℝ≥0):ℝ)+1)*
        (totalWeight w (componentForest G (T i) c) : ℝ) := by
  classical
  let C := componentCandidates G (T i) (hostCandidates U T block i) c
  let F := componentForest G (T i) c
  have hU : U ⊆ inputEdges G \ H := by
    intro e he
    exact mem_sdiff.mpr ⟨nativeGreedy_input_containment G w t f H es hH hinput
      (mem_sdiff.mp (hUS he)).1,(mem_sdiff.mp (hUS he)).2⟩
  obtain ⟨S,A,hS,hA,hAI,hFA,htree,hends,hclean,hweight⟩ := exists_residual_sampled_component_host hb
    U hU block r hr hcap
    (fun e he => (hblock.sampling e (hUS he)).2.1) i c
  have hCU : C ⊆ U := (component_candidates_subset G (T i) _ c).trans (filter_subset _ _)
  have hFH : F ⊆ H := (component_candidates_subset G (T i) (T i) c).trans (hb.subset i)
  have hAG : A ⊆ nativeGreedy G w t f H es := by
    intro e he
    rw [hA] at he
    rcases mem_union.mp he with he | he
    · exact nativeGreedy_seed_subset G w t f H es (hFH he)
    · exact (mem_sdiff.mp (hUS (hCU (mem_filter.mp he).1))).1
  have hclean' : ∀ e ∈ A, e ∉ H → Disjoint (block e) A := by
    intro e he hes
    rw [hA] at he
    rcases mem_union.mp he with he | he
    · exact False.elim (hes (hFH he))
    · exact hclean e he
  have hcycle := hblock.clean_cycle hn hsort A hAG hclean'
  have hspan := component_forest_spans G (T i) A c htree.connected hFA hends
  obtain ⟨K,R,hK,hforest,hR,hKR,hRA,hnew,hspanR,hbudget,hgirth⟩ :=
    exists_native_seed_prune G w A H F (t+1) hspan hcycle
  have hKT := component_selected_tree G (T i) A K c htree.connected hFA hK hforest hends
  have hnative := boundary_native_component_extremal G w (T i) R K c hKR hKT
    (fun e he => hends e (hRA he)) (t+1) ht hgirth
  have hsurvive : BlockerSampling.surviving C (fun e => block e \ H) S ⊆ R := by
    intro e he
    apply hnew
    refine mem_sdiff.mpr ⟨?_,(mem_sdiff.mp (hUS (hCU (mem_filter.mp he).1))).2⟩
    rw [hA]
    exact mem_union_right _ he
  have hcover : A ⊆ R ∪ F := by
    intro e he
    rw [hA] at he
    rcases mem_union.mp he with he | he
    · exact mem_union_right _ he
    · exact mem_union_left _ (hsurvive he)
  have hloss : (totalWeight w A : ℝ) ≤ (totalWeight w R : ℝ) + (totalWeight w F : ℝ) := by
    exact_mod_cast native_weight_cover w A R F hcover
  have hbudget' : (totalWeight w K : ℝ) ≤ (totalWeight w F : ℝ) := by exact_mod_cast hbudget
  have hL := corrected_extremalLightness_nonneg (Fintype.card V) (show (2:ℝ) ≤ ((t+1:ℝ≥0):ℝ) by exact_mod_cast ht)
  have hupper := hnative.trans (mul_le_mul_of_nonneg_left hbudget' hL)
  change (totalWeight w C : ℝ) ≤ _
  nlinarith

/-- Sum exact component partitions, then the native seed-forest weight budget.
The additive pruning loss is retained as L+1 throughout this aggregation. -/
theorem boundary_native_residual_extremal_aggregate [Fintype V] [Fintype E]
    {G : Graph V E} {w : E → ℝ≥0} {H : Finset E} {q : ℕ}
    {T : Fin (q+1) → Finset E} (hb : SeedForestBudget G w H q T)
    (t : ℝ≥0) (ht : 2 ≤ t+1) (f r : ℕ) (hr : 0 < r) (es : List E) (hn : es.Nodup)
    (hsort : es.Pairwise (fun e d => w d ≤ w e))
    (hH : H ⊆ inputEdges G) (hinput : ∀ e ∈ es, e ∈ inputEdges G)
    (U : Finset E) (hUS : U ⊆ nativeGreedy G w t f H es \ H)
    (block : E → Finset E) (hblock : TracedBlockers G w t f H es block)
    (hcap : ∀ e ∈ U, (block e \ H).card ≤ r) :
    (∑ i, (totalWeight w (hostCandidates U T block i) : ℝ)) ≤
      8*(r:ℝ)*(extremalLightness (Fintype.card V) ((t+1:ℝ≥0):ℝ)+1)*(totalWeight w H : ℝ) := by
  classical
  let L := extremalLightness (Fintype.card V) ((t+1:ℝ≥0):ℝ)
  have hL : 0 ≤ L := corrected_extremalLightness_nonneg _ (by exact_mod_cast ht)
  have hc : 0 ≤ 4*(r:ℝ)*(L+1) := by positivity
  have hU : U ⊆ inputEdges G \ H := by
    intro e he
    exact mem_sdiff.mpr ⟨nativeGreedy_input_containment G w t f H es hH hinput
      (mem_sdiff.mp (hUS he)).1,(mem_sdiff.mp (hUS he)).2⟩
  have hi : ∀ i, (totalWeight w (hostCandidates U T block i) : ℝ) ≤
      4*(r:ℝ)*(L+1)*(totalWeight w (T i) : ℝ) := by
    intro i
    have heq : (∑ c, (totalWeight w (componentCandidates G (T i) (hostCandidates U T block i) c) : ℝ)) =
        (totalWeight w (hostCandidates U T block i) : ℝ) := by
      exact_mod_cast sum_component_candidate_weights hb U hU block i
    rw [← heq]
    calc
      _ ≤ ∑ c, 4*(r:ℝ)*(L+1)*(totalWeight w (componentForest G (T i) c) : ℝ) :=
        sum_le_sum (fun c _ => boundary_native_residual_component_bound hb t ht f r hr es hn hsort hH hinput U hUS block hblock hcap i c)
      _ = 4*(r:ℝ)*(L+1)*(∑ c, (totalWeight w (componentForest G (T i) c) : ℝ)) := by rw [mul_sum]
      _ ≤ 4*(r:ℝ)*(L+1)*(totalWeight w (T i) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast sum_component_forest_weights_le G w (T i)) hc
  have hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin (q+1)))) => hi i)
  rw [← mul_sum] at hsum
  have hbudget : (∑ i, (totalWeight w (T i) : ℝ)) ≤ 2*(totalWeight w H : ℝ) := by exact_mod_cast hb.weight_le
  have h := hsum.trans (mul_le_mul_of_nonneg_left hbudget hc)
  convert h using 1; ring

/-- Separate budgets: b controls lost hosts, h counts retained hosts, and
r controls residual sampling. No division by h or by seed weight occurs. -/
theorem boundary_native_residual_candidate_charge [Fintype V] [Fintype E]
    {G : Graph V E} {w : E → ℝ≥0} {H : Finset E} {q : ℕ}
    {T : Fin (q+1) → Finset E} (hb : SeedForestBudget G w H q T)
    (t : ℝ≥0) (ht : 2 ≤ t+1) (f b h r : ℕ) (hr : 0 < r)
    (hcount : 2*b+h ≤ q+1) (es : List E) (hn : es.Nodup)
    (hsort : es.Pairwise (fun e d => w d ≤ w e))
    (hH : H ⊆ inputEdges G) (hinput : ∀ e ∈ es, e ∈ inputEdges G)
    (U : Finset E) (hUS : U ⊆ nativeGreedy G w t f H es \ H)
    (block : E → Finset E) (hblock : TracedBlockers G w t f H es block)
    (hseedcap : ∀ e ∈ U, (block e ∩ H).card ≤ b)
    (hcap : ∀ e ∈ U, (block e \ H).card ≤ r) :
    (h:ℝ)*(totalWeight w U : ℝ) ≤
      8*(r:ℝ)*(extremalLightness (Fintype.card V) ((t+1:ℝ≥0):ℝ)+1)*(totalWeight w H : ℝ) := by
  have hm := native_seed_weight_multiplicity w U H T block b h hb.subset
    (by simpa using hcount) hseedcap hb.congestion
  exact hm.trans (boundary_native_residual_extremal_aggregate hb t ht f r hr es hn hsort hH hinput U hUS block hblock hcap)

end LightEFTSpanners.NativeWeighted

namespace LightEFTSpanners.NativeWeighted
open Finset LightSpanners
open scoped NNReal
variable {V E : Type*} [Fintype V] [Fintype E]
attribute [local instance] Classical.propDecidable
theorem boundary_native_heavy_light_candidate_bound {G : Graph V E} {w : E → ℝ≥0}
    {H : Finset E} {f : ℕ} {T : Fin (2*f+1) → Finset E}
    (hb : SeedForestBudget G w H (2*f) T) (t : ℝ≥0) (ht : 2 ≤ t+1)
    (hf : 0 < f) (r : ℕ) (hr : 0 < r) (hrf : r ≤ f) (hfr : f ≤ r*(2*r+1))
    (es : List E) (hn : es.Nodup) (hsort : es.Pairwise (fun e d => w d ≤ w e))
    (hH : H ⊆ inputEdges G) (hinput : ∀ e ∈ es, e ∈ inputEdges G) :
    (totalWeight w (nativeGreedy G w t f H es \ H) : ℝ) ≤
      16*(r : ℝ)*(extremalLightness (Fintype.card V) ((t+1 : ℝ≥0) : ℝ)+1)*(totalWeight w H : ℝ) := by
  classical
  obtain ⟨block,hblock,_⟩ := exists_traced_blockers G w t f H es hsort
  let U := nativeGreedy G w t f H es \ H
  let heavy := U.filter fun e => (block e \ H).card ≤ r
  let light := U.filter fun e => ¬ (block e \ H).card ≤ r
  let L := extremalLightness (Fintype.card V) ((t+1 : ℝ≥0) : ℝ)
  have hc : ∀ e ∈ U, (block e).card ≤ f := fun e he => (hblock.sampling e he).1
  have hh := boundary_native_residual_candidate_charge hb t ht f f 1 r hr (by omega) es hn hsort hH hinput
    heavy (filter_subset _ _) block hblock
    (fun e he => (card_le_card inter_subset_left).trans (hc e (mem_filter.mp he).1))
    (fun e he => (mem_filter.mp he).2)
  have hl := boundary_native_residual_candidate_charge hb t ht f (f-r) (2*r+1) f hf (by omega) es hn hsort hH hinput
    light (filter_subset _ _) block hblock
    (fun e he => native_light_seed_cap (block e) H f r (hc e (mem_filter.mp he).1) (mem_filter.mp he).2)
    (fun e he => (card_le_card sdiff_subset).trans (hc e (mem_filter.mp he).1))
  simp only [Nat.cast_one,one_mul] at hh
  change (totalWeight w heavy : ℝ) ≤ 8*(r : ℝ)*(L+1)*(totalWeight w H : ℝ) at hh
  change ((2*r+1 : ℕ) : ℝ)*(totalWeight w light : ℝ) ≤ 8*(f : ℝ)*(L+1)*(totalWeight w H : ℝ) at hl
  have hL : 0 ≤ L := corrected_extremalLightness_nonneg _ (by exact_mod_cast ht)
  have hfrR : (f : ℝ) ≤ (r : ℝ)*(2*(r : ℝ)+1) := by exact_mod_cast hfr
  have hscale : 0 ≤ 8*(L+1)*(totalWeight w H : ℝ) := by positivity
  have hfscale := mul_le_mul_of_nonneg_right hfrR hscale
  have hlb : (totalWeight w light : ℝ) ≤ 8*(r : ℝ)*(L+1)*(totalWeight w H : ℝ) := by
    push_cast at hl
    have hden : 0 < 2*(r : ℝ)+1 := by positivity
    nlinarith
  have hsum : (totalWeight w heavy : ℝ)+(totalWeight w light : ℝ) = (totalWeight w U : ℝ) := by
    exact_mod_cast native_heavy_light_weight_partition w U H block r
  change (totalWeight w U : ℝ) ≤ _
  nlinarith


end LightEFTSpanners.NativeWeighted
