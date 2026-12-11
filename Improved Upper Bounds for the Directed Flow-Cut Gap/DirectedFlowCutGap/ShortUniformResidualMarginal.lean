import DirectedFlowCutGap.ShortUniformConstrainedMarginal

/-! Only arcs on original demand paths surviving the always-paid cut need
coordinates in the uniform family. -/
namespace DirectedFlowCutGap.ShortUniformResidualMarginal

open scoped NNReal ENNReal
open ShortUniformMarginal (compact_law positiveNonloopArcs)
open ShortUniformConstrainedMarginal (constrainedArcs)
open ExactFlowCutGap (efg edge_law)

noncomputable section

def paidArcs {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    Finset (Fin n × Fin n) := positiveNonloopArcs G w \ constrainedArcs G w

private def onResidualPath {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (e : Fin n × Fin n) : Prop :=
  ∃ (s t : Fin n) (p : SimplePath G s t),
    (s,t) ∈ edgeThresholdDemands G w ∧ Disjoint p.edges (paidArcs G w) ∧ e ∈ p.edges

def residualArcs {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    Finset (Fin n × Fin n) :=
  @Finset.filter _ (onResidualPath G w) (Classical.decPred _) (constrainedArcs G w)

theorem mem_residualArcs {n : Nat} {G : Digraph (Fin n)} {w : Fin n × Fin n → ℝ≥0}
    {e : Fin n × Fin n} : e ∈ residualArcs G w ↔ e ∈ constrainedArcs G w ∧
      ∃ (s t : Fin n) (p : SimplePath G s t),
        (s,t) ∈ edgeThresholdDemands G w ∧ Disjoint p.edges (paidArcs G w) ∧ e ∈ p.edges :=
  @Finset.mem_filter _ (onResidualPath G w) (Classical.decPred _) _ _

theorem residualArcs_subset {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    residualArcs G w ⊆ constrainedArcs G w := fun _ found => (mem_residualArcs.mp found).1

/-- The original-factor uniform horizon is at most one more than the
number of constrained arcs on surviving original demand paths. -/
theorem edge_uniform_at_original_residual_arc_count {n : Nat}
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let W := totalEdgeWeight G w
    ∃ L : List (Finset (Fin n × Fin n)), 0 < L.length ∧ L.length ≤ (residualArcs G w).card+1 ∧
      (∀ X ∈ L, paidArcs G w ⊆ X ∧ X ⊆ paidArcs G w ∪ residualArcs G w ∧
        X ⊆ positiveNonloopArcs G w ∧ IsIntegralEdgeCut G X (edgeThresholdDemands G w)) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤ 2*(efg n W : ℝ)*(w e : ℝ) := by
  classical
  let S := positiveNonloopArcs G w
  let C := constrainedArcs G w
  let P := paidArcs G w
  let R := residualArcs G w
  let embedding : R ↪ Fin n × Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  let project (X : Finset (Fin n × Fin n)) : Finset R := Finset.univ.filter fun e : R => e.val ∈ X
  let lift (Y : Finset R) : Finset (Fin n × Fin n) := P ∪ Y.map embedding
  have subset : R ⊆ C := residualArcs_subset G w
  have disjoint : Disjoint R P := Finset.disjoint_left.mpr fun e inR inP =>
    (Finset.mem_sdiff.mp inP).2 (subset inR)
  have posArc : C ⊆ S := Finset.filter_subset _ _
  have mapSubset (Y : Finset R) : Y.map embedding ⊆ R := by
    intro e found
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp found
    exact i.property
  have paidBound {e : Fin n × Fin n} (inPaid : e ∈ P) :
      1 ≤ 2*(efg n (totalEdgeWeight G w) : ℝ)*(w e : ℝ) := by
    apply le_of_not_gt
    intro bounded
    obtain ⟨inS,notConstrained⟩ := Finset.mem_sdiff.mp inPaid
    exact notConstrained (Finset.mem_filter.mpr ⟨inS,bounded⟩)
  obtain ⟨p,supported,marginals⟩ := edge_law G w
  have positiveWeight {X : Finset (Fin n × Fin n)} (support : X ∈ p.support)
      {e : Fin n × Fin n} (picked : e ∈ X) : 0 < w e := by
    have point : 0 < (p X).toReal := ENNReal.toReal_pos ((p.mem_support_iff X).mp support) (p.apply_ne_top X)
    have mono : p.toOuterMeasure {X} ≤ p.toOuterMeasure {Y | e ∈ Y} :=
      p.toOuterMeasure.mono (by simpa using picked)
    rw [p.toOuterMeasure_apply_singleton X] at mono
    have finite : p.toOuterMeasure {Y | e ∈ Y} ≠ ∞ := by
      rw [p.toOuterMeasure_apply]
      exact p.tsum_coe_indicator_ne_top _
    have bounded := point.trans_le ((ENNReal.toReal_mono finite mono).trans (marginals e))
    by_contra! zero
    rw [le_antisymm zero bot_le] at bounded
    simp at bounded
  have valid (X : Finset (Fin n × Fin n)) (support : X ∈ p.support) :
      IsIntegralEdgeCut G (lift (project X)) (edgeThresholdDemands G w) := by
    obtain ⟨arcs,hit⟩ := supported X support
    intro s t demand path
    by_cases avoids : Disjoint path.edges P
    · obtain ⟨e,onPath,inX⟩ := hit s t demand path
      have inS : e ∈ S := Finset.mem_filter.mpr ⟨arcs inX,path.edge_ne onPath,positiveWeight support inX⟩
      have inC : e ∈ C := by
        by_contra absent
        exact Finset.disjoint_left.mp avoids onPath (Finset.mem_sdiff.mpr ⟨inS,absent⟩)
      have inR : e ∈ R := mem_residualArcs.mpr ⟨inC,s,t,path,demand,avoids,onPath⟩
      have inProject : (⟨e,inR⟩ : R) ∈ project X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,inX⟩
      exact ⟨e,onPath,Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨e,inR⟩,inProject,rfl⟩)⟩
    · obtain ⟨e,onPath,inP⟩ := Finset.not_disjoint_iff.mp avoids
      exact ⟨e,onPath,Finset.mem_union_left _ inP⟩
  obtain ⟨L,positive,short,good,law⟩ := compact_law p project
    (fun Y => IsIntegralEdgeCut G (lift Y) (edgeThresholdDemands G w)) valid
  refine ⟨L.map lift,by simpa using positive,?_,?_,?_⟩
  · simpa only [List.length_map,Fintype.card_coe] using short
  · intro X occurs
    obtain ⟨Y,member,rfl⟩ := List.mem_map.mp occurs
    have within : lift Y ⊆ P ∪ R := Finset.union_subset_union (Finset.Subset.refl _) (mapSubset Y)
    have eligible : P ∪ R ⊆ S := Finset.union_subset (Finset.sdiff_subset) (subset.trans posArc)
    exact ⟨Finset.subset_union_left,within,within.trans eligible,good Y member⟩
  · intro e
    rw [List.length_map]
    by_cases inR : e ∈ R
    · let i : R := ⟨e,inR⟩
      have notPaid : e ∉ P := Finset.disjoint_left.mp disjoint inR
      have eventEq : {a | i ∈ project a} = {a | e ∈ a} := by
        ext X
        simp [project,i]
      have countEq : (L.map lift).countP (fun X => decide (e ∈ X)) =
          L.countP (fun X => decide (i ∈ X)) := by
        rw [List.countP_map]
        congr 1
        funext Y
        have same : e ∈ lift Y ↔ i ∈ Y := by
          simp only [lift,Finset.mem_union,notPaid,false_or]
          exact Finset.mem_map' embedding (a := i)
        simp only [Function.comp_apply,same]
      rw [countEq]
      have empirical := law i
      rw [eventEq] at empirical
      exact empirical.trans ((mul_le_mul_of_nonneg_left (marginals e) (by norm_num)).trans_eq (by ring))
    · by_cases inPaid : e ∈ P
      · have numerator : ((L.map lift).countP (fun X => decide (e ∈ X)) : ℝ) ≤ (L.length : ℝ) := by
          exact_mod_cast (List.countP_le_length (l := L.map lift)).trans_eq (List.length_map ..)
        exact ((div_le_iff₀ (Nat.cast_pos.mpr positive)).mpr (by simpa only [one_mul] using numerator)).trans
          (paidBound inPaid)
      · have never (Y : Finset R) : e ∉ lift Y := fun found => by
          rcases Finset.mem_union.mp found with inP | mapped
          · exact inPaid inP
          · exact inR (mapSubset Y mapped)
        simp only [List.countP_map,Function.comp_def,never,decide_false,List.countP_false,
          Function.const_apply,Nat.cast_zero,zero_div]
        positivity

/-- The residual coordinates vanish exactly when the always-paid cut alone
meets every original demand. -/
theorem residualArcs_eq_empty_iff {n : Nat}
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    residualArcs G w = ∅ ↔ IsIntegralEdgeCut G (paidArcs G w) (edgeThresholdDemands G w) := by
  classical
  constructor
  · intro empty
    obtain ⟨L,positive,_,supported,_⟩ := edge_uniform_at_original_residual_arc_count G w
    cases L with
    | nil => simp at positive
    | cons X tail =>
      obtain ⟨includes,within,_,valid⟩ := supported X (by simp)
      have same : X = paidArcs G w := Finset.Subset.antisymm (by simpa only [empty,Finset.union_empty] using within) includes
      exact same ▸ valid
  · intro valid
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e found
    obtain ⟨_,s,t,path,demand,avoids,_⟩ := mem_residualArcs.mp found
    obtain ⟨picked,onPath,paid⟩ := valid s t demand path
    exact Finset.disjoint_left.mp avoids onPath paid

end
end DirectedFlowCutGap.ShortUniformResidualMarginal
