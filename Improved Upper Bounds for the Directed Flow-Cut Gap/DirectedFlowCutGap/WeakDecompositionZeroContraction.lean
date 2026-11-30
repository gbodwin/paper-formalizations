import DirectedFlowCutGap.EdgeZeroContraction
import DirectedFlowCutGap.WeakDecompositionPositiveArcCount
import DirectedFlowCutGap.WeakDecompositionWeightBudget

/-! The original exact factor also bounds an edge family on the contracted
graph. Every bundle is pulled back to its actual original arcs. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

noncomputable section
open scoped BigOperators NNReal
open WeakDecomposition
open EdgeZeroContraction (Partition)
attribute [local instance] Classical.propDecidable

private theorem pullback_marginal {n T : ℕ} {G : Digraph (Fin n)} {w : Fin n × Fin n → ℝ≥0}
    (P : Partition G w) (α : ℝ) (nonneg : 0≤α) (Y : Fin T → Finset (Fin n × Fin n))
    (marginal : ∀ e, ((Finset.univ.filter fun i => e∈Y i).card : ℝ)/(T : ℝ)≤8*α*(P.weight e : ℝ))
    (e : Fin n × Fin n) :
    ((Finset.univ.filter fun i => e∈P.pullback (Y i)).card : ℝ)/(T : ℝ)≤8*α*(w e : ℝ) := by
  by_cases arc : G.Adj e.1 e.2
  · have same : (Finset.univ.filter fun i => e∈P.pullback (Y i))=
        (Finset.univ.filter fun i => P.project e∈Y i) := by
      apply Finset.filter_congr
      intro i _
      rw [P.mem_pullback]
      exact and_iff_right arc
    rw [same]
    exact (marginal _).trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (P.weight_le_of_arc e arc))
      (mul_nonneg (by norm_num) nonneg))
  · have empty : (Finset.univ.filter fun i => e∈P.pullback (Y i))=∅ := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,P.mem_pullback,arc,false_and,Finset.notMem_empty]
    rw [empty,Finset.card_empty,Nat.cast_zero,zero_div]
    exact mul_nonneg (mul_nonneg (by norm_num) nonneg) (w e).coe_nonneg

theorem edge_uniform_of_zero_contraction {n k : ℕ} (hn : 0<n) (hk : 0<k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (P : Partition G w)
    (arcs : (positiveArcs P.graph P.weight).card≤k) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0<T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e∈X i).card : ℝ)/(T : ℝ)≤8*α*(w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let α : ℝ := efg n W
  let T := smallMassHorizon n k W α
  have nonneg : 0≤α := Nat.cast_nonneg _
  by_cases positive : 0<α
  · let d := (4*α*(k : ℝ))⁻¹
    have d_nonneg : 0≤d := by unfold d; positivity
    have light : α * smallEdgeMass P.graph P.weight d≤1/4 := by
      calc
        _≤α*(((positiveArcs P.graph P.weight).card : ℝ)*d) :=
          mul_le_mul_of_nonneg_left (smallEdgeMass_le_positive_arc_count P.graph P.weight d d_nonneg) nonneg
        _≤α*((k : ℝ)*d) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast arcs) d_nonneg) nonneg
        _=_ := by unfold d; field_simp
    have oracle : HasEdgeRoundingFactor P.graph P.weight α :=
      efg_round_atMost hn P.graph P.weight P.total_le
    obtain ⟨Y,valid,marginal⟩ := edge_family_of_small_mass P.graph P.weight α k (Fintype.card_fin n)
      hn hk positive oracle light
    let t := smallMassHorizon n k (totalEdgeWeight P.graph P.weight) α
    refine ⟨t,smallMassHorizon_mono hn nonneg P.total_le,Nat.zero_lt_succ _,
      fun i => P.pullback (Y i),?_,pullback_marginal P α nonneg Y marginal⟩
    intro i
    exact ⟨P.pullback_subset _,P.pullback_cut _ (valid i).2⟩
  · have zero : α=0 := le_antisymm (le_of_not_gt positive) nonneg
    obtain ⟨Y,valid,charge⟩ := (efg_bound n W G w rfl).real_cost_round (fun _ => 1) (fun _ => zero_le_one)
    change (∑ e ∈ Y,(1 : ℝ)) ≤ α * mwPotential (fun e => (actualEdgeWeight G w e : ℝ))
      (fun _ => 1) at charge
    have card : (Y.card : ℝ) ≤ 0 := by
      simpa only [zero,zero_mul,Finset.sum_const,nsmul_eq_mul,mul_one] using charge
    have empty : Y=∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (by exact_mod_cast card))
    subst Y
    refine ⟨1,(Nat.zero_lt_succ _ : 0<T),Nat.zero_lt_one,fun _ => ∅,fun _ => valid,?_⟩
    intro e
    simp
    positivity

/-- The number of positive arcs between canonical zero-length classes
determines the horizon, while the factor is evaluated at the original total. -/
theorem edge_uniform_at_original_zero_class_count {n : ℕ} (hn : 0<n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let P := EdgeZeroContraction.canonical G w
    let k := max 1 (positiveArcs P.graph P.weight).card
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0<T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e∈X i).card : ℝ)/(T : ℝ)≤8*α*(w e : ℝ) := by
  let P := EdgeZeroContraction.canonical G w
  exact edge_uniform_of_zero_contraction hn (Nat.zero_lt_one.trans_le (le_max_left _ _))
    G w P (le_max_right _ _)

private theorem contracted_positive_arc_count {n : ℕ} {G : Digraph (Fin n)} {w : Fin n × Fin n → ℝ≥0}
    (P : Partition G w) :
    (positiveArcs P.graph P.weight).card ≤ (Finset.univ.image P.representative).card^2 := by
  let labels := Finset.univ.image P.representative
  have subset : positiveArcs P.graph P.weight ⊆ labels ×ˢ labels := by
    rintro ⟨s,t⟩ present
    have arc := (mem_graphEdges P.graph (s,t)).mp (Finset.mem_filter.mp present).1
    obtain ⟨⟨a,b⟩,_,projected,_⟩ := P.exists_minimum arc
    have left : P.representative a=s := congrArg Prod.fst projected
    have right : P.representative b=t := congrArg Prod.snd projected
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨a,Finset.mem_univ _,left⟩,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,right⟩⟩
  simpa only [Finset.card_product,pow_two,labels] using Finset.card_le_card subset

/-- A vertex-count horizon follows when the square of the number of
zero-connected classes is at most the original vertex count. -/
theorem edge_uniform_of_few_zero_classes {n : ℕ} (hn : 0<n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (few : (Finset.univ.image (EdgeZeroContraction.canonical G w).representative).card^2≤n) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n n W α, 0<T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e∈X i).card : ℝ)/(T : ℝ)≤8*α*(w e : ℝ) := by
  let P := EdgeZeroContraction.canonical G w
  exact edge_uniform_of_zero_contraction hn hn G w P ((contracted_positive_arc_count P).trans few)

end
end DirectedFlowCutGap.ExactFlowCutGap
