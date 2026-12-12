import DirectedFlowCutGap.ShortUniformMarginal

/-! The dimension of a uniform family need only count edges whose
target marginal is strictly below one. -/
namespace DirectedFlowCutGap.ShortUniformConstrainedMarginal

open scoped NNReal ENNReal
open ShortUniformMarginal (compact_law positiveNonloopArcs)
open ExactFlowCutGap (efg)

noncomputable section

def constrainedArcsAt {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (factor : ℝ) : Finset (Fin n × Fin n) := by
  classical
  exact (positiveNonloopArcs G w).filter fun e => 2*factor*(w e : ℝ) < 1

def constrainedArcs {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    Finset (Fin n × Fin n) := by
  classical
  exact (positiveNonloopArcs G w).filter fun e =>
    2*(efg n (totalEdgeWeight G w) : ℝ)*(w e : ℝ) < 1

/-- The horizon counts positive nonloop arcs whose marginal bound can
restrict a probability. All output cuts still meet the original demands. -/
theorem edge_uniform_at_constrained_arc_count {n : Nat}
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (α : ℝ)
    (valid : HasEdgeRoundingFactor G w α) :
    ∃ L : List (Finset (Fin n × Fin n)), 0 < L.length ∧ L.length ≤ (constrainedArcsAt G w α).card+1 ∧
      (∀ X ∈ L, X ⊆ positiveNonloopArcs G w ∧ IsIntegralEdgeCut G X (edgeThresholdDemands G w)) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤ 2*α*(w e : ℝ) := by
  classical
  let S := positiveNonloopArcs G w
  let C := constrainedArcsAt G w α
  let project (X : Finset (Fin n × Fin n)) : Finset C := Finset.univ.filter fun e : C => e.val ∈ X
  let validCut (X : Finset (Fin n × Fin n)) := X ⊆ S ∧ IsIntegralEdgeCut G X (edgeThresholdDemands G w)
  let good (Y : Finset C) := ∃ X, validCut X ∧ project X = Y
  obtain ⟨p,supported,law⟩ := WeakDecomposition.edge_law_of_exact_factor G w α valid
  have supportedWeight (X : Finset (Fin n × Fin n)) (support : X ∈ p.support)
      (e : Fin n × Fin n) (picked : e ∈ X) : 0 < w e := by
    have point : 0 < (p X).toReal := ENNReal.toReal_pos ((p.mem_support_iff X).mp support) (p.apply_ne_top X)
    have mono : p.toOuterMeasure {X} ≤ p.toOuterMeasure {Y | e ∈ Y} :=
      p.toOuterMeasure.mono (by simpa using picked)
    rw [p.toOuterMeasure_apply_singleton X] at mono
    have bounded : p.toOuterMeasure {Y | e ∈ Y} ≠ ∞ := by
      rw [p.toOuterMeasure_apply]
      exact p.tsum_coe_indicator_ne_top _
    have needed := point.trans_le ((ENNReal.toReal_mono bounded mono).trans (law e))
    by_contra! impossible
    rw [le_antisymm impossible bot_le] at needed
    simp at needed
  have projected (X : Finset (Fin n × Fin n)) (support : X ∈ p.support) : good (project X) := by
    obtain ⟨arcs,hit⟩ := supported X support
    have eq : project (X ∩ S) = project X := by
      ext i
      have present : i.val ∈ S := (Finset.mem_filter.mp i.property).1
      simp [project,Finset.mem_inter,present]
    refine ⟨X ∩ S,⟨Finset.inter_subset_right,?_⟩,eq⟩
    intro s t requested path
    obtain ⟨e,onPath,picked⟩ := hit s t requested path
    have inS : e ∈ S := Finset.mem_filter.mpr ⟨arcs picked,path.edge_ne onPath,supportedWeight X support e picked⟩
    exact ⟨e,onPath,Finset.mem_inter.mpr ⟨picked,inS⟩⟩
  obtain ⟨L,positive,short,admissible,marginal⟩ := compact_law p project good projected
  let lift (Y : Finset C) : Finset (Fin n × Fin n) := if y : good Y then y.choose else ∅
  have lift_spec {Y : Finset C} (found : good Y) : validCut (lift Y) ∧ project (lift Y) = Y := by
    exact (show lift Y = found.choose from dite_eq_left found).symm ▸ found.choose_spec
  refine ⟨L.map lift,by simpa using positive,?_,?_,?_⟩
  · simpa only [List.length_map,Fintype.card_coe] using short
  · intro X occurs
    obtain ⟨Y,member,rfl⟩ := List.mem_map.mp occurs
    exact (lift_spec (admissible Y member)).1
  · intro e
    rw [List.length_map]
    by_cases limited : e ∈ C
    · let index : C := ⟨e,limited⟩
      have membership (Y : Finset C) (member : Y ∈ L) : e ∈ lift Y ↔ index ∈ Y := by
        have same := (lift_spec (admissible Y member)).2
        calc
          e ∈ lift Y ↔ index ∈ project (lift Y) := by simp [project,index]
          _ ↔ index ∈ Y := by rw [same]
      have count : (L.map lift).countP (fun X => decide (e ∈ X)) = L.countP (fun Y => decide (index ∈ Y)) := by
        rw [List.countP_map]
        apply Nat.le_antisymm <;> apply List.countP_mono_left
        · intro Y member yes
          exact decide_eq_true ((membership Y member).mp (of_decide_eq_true yes))
        · intro Y member yes
          exact decide_eq_true ((membership Y member).mpr (of_decide_eq_true yes))
      have event : {X | index ∈ project X} = {X | e ∈ X} := by
        ext X
        simp [project,index]
      rw [count]
      have bounded := marginal index
      rw [event] at bounded
      exact bounded.trans ((mul_le_mul_of_nonneg_left (law e) (by norm_num)).trans_eq (by ring))
    · by_cases present : e ∈ S
      · have automatic : 1 ≤ 2*(α : ℝ)*(w e : ℝ) := by
          apply le_of_not_gt
          intro violates
          exact limited (Finset.mem_filter.mpr ⟨present,violates⟩)
        have numerator : ((L.map lift).countP (fun X => decide (e ∈ X)) : ℝ) ≤ (L.length : ℝ) := by
          exact_mod_cast (List.countP_le_length (l := L.map lift)).trans_eq (List.length_map ..)
        exact ((div_le_iff₀ (Nat.cast_pos.mpr positive)).mpr (by simpa only [one_mul] using numerator)).trans automatic
      · have zero : (L.map lift).countP (fun X => decide (e ∈ X)) = 0 := by
          apply List.countP_eq_zero.mpr
          intro X occurs picked
          obtain ⟨Y,member,rfl⟩ := List.mem_map.mp occurs
          exact present ((lift_spec (admissible Y member)).1.1 (of_decide_eq_true picked))
        rw [zero,Nat.cast_zero,zero_div]
        exact mul_nonneg (mul_nonneg (by norm_num) valid.nonneg) (by positivity)

theorem edge_uniform_at_original_constrained_arc_count {n : Nat}
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let W := totalEdgeWeight G w
    ∃ L : List (Finset (Fin n × Fin n)), 0 < L.length ∧ L.length ≤ (constrainedArcs G w).card+1 ∧
      (∀ X ∈ L, X ⊆ positiveNonloopArcs G w ∧ IsIntegralEdgeCut G X (edgeThresholdDemands G w)) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤ 2*(efg n W : ℝ)*(w e : ℝ) := by
  exact edge_uniform_at_constrained_arc_count G w _ (ExactFlowCutGap.efg_bound n _ G w rfl)

end
end DirectedFlowCutGap.ShortUniformConstrainedMarginal
