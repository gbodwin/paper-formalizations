import DirectedFlowCutGap.VertexDiscountFamily

/-! A band of arcs strictly above the old deletion cutoff can now
compensate for the excess of the heaviest arcs. -/
namespace DirectedFlowCutGap.VertexDiscountBalance

noncomputable section
open scoped NNReal BigOperators
open VertexDiscountPaths (floorAt)
open VertexDiscountFamily (uniform uniform_eq Family flat_family)

variable {n : ℕ}

def excess (w : Fin n × Fin n → ℝ≥0) (e : Fin n × Fin n) : ℝ≥0 :=
  w e - (n : ℝ≥0)⁻¹

def band (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (d : ℝ≥0) :=
  (graphEdges G).filter fun e => floorAt n + d ≤ w e ∧ w e + d ≤ (n : ℝ≥0)⁻¹

theorem increase (w : Fin n × Fin n → ℝ≥0) (e : Fin n × Fin n) :
    uniform w e ≤ w e + excess w e := by
  rw [uniform_eq]
  split
  · exact bot_le
  · rename_i above
    refine (min_le_right ..).trans (max_le ((le_of_not_ge above).trans
      (le_add_of_nonneg_right bot_le)) ?_)
    rw [tsub_le_iff_right,add_assoc,two_mul]
    exact add_le_add le_rfl (tsub_le_iff_right.mp le_rfl)

theorem decrease (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (d : ℝ≥0) {e : Fin n × Fin n} (member : e ∈ band G w d) :
    uniform w e + d ≤ w e := by
  obtain ⟨lower,upper⟩ := (Finset.mem_filter.mp member).2
  rw [uniform_eq]
  split
  · exact (add_le_add bot_le le_rfl).trans lower
  · have room : d ≤ w e := (le_add_of_nonneg_left bot_le).trans lower
    rw [← le_tsub_iff_right room]
    refine (min_le_right ..).trans (max_le ((le_tsub_iff_right room).mpr lower) ?_)
    rw [tsub_le_iff_right,two_mul]
    calc
      _ = (w e - d) + (w e+d) := by
        rw [add_comm (w e) d,← add_assoc,tsub_add_cancel_of_le room]
      _ ≤ _ := add_le_add le_rfl upper

theorem balance (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (d : ℝ≥0) :
    totalEdgeWeight G (uniform w) + ((band G w d).card : ℝ≥0)*d ≤
      totalEdgeWeight G w + totalEdgeWeight G (excess w) := by
  classical
  have eq : ((band G w d).card : ℝ≥0)*d =
      ∑ e ∈ graphEdges G, if e ∈ band G w d then d else 0 := by
    rw [← Finset.sum_filter]
    have inter : ((graphEdges G).filter fun e => e ∈ band G w d) = band G w d := by
      ext e
      simp only [Finset.mem_filter]
      exact and_iff_right_of_imp fun h => (Finset.mem_filter.mp h).1
    rw [inter,Finset.sum_const,nsmul_eq_mul]
  rw [eq,totalEdgeWeight,totalEdgeWeight,totalEdgeWeight,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  split
  · rename_i h
    exact (decrease G w d h).trans (le_add_of_nonneg_right bot_le)
  · rw [add_zero]
    exact increase w e

theorem family_of_band (pos : 0 < n) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (d : ℝ≥0) (enough : totalEdgeWeight G (excess w) ≤ ((band G w d).card : ℝ≥0)*d) :
    Family G w := by
  apply flat_family pos
  exact le_of_add_le_add_right ((balance G w d).trans (add_le_add le_rfl enough))

end
end DirectedFlowCutGap.VertexDiscountBalance
