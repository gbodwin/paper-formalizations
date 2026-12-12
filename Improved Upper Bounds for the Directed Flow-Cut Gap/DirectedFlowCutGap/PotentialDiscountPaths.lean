import DirectedFlowCutGap.RationalVertexDiscount

/-! Potential differences let the discounts vary with arc direction.
Give each demand source a separate potential. Local inequalities
telescope on every path with the prescribed endpoints. -/
namespace DirectedFlowCutGap.PotentialDiscountPaths

noncomputable section
open scoped NNReal ENNReal BigOperators
open VertexDiscountPaths (path_le discount floorAt)
open ExactFlowCutGap (one_le_clamped_path)
variable {n : ℕ}

abbrev Arc (n : ℕ) := Fin n × Fin n

theorem telescope {G : Digraph (Fin n)} {s t : Fin n} (p : SimplePath G s t)
    (h : Fin n → ℝ≥0) :
    (∑ i : Fin p.edgeLength, h (p.edgeAt i).1) + h t =
      (∑ i : Fin p.edgeLength, h (p.edgeAt i).2) + h s := by
  let f (i : Fin (p.edgeLength+1)) := h (p.vertex i)
  have head := Fin.sum_univ_succ f
  have tail := Fin.sum_univ_castSucc f
  rw [show f 0 = h s by simp [f,p.source_eq],add_comm (h s)] at head
  rw [show f (Fin.last _) = h t by simp [f,p.target_eq]] at tail
  exact tail.symm.trans head

theorem path_allowance {G : Digraph (Fin n)} {s t : Fin n} (p : SimplePath G s t)
    (u v h : Fin n → ℝ≥0) (D : Arc n → ℝ≥0)
    (localBound : ∀ e ∈ graphEdges G, D e + h e.2 ≤ discount u v e + h e.1)
    (endpoints : (∑ i, u i) + (∑ i, v i) + h s ≤ 1+h t) :
    p.edgeWeight D ≤ 1 := by
  have summed : p.edgeWeight D + (∑ i : Fin p.edgeLength, h (p.edgeAt i).2) ≤
      p.edgeWeight (discount u v) + (∑ i : Fin p.edgeLength, h (p.edgeAt i).1) := by
    rw [p.edgeWeight_eq_sum,p.edgeWeight_eq_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => localBound _ ((mem_graphEdges G _).mpr (p.adjacent i))
  apply le_of_add_le_add_right (a := h t)
  apply le_of_add_le_add_right (a := ∑ i : Fin p.edgeLength, h (p.edgeAt i).2)
  calc
    _ = p.edgeWeight D + (∑ i : Fin p.edgeLength, h (p.edgeAt i).2) + h t := by ac_rfl
    _ ≤ p.edgeWeight (discount u v) + (∑ i : Fin p.edgeLength, h (p.edgeAt i).1) + h t :=
      add_le_add summed le_rfl
    _ = p.edgeWeight (discount u v) + h s + (∑ i : Fin p.edgeLength, h (p.edgeAt i).2) := by
      rw [add_assoc,telescope p h]
      ac_rfl
    _ ≤ _ := add_le_add ((add_le_add (path_le p u v) le_rfl).trans endpoints) le_rfl

def raw (w D : Arc n → ℝ≥0) (e : Arc n) :=
  VertexDiscountPaths.residual w (fun _ => D e) 0 e

def adjusted (w D : Arc n → ℝ≥0) (e : Arc n) := min 1 (raw w D e)

theorem preserve (G : Digraph (Fin n)) (w D : Arc n → ℝ≥0)
    (valid : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ p : SimplePath G s t, p.edgeWeight D ≤ 1) :
    edgeThresholdDemands G w ⊆ edgeThresholdDemands G (adjusted w D) := by
  rintro ⟨s,t⟩ h
  apply (coe_le_edgeDistance_iff G (adjusted w D) s t 1).mpr
  intro p
  apply one_le_clamped_path p (raw w D)
  have start := (coe_le_edgeDistance_iff G w s t 1).mp h p
  have line (e : Arc n) : 2*w e ≤ raw w D e + D e := by
    simpa only [raw,discount,Pi.zero_apply,add_zero] using
      VertexDiscountPaths.charge w (fun _ => D e) 0 e
  have sum : 2*p.edgeWeight w ≤ p.edgeWeight (raw w D)+p.edgeWeight D := by
    simpa only [SimplePath.edgeWeight,Finset.mul_sum,Finset.sum_add_distrib] using
      (Finset.sum_le_sum fun e (_ : e ∈ p.edges) => line e)
  have bound := (mul_le_mul_of_nonneg_left start (by norm_num : (0 : ℝ≥0) ≤ 2)).trans
    (sum.trans (add_le_add le_rfl (valid s t h p)))
  rw [mul_one,show (2 : ℝ≥0) = 1+1 by norm_num] at bound
  exact le_of_add_le_add_right bound

end
end DirectedFlowCutGap.PotentialDiscountPaths
