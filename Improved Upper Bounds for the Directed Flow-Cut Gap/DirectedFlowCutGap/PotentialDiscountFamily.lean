import DirectedFlowCutGap.PotentialDiscountPaths

/-! The path certificates can be checked using only arc inequalities
and constraints on the original threshold pairs. The same discounted
weights are used for every demand. -/
namespace DirectedFlowCutGap.PotentialDiscountFamily

noncomputable section
open scoped NNReal BigOperators
open VertexDiscountPaths (discount floorAt bounds)
open VertexDiscountFamily (Family)
open PotentialDiscountPaths (Arc adjusted preserve path_allowance)
open ExactFlowCutGap (edge_uniform_of_floored_reweighting)

variable {n : ℕ}

theorem bounds_at (pos : 0 < n) (w D : Arc n → ℝ≥0) (e : Arc n) (large : floorAt n ≤ D e) :
    adjusted w D e ≤ 2*w e ∧ (0 < adjusted w D e → floorAt n ≤ adjusted w D e) :=
  bounds pos w (fun _ => D e) 0 (fun _ => by simpa only [discount,Pi.zero_apply,add_zero]) e

theorem family_on_paths (pos : 0 < n) (G : Digraph (Fin n)) (w D : Arc n → ℝ≥0)
    (large : ∀ e, floorAt n ≤ D e)
    (valid : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ p : SimplePath G s t, p.edgeWeight D ≤ 1)
    (mass : totalEdgeWeight G (adjusted w D) ≤ totalEdgeWeight G w) : Family G w := by
  obtain ⟨T,cap,positive,X,validX,freq⟩ := edge_uniform_of_floored_reweighting pos G w
    (adjusted w D) 2 mass (preserve G w D valid)
    (fun e _ => (bounds_at pos w D e (large e)).2) (fun e => (bounds_at pos w D e (large e)).1)
  refine ⟨T,cap,positive,X,validX,fun e => (freq e).trans_eq ?_⟩
  push_cast
  ring

theorem family (pos : 0 < n) (G : Digraph (Fin n)) (w D : Arc n → ℝ≥0)
    (large : ∀ e, floorAt n ≤ D e)
    (u v h : Fin n → Fin n → ℝ≥0)
    (localBound : ∀ s, ∀ e ∈ graphEdges G, D e + h s e.2 ≤ discount (u s) (v s) e + h s e.1)
    (endpoints : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      (∑ i, u s i) + (∑ i, v s i) + h s s ≤ 1+h s t)
    (mass : totalEdgeWeight G (adjusted w D) ≤ totalEdgeWeight G w) : Family G w := by
  apply family_on_paths pos G w D large _ mass
  intro s t demand p
  exact path_allowance p (u s) (v s) (h s) D (localBound s) (endpoints s t demand)

def shift (n : ℕ) (h : Fin n → ℝ≥0) (e : Arc n) :=
  max (floorAt n) ((n : ℝ≥0)⁻¹ + h e.1 - h e.2)

theorem shift_family (pos : 0 < n) (G : Digraph (Fin n)) (w : Arc n → ℝ≥0)
    (h : Fin n → ℝ≥0)
    (step : ∀ e ∈ graphEdges G, floorAt n + h e.2 ≤ (n : ℝ≥0)⁻¹ + h e.1)
    (order : ∀ s t, (s,t) ∈ edgeThresholdDemands G w → h s ≤ h t)
    (mass : totalEdgeWeight G (adjusted w (shift n h)) ≤ totalEdgeWeight G w) :
    Family G w := by
  refine family pos G w (shift n h) (fun _ => le_max_left ..)
    (fun _ _ => (n : ℝ≥0)⁻¹) (fun _ _ => 0) (fun _ => h) ?_ ?_ mass
  · intro s e he
    have fit := step e he
    have nonneg : h e.2 ≤ (n : ℝ≥0)⁻¹ + h e.1 := (le_add_of_nonneg_left bot_le).trans fit
    simp only [discount,add_zero,shift,max_eq_right ((le_tsub_iff_right nonneg).mpr fit),
      tsub_add_cancel_of_le nonneg,le_refl]
  · intro s t he
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero,
      add_zero,mul_inv_cancel₀ (by exact_mod_cast pos.ne' : (n : ℝ≥0) ≠ 0)]
    exact add_le_add le_rfl (order s t he)

end
end DirectedFlowCutGap.PotentialDiscountFamily
