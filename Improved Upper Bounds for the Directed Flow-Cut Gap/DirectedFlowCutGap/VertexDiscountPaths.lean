import DirectedFlowCutGap.WeakDecompositionWeightBudget

/-! A simple path spends an outgoing allowance and an incoming
allowance at each vertex at most once each. Deduct both from doubled
edge weights, preserving positive floors and original threshold demands. -/
namespace DirectedFlowCutGap.VertexDiscountPaths

noncomputable section
open scoped BigOperators NNReal ENNReal
open ExactFlowCutGap (one_le_clamped_path)
variable {n : ℕ}

def discount (u v : Fin n → ℝ≥0) (e : Fin n × Fin n) := u e.1 + v e.2

theorem path_le {G : Digraph (Fin n)} {s t : Fin n} (p : SimplePath G s t)
    (u v : Fin n → ℝ≥0) :
    p.edgeWeight (discount u v) ≤ (∑ i, u i) + ∑ i, v i := by
  let tail (i : Fin p.edgeLength) := (p.edgeAt i).1
  let head (i : Fin p.edgeLength) := (p.edgeAt i).2
  have left : Function.Injective tail := by
    intro i j h
    have sides : i.castSucc=j.castSucc := p.injective h
    exact Fin.ext (congrArg (fun k : Fin (p.edgeLength+1) => k.val) sides)
  have right : Function.Injective head := by
    intro i j h
    have sides : i.succ=j.succ := p.injective h
    exact Fin.succ_injective _ sides
  have bound (x : Fin n → ℝ≥0) (f : Fin p.edgeLength → Fin n) (inj : Function.Injective f) :
      (∑ i, x (f i)) ≤ ∑ j, x j := by
    rw [← Finset.sum_image (f:=x) (g:=f) (fun _ _ _ _ h => inj h)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [p.edgeWeight_eq_sum]
  simp only [discount,Finset.sum_add_distrib]
  exact add_le_add (bound u tail left) (bound v head right)

def floorAt (n : ℕ) : ℝ≥0 := (2*(n : ℝ≥0))⁻¹

def residual (w : Fin n × Fin n → ℝ≥0) (u v : Fin n → ℝ≥0) (e : Fin n × Fin n) : ℝ≥0 :=
  if 2*w e ≤ discount u v e then 0
  else max (floorAt n) (2*w e - discount u v e)

def adjusted (w : Fin n × Fin n → ℝ≥0) (u v : Fin n → ℝ≥0) (e : Fin n × Fin n) : ℝ≥0 :=
  min 1 (residual w u v e)

theorem charge (w : Fin n × Fin n → ℝ≥0) (u v : Fin n → ℝ≥0) (e : Fin n × Fin n) :
    2*w e ≤ residual w u v e + discount u v e := by
  unfold residual
  split
  · simpa only [zero_add]
  · exact tsub_le_iff_right.mp (le_max_right _ _)

theorem floor_le_one (pos : 0 < n) : floorAt n ≤ 1 := by
  have one : (1 : ℝ≥0) ≤ n := by exact_mod_cast pos
  exact inv_le_one_of_one_le₀ (one.trans (le_mul_of_one_le_left bot_le (by norm_num)))

theorem bounds (pos : 0 < n) (w : Fin n × Fin n → ℝ≥0) (u v : Fin n → ℝ≥0)
    (pay : ∀ e, floorAt n ≤ discount u v e) (e : Fin n × Fin n) :
    adjusted w u v e ≤ 2*w e ∧ (0 < adjusted w u v e → floorAt n ≤ adjusted w u v e) := by
  unfold adjusted residual
  split
  · simp
  · rename_i above
    constructor
    · exact (min_le_right _ _).trans (max_le ((pay e).trans (le_of_not_ge above))
        (tsub_le_self))
    · exact fun _ => le_min (floor_le_one pos) (le_max_left _ _)

theorem preserve (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (u v : Fin n → ℝ≥0)
    (budget : (∑ i, u i) + ∑ i, v i ≤ 1) :
    edgeThresholdDemands G w ⊆ edgeThresholdDemands G (adjusted w u v) := by
  rintro ⟨s,t⟩ h
  apply (coe_le_edgeDistance_iff G (adjusted w u v) s t 1).mpr
  intro p
  apply one_le_clamped_path p (residual w u v)
  have start := (coe_le_edgeDistance_iff G w s t 1).mp h p
  have line : 2*p.edgeWeight w ≤ p.edgeWeight (residual w u v) + p.edgeWeight (discount u v) := by
    simpa only [SimplePath.edgeWeight,Finset.mul_sum,Finset.sum_add_distrib] using
      (Finset.sum_le_sum fun e (_ : e ∈ p.edges) => charge w u v e)
  have paid : (1 : ℝ≥0)+1 ≤ p.edgeWeight (residual w u v)+1 := by
    calc
      _ = 2*1 := by norm_num
      _ ≤ 2*p.edgeWeight w := mul_le_mul_of_nonneg_left start bot_le
      _ ≤ _ := line.trans (add_le_add le_rfl ((path_le p u v).trans budget))
  exact le_of_add_le_add_right paid

end
end DirectedFlowCutGap.VertexDiscountPaths
