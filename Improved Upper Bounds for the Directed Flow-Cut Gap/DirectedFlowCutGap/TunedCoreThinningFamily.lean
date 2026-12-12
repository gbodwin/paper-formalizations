import DirectedFlowCutGap.TunedThinningFamily

/-! A small set carrying half the reweighted mass suffices for the
price-dependent deletion, even if the positive support is much larger. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal

private theorem core_quota {a m W U S C : ℝ} (aOne : 1 ≤ a) (mOne : 1 ≤ m)
    (wOne : 1 ≤ W) (original : W ≤ U) (half : U ≤ 2*S) (count : 0 ≤ C)
    (rise : U ≤ (1+(a*m)⁻¹)*W) (density : 4*C+3*a*W ≤ a^2*m*W) :
    (U-W)*(4*C+2*(4*a)*S) ≤ (4*a)*S^2 := by
  have aPos : 0 < a := by linarith
  have kPos : 0 < a*m := mul_pos aPos (by linarith)
  have uPos : 0 < U := by linarith
  have sPos : 0 < S := by linarith
  have one : 1 ≤ a*m := one_le_mul_of_one_le_of_one_le aOne mOne
  have ratio : (1+(a*m)⁻¹)*W = (W*(a*m+1))/(a*m) := by field_simp
  have relative : U-W ≤ U/(a*m+1) := by
    have shift := (le_div_iff₀ kPos).mp (ratio ▸ rise)
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith only [shift])
  have increase : 0 ≤ a^2*m-3*a := by
    by_contra! negative
    have impossible := mul_neg_of_neg_of_pos negative (show 0 < W by linarith)
    nlinarith only [impossible,density,count]
  have shifted := mul_nonneg increase (sub_nonneg.mpr original)
  have scale : 16*C+4*(4*a)*U ≤ (4*a)*U*(a*m+1) := by
    nlinarith only [density,shifted]
  have massSq := mul_le_mul half half uPos.le (by positivity : 0 ≤ 2*S)
  have countPart := mul_le_mul_of_nonneg_left massSq (show 0 ≤ 4*C by positivity)
  have weightPart := mul_le_mul_of_nonneg_left half (show 0 ≤ 2*(4*a)*S*U by positivity)
  have normalized : U^2*(4*C+2*(4*a)*S) ≤ S^2*(16*C+4*(4*a)*U) := by
    nlinarith only [countPart,weightPart]
  have scaled := normalized.trans (mul_le_mul_of_nonneg_left scale (sq_nonneg S))
  have cancel : U*(4*C+2*(4*a)*S) ≤ (4*a)*S^2*(a*m+1) := by
    apply (mul_le_mul_iff_left₀ uPos).mp
    convert scaled using 1 <;> ring
  calc
    _ ≤ (U/(a*m+1))*(4*C+2*(4*a)*S) :=
      mul_le_mul_of_nonneg_right relative (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity)).mpr cancel

theorem edge_uniform_of_core_thinning {n multiplier : Nat} {W : ℝ≥0} {arcCap : ℝ}
    (vertices : 2 ≤ n) (positive : 0 < multiplier) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (totalOne : 1 ≤ W) (weightBound : totalEdgeWeight G w ≤ W)
    (core : Finset (Fin n × Fin n)) (actual : core ⊆ graphEdges G)
    (count : (core.card : ℝ) ≤ arcCap)
    (half : let q := budgetReweight (efg n W*multiplier) w
      (totalEdgeWeight G q : ℝ) ≤ 2*∑ e ∈ core, (q e : ℝ))
    (density : let a : ℝ := efg n W
      4*arcCap+3*a*(W : ℝ) ≤ a^2*(multiplier : ℝ)*(W : ℝ)) :
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        72 * (efg n W : ℝ) * (w e : ℝ) := by
  classical
  let a := efg n W
  let k := a*multiplier
  let q := budgetReweight k w
  let U := totalEdgeWeight G q
  let S := ∑ e ∈ core, (q e : ℝ)
  have nPos : 0 < n := by omega
  have active : 0 < a := efg_pos_of_big_budget vertices totalOne
  have aOne : (1 : ℝ) ≤ a := by exact_mod_cast active
  have mOne : (1 : ℝ) ≤ multiplier := by exact_mod_cast positive
  have aLe : a ≤ n := (efg_le_path_length n W).trans (Nat.sub_le ..)
  have oracle : HasEdgeRoundingFactor G q ((9*a : Nat) : ℝ) := by
    by_cases small : U ≤ W
    · apply WeakDecomposition.edge_factor_mono (efg_round_atMost nPos G q small)
      exact_mod_cast (show a ≤ 9*a by omega)
    · have Wle : (W : ℝ) ≤ (U : ℝ) := NNReal.coe_le_coe.mpr (le_of_not_ge small)
      have wt : U ≤ budgetScale k * W :=
        (budgetReweight_total k G w).trans (mul_le_mul_of_nonneg_left weightBound bot_le)
      have rise : (U : ℝ) ≤ (1+((a : ℝ)*(multiplier : ℝ))⁻¹)*(W : ℝ) := by
        have kn : ((k : ℕ) : ℝ) ≠ 0 := by unfold k; positivity
        have scale : (budgetScale k : ℝ) = 1+((a : ℝ)*(multiplier : ℝ))⁻¹ := by
          have castK : ((k : ℝ≥0) : ℝ) = (a : ℝ)*(multiplier : ℝ) := by simp [k]
          simp only [budgetScale,NNReal.coe_div,NNReal.coe_add,NNReal.coe_one,castK]
          field_simp
        have wtReal := NNReal.coe_le_coe.mpr wt
        rw [NNReal.coe_mul,scale] at wtReal
        exact wtReal
      have wOne : (1 : ℝ) ≤ W := by exact_mod_cast totalOne
      have sHalf : (U : ℝ) ≤ 2*S := half
      have smallCore : (0 : ℝ) ≤ arcCap := (Nat.cast_nonneg core.card).trans count
      have quota := core_quota aOne mOne wOne Wle sHalf smallCore rise density
      have tPos : 0 ≤ S := by linarith only [sHalf,Wle,wOne]
      have gain := mul_nonneg (sub_nonneg.mpr aOne) tPos
      have enough : 2 ≤ (4*(a : ℝ))*S := by nlinarith only [gain,sHalf,Wle,wOne]
      have found := graph_rounding_of_core_thinning nPos G q W
        (rate := 4*(a : ℝ)) (by positivity) core actual count enough quota
      convert found using 1
      push_cast
      ring
  obtain ⟨X,valid,marginal⟩ := edge_uniform_of_certified_factor_scale_atMost nPos positive active aLe
    (by omega : a ≤ 9*a) G w weightBound oracle
  refine ⟨X,valid,fun e => (marginal e).trans ?_⟩
  push_cast
  change 8*(9*(a : ℝ))*(w e : ℝ) ≤ 72*(a : ℝ)*(w e : ℝ)
  nlinarith


/-- The number of arcs in the supplied core controls the horizon. -/
noncomputable def coreThinningMultiplier (n : Nat) (W : ℝ≥0) (count : Nat) : Nat :=
  let a : ℝ := efg n W
  3+⌈4*(count : ℝ)/(a^2*(W : ℝ))⌉₊

theorem coreThinningMultiplier_bounds (n : Nat) (W : ℝ≥0) (count : Nat) :
    let a : ℝ := efg n W
    3 ≤ coreThinningMultiplier n W count ∧
      (coreThinningMultiplier n W count : ℝ) ≤ 4+4*(count : ℝ)/(a^2*(W : ℝ)) := by
  dsimp only
  dsimp only [coreThinningMultiplier]
  constructor
  · exact Nat.le_add_right _ _
  · push_cast
    have ceil := Nat.ceil_lt_add_one
      (show 0 ≤ 4*(count : ℝ)/((efg n W : ℝ)^2*(W : ℝ)) by positivity)
    linarith

private theorem coreThinningMultiplier_covers {n : Nat} (vertices : 2 ≤ n) (W : ℝ≥0)
    (totalOne : 1 ≤ W) (count : Nat) :
    let a : ℝ := efg n W
    4*(count : ℝ)+3*a*(W : ℝ) ≤ a^2*(coreThinningMultiplier n W count : ℝ)*(W : ℝ) := by
  dsimp only [coreThinningMultiplier]
  let a : ℝ := efg n W
  have aOne : 1 ≤ a := by
    have aNat : 1 ≤ efg n W := efg_pos_of_big_budget vertices totalOne
    change (1 : ℝ) ≤ (efg n W : ℝ)
    exact_mod_cast aNat
  have wPos : 0 < (W : ℝ) := by exact_mod_cast (zero_lt_one.trans_le totalOne)
  have massPos : 0 < a^2*(W : ℝ) := by positivity
  have ceiling := (div_le_iff₀ massPos).mp (Nat.le_ceil (4*(count : ℝ)/(a^2*(W : ℝ))))
  have base : a*(W : ℝ) ≤ a^2*(W : ℝ) := by
    have aNonneg : 0 ≤ a := by linarith
    have factor : a ≤ a^2 := by nlinarith only [mul_nonneg aNonneg (sub_nonneg.mpr aOne)]
    exact mul_le_mul_of_nonneg_right factor wPos.le
  push_cast
  nlinarith only [ceiling,base]

/-- Original weights suffice to certify the mass condition when the
core arcs survive the cutoff at the core-dependent multiplier. -/
theorem edge_uniform_of_retained_core {n : Nat} {W : ℝ≥0} (vertices : 2 ≤ n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (totalOne : 1 ≤ W) (weightBound : totalEdgeWeight G w ≤ W)
    (core : Finset (Fin n × Fin n)) (actual : core ⊆ graphEdges G)
    (mass : W ≤ 2 * ∑ e ∈ core, w e)
    (retained : ∀ e ∈ core, ((n : ℝ≥0) * (((3*efg n W : Nat) : ℝ≥0)+1))⁻¹ < w e) :
    let m := coreThinningMultiplier n W core.card
    let T := factorScaledEdgeHorizon n m W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        72 * (efg n W : ℝ) * (w e : ℝ) := by
  let m := coreThinningMultiplier n W core.card
  let a := efg n W
  let k := a*m
  let q := budgetReweight k w
  have mThree : 3 ≤ m := (coreThinningMultiplier_bounds n W core.card).1
  have mPos : 0 < m := by omega
  have kBig : 3*a ≤ k := by
    rw [Nat.mul_comm 3 a]
    exact Nat.mul_le_mul_left a mThree
  have cutoff_le : ((n : ℝ≥0)*((k : ℝ≥0)+1))⁻¹ ≤
      ((n : ℝ≥0)*(((3*a : Nat) : ℝ≥0)+1))⁻¹ := by
    have nPos : (0 : ℝ≥0) < n := by exact_mod_cast (show 0 < n by omega)
    have wider : ((3*a : Nat) : ℝ≥0) ≤ (k : ℝ≥0) := by exact_mod_cast kBig
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (add_le_add_left wider 1) bot_le)
  have coreMass : ∑ e ∈ core, q e = budgetScale k * ∑ e ∈ core, w e := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e present
    have kept := cutoff_le.trans_lt (retained e present)
    exact ite_eq_right (not_le.mpr kept)
  have half : (totalEdgeWeight G q : ℝ) ≤ 2*∑ e ∈ core, (q e : ℝ) := by
    have bounded : totalEdgeWeight G q ≤ budgetScale k * W :=
      (budgetReweight_total k G w).trans (mul_le_mul_of_nonneg_left weightBound bot_le)
    have total : totalEdgeWeight G q ≤ 2*∑ e ∈ core, q e := by
      rw [coreMass]
      calc
        _ ≤ budgetScale k*W := bounded
        _ ≤ budgetScale k*(2*∑ e ∈ core, w e) := mul_le_mul_of_nonneg_left mass bot_le
        _ = _ := by ring
    exact_mod_cast total
  exact edge_uniform_of_core_thinning vertices mPos G w totalOne weightBound core actual le_rfl half
    (coreThinningMultiplier_covers vertices W totalOne core.card)


/-- A core with three quarters of the supplied budget retains enough
mass even if some of its arcs are below the reweighting floor. -/
theorem edge_uniform_of_concentrated_weight {n : Nat} {W : ℝ≥0} (vertices : 2 ≤ n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (totalOne : 1 ≤ W) (weightBound : totalEdgeWeight G w ≤ W)
    (core : Finset (Fin n × Fin n)) (actual : core ⊆ graphEdges G)
    (mass : 3*W ≤ 4*∑ e ∈ core, w e) :
    let m := coreThinningMultiplier n W core.card
    let T := factorScaledEdgeHorizon n m W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        72 * (efg n W : ℝ) * (w e : ℝ) := by
  classical
  let a := efg n W
  let m := coreThinningMultiplier n W core.card
  let k := a*m
  let q := budgetReweight k w
  let floor : ℝ≥0 := ((n : ℝ≥0) * ((k : ℝ≥0)+1))⁻¹
  let kept := core.filter fun e => floor < w e
  let dropped := core \ kept
  have mPos : 0 < m := by
    have := (coreThinningMultiplier_bounds n W core.card).1
    omega
  have nPos : 0 < n := by omega
  have aPos : 0 < a := efg_pos_of_big_budget vertices totalOne
  have aLe : (a : ℝ) ≤ n := by exact_mod_cast (efg_le_path_length n W).trans (Nat.sub_le ..)
  have countBound : 4*(core.card : ℝ)+3*(a : ℝ)*(W : ℝ) ≤
      (a : ℝ)^2*(m : ℝ)*(W : ℝ) :=
    coreThinningMultiplier_covers vertices W totalOne core.card
  have floorMass : 4*((core.card : ℝ≥0)*floor) ≤ W := by
    apply NNReal.coe_le_coe.mp
    have nReal : (0 : ℝ) < n := by exact_mod_cast nPos
    have aReal : (0 : ℝ) < a := by exact_mod_cast aPos
    have wPos : (0 : ℝ) < W := by exact_mod_cast (zero_lt_one.trans_le totalOne)
    have mReal : (0 : ℝ) < m := by exact_mod_cast mPos
    have size : (0 : ℝ) < n*((a : ℝ)*m+1) := by positivity
    have larger := mul_le_mul_of_nonneg_right aLe (show 0 ≤ (a : ℝ)*m*(W : ℝ) by positivity)
    have extra := mul_nonneg nReal.le wPos.le
    have allowance : 4*(core.card : ℝ) ≤ (n*((a : ℝ)*m+1))*(W : ℝ) := by
      nlinarith only [countBound,larger,extra,mul_nonneg aReal.le wPos.le]
    change (↑(4*((core.card : ℝ≥0)*floor)) : ℝ) ≤ W
    simp only [floor,k,NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_natCast,
      NNReal.coe_one,Nat.cast_mul]
    push_cast
    rw [← mul_assoc,← div_eq_mul_inv]
    exact (div_le_iff₀ size).mpr (by nlinarith only [allowance])
  have keptSub : kept ⊆ core := Finset.filter_subset _ _
  have droppedSub : dropped ⊆ core := Finset.sdiff_subset
  have lost : ∑ e ∈ dropped, w e ≤ (core.card : ℝ≥0)*floor := by
    calc
      _ ≤ ∑ _ ∈ dropped, floor := by
        apply Finset.sum_le_sum
        intro e member
        have outside := (Finset.mem_sdiff.mp member).2
        exact le_of_not_gt (fun above => outside
          (Finset.mem_filter.mpr ⟨droppedSub member,above⟩))
      _ = (dropped.card : ℝ≥0)*floor := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card droppedSub) bot_le
  have originalHalf : W ≤ 2*∑ e ∈ kept, w e := by
    have massSplit := Finset.sum_sdiff (f := w) keptSub
    have reduced := (mul_le_mul_of_nonneg_left lost (show (0 : ℝ≥0) ≤ 4 by positivity)).trans floorMass
    apply NNReal.coe_le_coe.mp
    have rSplit := congrArg (fun x : ℝ≥0 => (x : ℝ)) massSplit
    have rMass := NNReal.coe_le_coe.mpr mass
    have rReduced := NNReal.coe_le_coe.mpr reduced
    push_cast at rSplit rMass rReduced ⊢
    linarith only [rSplit,rMass,rReduced]
  have scaled : (∑ e ∈ kept, q e) = budgetScale k * ∑ e ∈ kept, w e := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e member
    exact ite_eq_right (not_le.mpr (Finset.mem_filter.mp member).2)
  have half : (totalEdgeWeight G q : ℝ) ≤ 2*∑ e ∈ core, (q e : ℝ) := by
    have total : totalEdgeWeight G q ≤ 2*∑ e ∈ core, q e := by
      calc
        _ ≤ budgetScale k*W :=
          (budgetReweight_total k G w).trans (mul_le_mul_of_nonneg_left weightBound bot_le)
        _ ≤ budgetScale k*(2*∑ e ∈ kept, w e) :=
          mul_le_mul_of_nonneg_left originalHalf bot_le
        _ = 2*∑ e ∈ kept, q e := by rw [scaled]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset keptSub) bot_le
    exact_mod_cast total
  exact edge_uniform_of_core_thinning vertices mPos G w totalOne weightBound core actual le_rfl half countBound


/-- A core of size at most the squared original factor times budget
has a constant horizon multiplier. -/
theorem coreThinningMultiplier_le_seven {n : Nat} (vertices : 2 ≤ n) (W : ℝ≥0)
    (totalOne : 1 ≤ W) (count : Nat)
    (small : (count : ℝ) ≤ (efg n W : ℝ)^2*(W : ℝ)) :
    coreThinningMultiplier n W count ≤ 7 := by
  have wPos : 0 < (W : ℝ) := by exact_mod_cast (zero_lt_one.trans_le totalOne)
  have qPos : 0 < (efg n W : ℝ) := by exact_mod_cast efg_pos_of_big_budget vertices totalOne
  have denom : 0 < (efg n W : ℝ)^2*(W : ℝ) := by positivity
  have ratio : 4*(count : ℝ)/((efg n W : ℝ)^2*(W : ℝ)) ≤ 4 :=
    (div_le_iff₀ denom).mpr (by nlinarith only [small])
  have ceiling : ⌈4*(count : ℝ)/((efg n W : ℝ)^2*(W : ℝ))⌉₊ ≤ 4 := by
    exact Nat.ceil_le.mpr (by exact_mod_cast ratio)
  dsimp only [coreThinningMultiplier]
  omega

end DirectedFlowCutGap.ExactFlowCutGap
