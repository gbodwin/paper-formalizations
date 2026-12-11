import DirectedFlowCutGap.PeriodicCycleEdgeFactor

/-! The threshold step count and the exact integer rounding factor on a
uniformly weighted directed cycle are computable by natural arithmetic. -/
namespace DirectedFlowCutGap.UniformRationalCycleFactor

open scoped NNReal ENNReal BigOperators
open UniformCycleEdgeFactor (cycle arc indexedArc graphEdges_cycle cycle_card)
open PeriodicCycleEdgeFactor (phaseCount spacedCut spaced_actual spaced_valid total_spaced_cost cut_size_lower)

private abbrev Edge (n : ℕ) := Fin n × Fin n

noncomputable def uniformWeight (n : ℕ) (q : ℝ≥0) (_ : Edge n) : ℝ≥0 := q

def threshold (num den : ℕ) : ℕ := (den-1)/num+1

theorem threshold_spec {num den l : ℕ} (posNum : 0 < num) (posDen : 0 < den) :
    threshold num den ≤ l ↔ den ≤ l*num := by
  rw [threshold,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul posNum]
  omega

private theorem demand_eq {n d : ℕ} [NeZero n] (positive : 0 < d) {q : ℝ≥0}
    (criterion : ∀ l : ℕ, 1 ≤ (l : ℝ≥0)*q ↔ d ≤ l) :
    edgeThresholdDemands (cycle n) (uniformWeight n q) =
      edgeThresholdDemands (cycle n) (PeriodicCycleEdgeFactor.weights n d) := by
  ext ⟨s,t⟩
  change ((1 : ℝ≥0∞) ≤ edgeDistance (cycle n) (uniformWeight n q) s t) ↔
    (1 : ℝ≥0∞) ≤ edgeDistance (cycle n) (PeriodicCycleEdgeFactor.weights n d) s t
  rw [← ENNReal.coe_one,coe_le_edgeDistance_iff,coe_le_edgeDistance_iff]
  apply forall_congr'
  intro p
  simp only [SimplePath.edgeWeight,uniformWeight,PeriodicCycleEdgeFactor.weights,Finset.sum_const,p.card_edges,
    nsmul_eq_mul,criterion,← div_eq_mul_inv]
  have dPos : (0 : ℝ≥0) < d := by exact_mod_cast positive
  rw [le_div_iff₀ dPos,one_mul]
  exact Nat.cast_le.symm

private theorem weighted_cost {n : ℕ} [NeZero n] (prices : Edge n → ℝ≥0) (q : ℝ≥0) :
    weightedEdgeCost (cycle n) prices (uniformWeight n q) = (∑ s : Fin n, prices (arc s))*q := by
  simp only [weightedEdgeCost,uniformWeight,graphEdges_cycle,Finset.sum_map,Finset.sum_mul,indexedArc]
  rfl

theorem factor_iff {n d : ℕ} [NeZero n] (positive : 0 < d) (active : d < n) {q α : ℝ≥0}
    (criterion : ∀ l : ℕ, 1 ≤ (l : ℝ≥0)*q ↔ d ≤ l) :
    HasEdgeRoundingFactor (cycle n) (uniformWeight n q) (α : ℝ) ↔ (phaseCount n d : ℝ≥0) ≤ (n : ℝ≥0)*α*q := by
  classical
  have demands := demand_eq (n:=n) positive criterion
  constructor
  · intro factor
    let prices : Edge n → ℝ≥0 := fun _ => 1
    obtain ⟨X,actual,valid,price⟩ := factor.round prices
    rw [demands] at valid
    have lower := cut_size_lower positive active actual valid
    have count : phaseCount n d ≤ X.card := by
      rw [phaseCount,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul positive,Nat.mul_comm]
      omega
    rw [edgeCutCost_eq_sum_of_subset _ _ actual,weighted_cost] at price
    simp only [prices,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,NNReal.coe_natCast,
      NNReal.coe_mul] at price
    rw [mul_comm (n : ℝ≥0) α,mul_assoc]
    exact (by exact_mod_cast count : (phaseCount n d : ℝ≥0) ≤ (X.card : ℝ≥0)).trans (by exact_mod_cast price)
  · intro fits
    refine ⟨α.coe_nonneg,fun prices => ?_⟩
    let total := ∑ s : Fin n, prices (arc s)
    let budget := α*weightedEdgeCost (cycle n) prices (uniformWeight n q)
    have cap : (phaseCount n d : ℝ≥0)*total ≤ (n : ℝ≥0)*budget := by
      dsimp only [budget]
      rw [weighted_cost]
      calc
        _ ≤ ((n : ℝ≥0)*α*q)*total := mul_le_mul_of_nonneg_right fits bot_le
        _ = _ := by simp only [total]; ring
    have affordable : ∃ i : Fin n, edgeCutCost (cycle n) prices (spacedCut d i) ≤ budget := by
      by_contra! all
      let _ : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
      have strict := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
        (f := fun _ : Fin n => budget) (g := fun i => edgeCutCost (cycle n) prices (spacedCut d i))
        Finset.univ_nonempty (fun i _ => all i)
      rw [total_spaced_cost positive,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at strict
      exact (not_lt_of_ge cap) strict
    obtain ⟨i,cheap⟩ := affordable
    refine ⟨spacedCut d i,spaced_actual d i,?_,by exact_mod_cast cheap⟩
    rw [demands]
    exact spaced_valid positive i

theorem rational_threshold_criterion {num den : ℕ} (posNum : 0 < num) (posDen : 0 < den) (l : ℕ) :
    1 ≤ (l : ℝ≥0) * ((num : ℝ≥0)/den) ↔ threshold num den ≤ l := by
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast posDen : (0 : ℝ≥0) < den),one_mul,threshold_spec posNum posDen]
  norm_cast

theorem natural_factor_iff {n k num den : ℕ} [NeZero n] (posNum : 0 < num) (posDen : 0 < den)
    (active : threshold num den < n) :
    HasEdgeRoundingFactor (cycle n) (uniformWeight n ((num : ℝ≥0)/den)) (k : ℝ) ↔
      phaseCount n (threshold num den)*den ≤ n*k*num := by
  rw [← NNReal.coe_natCast, factor_iff (by simp [threshold] : 0 < threshold num den) active
    (rational_threshold_criterion posNum posDen)]
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast posDen : (0 : ℝ≥0) < den)]
  norm_cast

def exactFactor (n num den : ℕ) : ℕ :=
  let d := threshold num den
  if n ≤ d then 0 else if phaseCount n d*den ≤ n*num then 1 else 2

theorem exactFactor_valid {n num den : ℕ} [NeZero n] (posNum : 0 < num) (posDen : 0 < den) :
    HasEdgeRoundingFactor (cycle n) (uniformWeight n ((num : ℝ≥0)/den)) (exactFactor n num den : ℝ) := by
  let d := threshold num den
  have positive : 0 < d := by simp [d,threshold]
  change HasEdgeRoundingFactor (cycle n) (uniformWeight n ((num : ℝ≥0)/den))
    ((if n ≤ d then 0 else if phaseCount n d*den ≤ n*num then 1 else 2 : ℕ) : ℝ)
  by_cases none : n ≤ d
  · rw [ite_eq_left none,Nat.cast_zero]
    have demands := demand_eq (n:=n) positive (rational_threshold_criterion posNum posDen)
    have old := PeriodicCycleEdgeFactor.exactFactor_valid (n:=n) positive
    rw [PeriodicCycleEdgeFactor.exactFactor,ite_eq_left none,Nat.cast_zero] at old
    refine ⟨le_rfl,fun c => ?_⟩
    obtain ⟨X,actual,valid,price⟩ := old.round c
    exact ⟨X,actual,demands.symm ▸ valid,by simpa only [zero_mul] using price⟩
  · rw [ite_eq_right none]
    have active : d < n := lt_of_not_ge none
    apply (natural_factor_iff posNum posDen active).mpr
    split
    · simpa only [mul_one] using (by assumption : phaseCount n d*den ≤ n*num)
    · have step : den ≤ d*num := (threshold_spec posNum posDen).mp le_rfl
      calc
        _ ≤ phaseCount n d*(d*num) := Nat.mul_le_mul_left _ step
        _ = phaseCount n d*d*num := (Nat.mul_assoc ..).symm
        _ ≤ (n*2)*num := Nat.mul_le_mul_right _ (PeriodicCycleEdgeFactor.phase_product_le.trans (by omega))

theorem exactFactor_minimal {n k num den : ℕ} [NeZero n] (posNum : 0 < num) (posDen : 0 < den)
    (factor : HasEdgeRoundingFactor (cycle n) (uniformWeight n ((num : ℝ≥0)/den)) (k : ℝ)) :
    exactFactor n num den ≤ k := by
  let d := threshold num den
  change (if n ≤ d then 0 else if phaseCount n d*den ≤ n*num then 1 else 2) ≤ k
  by_cases none : n ≤ d
  · simp [none]
  rw [ite_eq_right none]
  have active : d < n := lt_of_not_ge none
  have fits := (natural_factor_iff posNum posDen active).mp factor
  have needed : 0 < phaseCount n d*den := Nat.mul_pos (Nat.zero_lt_succ _) posDen
  have nz : k ≠ 0 := by
    intro zero
    rw [zero,Nat.mul_zero,Nat.zero_mul] at fits
    exact (not_lt_of_ge fits) needed
  split
  · omega
  · rename_i tooFew
    by_contra! small
    have one : k = 1 := by omega
    exact tooFew (by simpa only [one,Nat.mul_one] using fits)

open BinaryArithmetic (value)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)

private def sample {n : ℕ} (w : Weights (n+1)) : BinaryRational.Fraction := (w.get 0).get 1

private def checked {n : ℕ} (A : Adjacency (n+1)) (w : Weights (n+1)) : Bool :=
  let reference := sample w
  decide (0 < value reference.num) &&
    (List.finRange (n+1)).all fun s => (List.finRange (n+1)).all fun t =>
      let cell := w[s.val][t.val]
      decide ((A[s.val][t.val] = true ↔ t = s+1) ∧
        (t = s+1 → value cell.num*value reference.den = value reference.num*value cell.den))

/-- Check the cyclic adjacency and rational arc values, then compute the exact
integer factor using the decoded numerator and denominator of one arc. -/
def evaluate : (n : ℕ) → Adjacency n → Weights n → Option ℕ
  | 0,_,_ => none
  | n+1,A,w =>
    if checked A w then some (exactFactor (n+1) (value (sample w).num) (value (sample w).den)) else none

/-- Return the original input word pair after the cycle and its uniform positive
arc weight have been checked. -/
def certificate : (n : ℕ) → Adjacency n → Weights n → Option BinaryRational.Fraction
  | 0,_,_ => none
  | _+1,A,w => if checked A w then some (sample w) else none

theorem evaluate_eq_certificate {n : ℕ} (A : Adjacency n) (w : Weights n) :
    evaluate n A w = (certificate n A w).map (fun f => exactFactor n (value f.num) (value f.den)) := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if checked A w then some (exactFactor (n+1) (value (sample w).num) (value (sample w).den)) else none) = _
    rw [certificate]
    split <;> rfl

private theorem checked_factor {n : ℕ} (A : Adjacency (n+1)) (w : Weights (n+1))
    (pass : checked A w = true) : RationalInstanceEdgeFactor.least A w =
      exactFactor (n+1) (value (sample w).num) (value (sample w).den) := by
  let reference := sample w
  have cert : 0 < value reference.num ∧ ∀ s : Fin (n+1), ∀ t : Fin (n+1),
      (A[s.val][t.val] = true ↔ t=s+1) ∧
      (t=s+1 → value w[s.val][t.val].num*value reference.den = value reference.num*value w[s.val][t.val].den) := by
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
    exact ⟨pass.1,fun s t => pass.2 s (List.mem_finRange _) t (List.mem_finRange _)⟩
  have shape : graph A = cycle (n+1) := by
    ext s t
    exact (cert.2 s t).1
  have same (s t : Fin (n+1)) (actual : (cycle (n+1)).Adj s t) :
      weights w (s,t) = uniformWeight (n+1) ((value reference.num : ℝ≥0)/value reference.den) (s,t) := by
    let cell := w[s.val][t.val]
    have cross := (cert.2 s t).2 actual
    have cellPositive : (0 : ℝ≥0) < value cell.den := by exact_mod_cast cell.den_pos
    have referencePositive : (0 : ℝ≥0) < value reference.den := by exact_mod_cast reference.den_pos
    change ((((value cell.num : ℚ≥0)/value cell.den : ℚ≥0) : ℝ≥0)) = (value reference.num : ℝ≥0)/value reference.den
    rw [NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_natCast,div_eq_div_iff cellPositive.ne' referencePositive.ne']
    exact_mod_cast cross
  have factor (k : ℝ) : HasEdgeRoundingFactor (graph A) (weights w) k ↔
      HasEdgeRoundingFactor (cycle (n+1)) (uniformWeight (n+1) ((value reference.num : ℝ≥0)/value reference.den)) k := by
    rw [shape]
    exact UniformCycleEdgeFactor.factor_congr _ _ _ _ same
  exact le_antisymm
    (RationalInstanceEdgeFactor.least_le_of_factor A w _ ((factor _).mpr (exactFactor_valid cert.1 reference.den_pos)))
    (exactFactor_minimal cert.1 reference.den_pos ((factor _).mp (RationalInstanceEdgeFactor.least_valid A w)))

theorem evaluate_sound {n k : ℕ} (A : Adjacency n) (w : Weights n) (found : evaluate n A w = some k) :
    k = RationalInstanceEdgeFactor.least A w := by
  cases n with
  | zero => contradiction
  | succ n =>
    change (if checked A w then some (exactFactor (n+1) (value (sample w).num) (value (sample w).den)) else none) =
      some k at found
    split at found
    · rename_i pass
      exact (Option.some.inj found).symm.trans (checked_factor A w pass).symm
    · contradiction

theorem certificate_sound {n : ℕ} (A : Adjacency n) (w : Weights n) {f : BinaryRational.Fraction}
    (found : certificate n A w = some f) : exactFactor n (value f.num) (value f.den) = RationalInstanceEdgeFactor.least A w := by
  apply evaluate_sound A w
  rw [evaluate_eq_certificate,found,Option.map_some]

theorem certificate_width {n width : ℕ} {A : Adjacency n} {w : Weights n} {f : BinaryRational.Fraction}
    (found : certificate n A w = some f)
    (fields : ∀ s t : Fin n, w[s.val][t.val].num.length ≤ width ∧ w[s.val][t.val].den.length ≤ width) :
    f.num.length ≤ width ∧ f.den.length ≤ width := by
  cases n with
  | zero => contradiction
  | succ n =>
    change (if checked A w then some (sample w) else none) = some f at found
    split at found
    · obtain rfl := Option.some.inj found
      exact fields 0 1
    · contradiction

end DirectedFlowCutGap.UniformRationalCycleFactor
