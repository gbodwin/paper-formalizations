import DirectedFlowCutGap.RationalDirectInstanceFactor
import DirectedFlowCutGap.RationalZeroClasses
import DirectedFlowCutGap.RationalPaidCorridorEdgeFamily

/-! Remove arcs with zero-length bypasses before using the executable
paid corridor family. The resulting uniform family consists of valid
cuts for the original graph. -/
namespace DirectedFlowCutGap.RationalZeroBypassEdgeFamily

open scoped NNReal NNRat BigOperators ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalTotal originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge)
open RationalZeroClasses (pruneBypass pruneBypass_adj pruneBypass_distance pruneBypass_cut)
open RationalGuardedLargeBudgetEdgeFamily (originalTotal_cast)
open ExactFlowCutGap (efg efg_mono_weight efg_zero_of_card_le_one)

variable {n : Nat}

private theorem arc_subset (A : Adjacency n) (w : Weights n) :
    graphEdges (graph (pruneBypass A w)) ⊆ graphEdges (graph A) := by
  intro e inside
  exact (mem_graphEdges _ e).mpr ((pruneBypass_adj A w e.1 e.2).mp ((mem_graphEdges _ e).mp inside)).1

private theorem weight_le (A : Adjacency n) (w : Weights n) (e : Edge n) :
    originalWeight (pruneBypass A w) w e ≤ originalWeight A w e := by
  apply (NNRat.cast_le (K := ℝ≥0)).mp
  rw [originalWeight_eq,originalWeight_eq]
  by_cases adjacent : (graph (pruneBypass A w)).Adj e.1 e.2
  · rw [actualEdgeWeight_of_adj _ _ adjacent,
      actualEdgeWeight_of_adj _ _ ((pruneBypass_adj A w e.1 e.2).mp adjacent).1]
  · rw [actualEdgeWeight_of_not_adj _ _ adjacent]
    exact zero_le

private theorem factor_le (A : Adjacency n) (w : Weights n) :
    efg n (totalEdgeWeight (graph (pruneBypass A w)) (weights w)) ≤
      efg n (totalEdgeWeight (graph A) (weights w)) := by
  by_cases hn : 0 < n
  · exact efg_mono_weight hn (Finset.sum_le_sum_of_subset (arc_subset A w))
  · have few : n ≤ 1 := by omega
    rw [efg_zero_of_card_le_one few,efg_zero_of_card_le_one few]

private theorem original_marginal_le (A : Adjacency n) (w : Weights n) (e : Edge n) :
    8*(originalWeight (pruneBypass A w) w e : ℝ)*
        (efg n (totalEdgeWeight (graph (pruneBypass A w)) (weights w)) : ℝ) ≤
      8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have weight : (originalWeight (pruneBypass A w) w e : ℝ) ≤ (originalWeight A w e : ℝ) :=
    (NNRat.cast_le (K := ℝ)).mpr (weight_le A w e)
  have factor : (efg n (totalEdgeWeight (graph (pruneBypass A w)) (weights w)) : ℝ) ≤
      (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := Nat.cast_le.mpr (factor_le A w)
  gcongr

/-- Every original threshold path remains cut when the selected
arcs are positive and the pruned graph's thresholds are cut. -/
theorem good_of_pruned (A : Adjacency n) (w : Weights n) {X : Finset (Edge n)}
    (valid : Good (pruneBypass A w) w X) (positive : ∀ e ∈ X, 0 < weights w e) : Good A w X := by
  refine ⟨valid.1.trans (arc_subset A w),?_⟩
  intro s t listed
  have far : (1 : ℝ≥0∞) ≤ edgeDistance (graph A) (weights w) s t :=
    (demands_iff A w (s,t)).mp listed
  have pruned : (s,t) ∈ edgeThresholdDemands (graph (pruneBypass A w)) (weights w) := by
    change (1 : ℝ≥0∞) ≤ edgeDistance (graph (pruneBypass A w)) (weights w) s t
    rw [pruneBypass_distance]
    exact far
  exact (pruneBypass_cut A w X positive s t).mp
    (valid.2 s t ((demands_iff (pruneBypass A w) w (s,t)).mpr pruned))

/-- Zero-length bypasses preserve the all-cost threshold rounding factor.
For the lifting direction, the zero-weight penalty supplies a cut whose
arcs all have positive weight. -/
theorem roundingFactor_iff (A : Adjacency n) (w : Weights n) (α : ℝ) :
    HasEdgeRoundingFactor (graph (pruneBypass A w)) (weights w) α ↔
      HasEdgeRoundingFactor (graph A) (weights w) α := by
  classical
  let H := graph (pruneBypass A w)
  let G := graph A
  let W := weights w
  constructor
  · intro h
    refine ⟨h.nonneg,fun c => ?_⟩
    obtain ⟨X,valid,positive,price⟩ := mw_oracle_avoids_zero
      (fun e => (actualEdgeWeight H W e : ℝ)) α
      (fun Y => Y ⊆ graphEdges H ∧ IsIntegralEdgeCut H Y (edgeThresholdDemands H W))
      (fun _ => NNReal.coe_nonneg _) h.nonneg h.real_cost_round
      (fun e => (c e : ℝ)) (fun _ => NNReal.coe_nonneg _)
    have lifted : Good A w X := good_of_pruned A w
      ⟨valid.1,fun s t listed => valid.2 s t ((demands_iff (pruneBypass A w) w _).mp listed)⟩
      (fun e hit => by
        have actual := (mem_graphEdges H e).mp (valid.1 hit)
        have active := positive e hit
        rw [actualEdgeWeight_of_adj _ _ actual] at active
        exact_mod_cast active)
    refine ⟨X,lifted.1,fun s t far => lifted.2 s t ((demands_iff A w _).mpr far),?_⟩
    rw [edgeCutCost_eq_sum_of_subset _ _ lifted.1,NNReal.coe_sum,coe_weightedEdgeCost_eq_mwPotential]
    refine price.trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
    unfold mwPotential
    apply Finset.sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
    have weight := (NNRat.cast_le (K := ℝ)).mpr (weight_le A w e)
    have left := congrArg (fun x : ℝ≥0 => (x : ℝ)) (originalWeight_eq (pruneBypass A w) w e)
    have right := congrArg (fun x : ℝ≥0 => (x : ℝ)) (originalWeight_eq A w e)
    change (actualEdgeWeight (graph (pruneBypass A w)) (weights w) e : ℝ) ≤
      (actualEdgeWeight (graph A) (weights w) e : ℝ)
    rw [← left,← right]
    exact weight
  · intro h
    refine ⟨h.nonneg,fun c => ?_⟩
    let price (e : Edge n) : ℝ≥0 := if e ∈ graphEdges H then c e else 0
    obtain ⟨X,actual,valid,withPrice⟩ := h.round price
    let chosen := X ∩ graphEdges H
    have chosenActual : chosen ⊆ graphEdges H := Finset.inter_subset_right
    have validCut : IsIntegralEdgeCut H chosen (edgeThresholdDemands H W) := by
      intro s t far p
      have originalFar : (s,t) ∈ edgeThresholdDemands G W := by
        change (1 : ℝ≥0∞) ≤ edgeDistance H W s t at far
        rw [pruneBypass_distance] at far
        exact far
      let originalPath := p.changeGraph fun i =>
        ((pruneBypass_adj A w _ _).mp (p.adjacent i)).1
      obtain ⟨e,onPath,hit⟩ := valid s t originalFar originalPath
      exact ⟨e,onPath,Finset.mem_inter.mpr ⟨hit,p.edges_subset_graphEdges onPath⟩⟩
    have total : weightedEdgeCost G price W = weightedEdgeCost H c W := by
      unfold weightedEdgeCost
      calc
        _ = ∑ e ∈ graphEdges H, price e * W e := by
          symm
          exact Finset.sum_subset (arc_subset A w) (fun e _ outside => by simp only [price,ite_eq_right outside,zero_mul])
        _ = _ := Finset.sum_congr rfl (fun e inside => by simp only [price,ite_eq_left inside])
    have integral : edgeCutCost H c chosen = edgeCutCost G price X := by
      rw [edgeCutCost_eq_sum_of_subset H c chosenActual,edgeCutCost_eq_sum_of_subset G price actual]
      calc
        _ = ∑ e ∈ chosen, price e := Finset.sum_congr rfl (fun e inside => by simp only [price,ite_eq_left (chosenActual inside)])
        _ = _ := Finset.sum_subset Finset.inter_subset_left fun e inX outside => by
          have outsideH : e ∉ graphEdges H := fun inH => outside (Finset.mem_inter.mpr ⟨inX,inH⟩)
          simp only [price,ite_eq_right outsideH]
    exact ⟨chosen,chosenActual,validCut,by rw [integral,← total]; exact withPrice⟩

/-- Evaluate the exact integer instance factor after zero-bypass pruning. -/
def exactFactor (A : Adjacency n) (w : Weights n) : Nat :=
  RationalDirectInstanceFactor.evaluate (pruneBypass A w) w

theorem exactFactor_eq (A : Adjacency n) (w : Weights n) :
    exactFactor A w = RationalInstanceEdgeFactor.least A w := by
  rw [exactFactor,RationalDirectInstanceFactor.evaluate_eq]
  apply le_antisymm
  · apply RationalInstanceEdgeFactor.least_le_of_factor
    exact (roundingFactor_iff A w _).mpr (RationalInstanceEdgeFactor.least_valid A w)
  · apply RationalInstanceEdgeFactor.least_le_of_factor
    exact (roundingFactor_iff A w _).mp (RationalInstanceEdgeFactor.least_valid (pruneBypass A w) w)

def cuts (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  RationalPaidCorridorEdgeFamily.cuts (pruneBypass A w) w

theorem cuts_length_le (A : Adjacency n) (w : Weights n) :
    let H := pruneBypass A w
    let R := RationalPaidCorridorEdgeFamily.residual H w
    let k := RationalPositiveArcEdgeFamily.count (RationalCorridorEdgeFamily.restricted R w) w
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    (cuts A w).length ≤ RationalOriginalEdgeFamily.horizon A w (α : ℚ≥0) k := by
  let H := pruneBypass A w
  have mass : originalTotal H w ≤ originalTotal A w := Finset.sum_le_sum (fun e _ => weight_le A w e)
  have factor : (efg n (totalEdgeWeight (graph H) (weights w)) : ℚ≥0) ≤
      (efg n (totalEdgeWeight (graph A) (weights w)) : ℚ≥0) := Nat.cast_le.mpr (factor_le A w)
  refine (RationalPaidCorridorEdgeFamily.cuts_length_le H w).trans ?_
  unfold RationalOriginalEdgeFamily.horizon RationalWeakFamily.edgeRounds RationalWeakFamily.edgeMagnitude
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.size_le_size
  apply Nat.ceil_mono
  gcongr

private theorem selected_positive (A : Adjacency n) (w : Weights n) {X : Finset (Edge n)}
    (member : X ∈ cuts A w) (e : Edge n) (selected : e ∈ X) : 0 < weights w e := by
  let H := pruneBypass A w
  by_contra h
  have zero : weights w e = 0 := le_antisymm (le_of_not_gt h) zero_le
  have zeroWeight : originalWeight H w e = 0 := by
    apply (NNRat.cast_inj (α := ℝ≥0)).mp
    rw [originalWeight_eq,NNRat.cast_zero]
    by_cases actual : (graph H).Adj e.1 e.2
    · rw [actualEdgeWeight_of_adj _ _ actual,zero]
    · rw [actualEdgeWeight_of_not_adj _ _ actual]
  have count : 0 < ((cuts A w).countP (fun Y => decide (e ∈ Y)) : ℝ) := Nat.cast_pos.mpr
    (List.countP_pos_iff.mpr ⟨X,member,decide_eq_true_eq.mpr selected⟩)
  have size : 0 < ((cuts A w).length : ℝ) := Nat.cast_pos.mpr (List.length_pos_of_mem member)
  have upper : ((cuts A w).countP (fun Y => decide (e ∈ Y)) : ℝ)/((cuts A w).length : ℝ) ≤ 0 := by
    have allowed := (RationalPaidCorridorEdgeFamily.cuts_spec H w).2 e
    simpa only [cuts,zeroWeight,NNRat.cast_zero,mul_zero,zero_mul] using allowed
  exact (not_le_of_gt (div_pos count size)) upper

theorem cuts_spec (A : Adjacency n) (w : Weights n) :
    let L := cuts A w
    (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let H := pruneBypass A w
  have valid := RationalPaidCorridorEdgeFamily.cuts_spec H w
  exact ⟨fun _ member => good_of_pruned A w (valid.1 _ member) (selected_positive A w member),
    fun e => (valid.2 e).trans (original_marginal_le A w e)⟩

def draw (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : List Bool) :
    Option ((Option (Finset (Edge n)) × Nat) × EncodedSolverBits.Tape) :=
  RationalPaidCorridorEdgeFamily.draw (pruneBypass A w) w trials tape

theorem draw_used (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : List Bool)
    (enough : trials*FairBitWords.width (cuts A w).length ≤ tape.length) :
    ∃ cut paid used, draw A w trials tape = some ((cut,paid),(tape.drop used,used)) ∧
      used ≤ trials*FairBitWords.width (cuts A w).length :=
  RationalPaidCorridorEdgeFamily.draw_used (pruneBypass A w) w trials tape enough

theorem draw_valid (A : Adjacency n) (w : Weights n) {trials : Nat} {tape rest : List Bool}
    {cut : Finset (Edge n)} {paid used : Nat}
    (played : draw A w trials tape = some ((some cut,paid),(rest,used))) : Good A w cut := by
  have seen := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary (cuts A w) trials) played
  have member := (BinaryFamilySampler.choose_supported (cuts A w) trials seen).1 cut (by simp)
  exact (cuts_spec A w).1 cut member

theorem draw_law (A : Adjacency n) (w : Weights n) (trials : Nat) :
    let L := cuts A w
    let q := trials*FairBitWords.width L.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => ((draw A w trials tape).map (fun r => r.1.1)).join)
    p none = BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have spec := RationalPaidCorridorEdgeFamily.draw_law (pruneBypass A w) w trials
  exact ⟨spec.1,fun e => (spec.2 e).trans (original_marginal_le A w e)⟩

end DirectedFlowCutGap.RationalZeroBypassEdgeFamily
