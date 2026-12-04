import DirectedFlowCutGap.RationalCorridorEdgeFamily
import DirectedFlowCutGap.HeavyResidualSurplusQuota

/-! When the original size and weight certify factor at least one,
include the payable corridor arcs in each output cut. Construct the
remaining family on the residual demand corridor. -/
namespace DirectedFlowCutGap.RationalPaidCorridorEdgeFamily

open scoped NNRat NNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalTotal)
open RationalExactEdgeOracle (Edge arcSet_value)
open HeavyResidualSurplusQuota (heavy remove join_good)
open ExactFlowCutGap (efg efg_mono_weight efg_pos_of_big_budget)
open RationalGuardedLargeBudgetEdgeFamily (originalTotal_cast)

variable {n : Nat}

private def prepare (A : Adjacency n) (w : Weights n) : Adjacency n × Finset (Edge n) :=
  let H := RationalCorridorEdgeFamily.restricted A w
  let paid := if 2 ≤ n ∧ 1 ≤ originalTotal A w then heavy H w else ∅
  (H,paid)

def residual (A : Adjacency n) (w : Weights n) : Adjacency n :=
  let plan := prepare A w
  remove plan.1 plan.2

def cuts (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  let plan := prepare A w
  ((RationalCorridorEdgeFamily.family (remove plan.1 plan.2) w).cuts).map fun X => X ∪ plan.2

private theorem after_remove_weight_le (A : Adjacency n) (w : Weights n) (S : Finset (Edge n))
    (e : Edge n) : originalWeight (remove A S) w e ≤ originalWeight A w e := by
  obtain ⟨s,t⟩ := e
  by_cases paid : (s,t) ∈ S <;> simp [remove,originalWeight,paid]

private theorem residual_weight_le (A : Adjacency n) (w : Weights n) (e : Edge n) :
    originalWeight (residual A w) w e ≤ originalWeight A w e :=
  (after_remove_weight_le (prepare A w).1 w (prepare A w).2 e).trans (RationalCorridorEdgeFamily.restricted_weight_le A w e)

private theorem residual_total_le (A : Adjacency n) (w : Weights n) :
    originalTotal (residual A w) w ≤ originalTotal A w :=
  Finset.sum_le_sum (fun e _ => residual_weight_le A w e)

private theorem residual_factor_le (A : Adjacency n) (w : Weights n) :
    efg n (totalEdgeWeight (graph (residual A w)) (weights w)) ≤
      efg n (totalEdgeWeight (graph A) (weights w)) := by
  rw [← originalTotal_cast,← originalTotal_cast]
  by_cases hn : 0 < n
  · exact efg_mono_weight hn (NNRat.cast_le.mpr (residual_total_le A w))
  · have zero : n = 0 := by omega
    subst n
    have mass (B : Adjacency 0) : originalTotal B w = 0 := by
      have empty : (Finset.univ : Finset (Edge 0)) = ∅ := by
        ext e
        exact Fin.elim0 e.1
      unfold originalTotal
      rw [empty,Finset.sum_empty]
    rw [mass,mass]

private theorem paid_actual (A : Adjacency n) (w : Weights n) :
    (prepare A w).2 ⊆ graphEdges (graph (prepare A w).1) := by
  unfold prepare
  split
  · rw [← arcSet_value]
    exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

private theorem paid_allowance (A : Adjacency n) (w : Weights n)
    (e : Edge n) (paid : e ∈ (prepare A w).2) :
    (1 : ℝ) ≤ 8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  by_cases ready : 2 ≤ n ∧ 1 ≤ originalTotal A w
  · have weight : (1/8 : ℚ≥0) ≤ originalWeight (prepare A w).1 w e := by
      have inside : e ∈ heavy (RationalCorridorEdgeFamily.restricted A w) w := by
        simpa only [prepare,ite_eq_left ready] using paid
      exact (Finset.mem_filter.mp inside).2
    have enough : 1 ≤ totalEdgeWeight (graph A) (weights w) := by
      rw [← originalTotal_cast]
      exact_mod_cast ready.2
    have factor : 1 ≤ (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
      have certified : (1 : Nat) ≤ efg n (totalEdgeWeight (graph A) (weights w)) :=
        efg_pos_of_big_budget ready.1 enough
      exact_mod_cast certified
    have above : (1/8 : ℝ) ≤ (originalWeight A w e : ℝ) := by
      have ordered := (NNRat.cast_le (K := ℝ)).mpr (weight.trans (RationalCorridorEdgeFamily.restricted_weight_le A w e))
      simpa only [NNRat.cast_div,NNRat.cast_one,NNRat.cast_ofNat] using ordered
    calc
      (1 : ℝ) = 8*(1/8)*1 := by norm_num
      _ ≤ _ := by gcongr
  · simp [prepare,ready] at paid

theorem cuts_length_le (A : Adjacency n) (w : Weights n) :
    let k := RationalPositiveArcEdgeFamily.count (RationalCorridorEdgeFamily.restricted (residual A w) w) w
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    (cuts A w).length ≤ RationalOriginalEdgeFamily.horizon A w (α : ℚ≥0) k := by
  have bound := RationalCorridorEdgeFamily.family_length_le (residual A w) w
  have mass := residual_total_le A w
  have factor : (efg n (totalEdgeWeight (graph (residual A w)) (weights w)) : ℚ≥0) ≤
      (efg n (totalEdgeWeight (graph A) (weights w)) : ℚ≥0) :=
    Nat.cast_le.mpr (residual_factor_le A w)
  simp only [cuts,List.length_map]
  refine bound.trans ?_
  unfold RationalOriginalEdgeFamily.horizon RationalWeakFamily.edgeRounds RationalWeakFamily.edgeMagnitude
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.size_le_size
  apply Nat.ceil_mono
  gcongr

theorem cuts_nonempty (A : Adjacency n) (w : Weights n) : 0 < (cuts A w).length := by
  simp only [cuts,List.length_map,RationalCorridorEdgeFamily.family]
  exact RationalPositiveArcEdgeFamily.family_nonempty _ _

theorem cuts_spec (A : Adjacency n) (w : Weights n) :
    let L := cuts A w
    (∀ X ∈ L, Good A w X) ∧ ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
      8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let plan := prepare A w
  let R := residual A w
  let L := (RationalCorridorEdgeFamily.family R w).cuts
  have spec := RationalCorridorEdgeFamily.family_spec R w
  have positive : 0 < (L.length : ℝ) :=
    Nat.cast_pos.mpr (RationalPositiveArcEdgeFamily.family_nonempty _ _)
  change (∀ X ∈ L.map (fun cut => cut ∪ plan.2), Good A w X) ∧ _
  simp only [cuts,List.length_map]
  refine ⟨?_,?_⟩
  · intro X member
    obtain ⟨Y,inside,rfl⟩ := List.mem_map.mp member
    exact RationalCorridorEdgeFamily.good_of_restricted A w
      (join_good plan.1 w plan.2 Y (paid_actual A w) (spec.1 Y inside))
  · intro e
    change ((L.map (fun cut => cut ∪ plan.2)).countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤ _
    by_cases paid : e ∈ plan.2
    · simp only [List.countP_map,Function.comp_def,Finset.mem_union,paid,or_true,
        decide_true,List.countP_true,div_self positive.ne']
      exact paid_allowance A w e paid
    · simp only [List.countP_map,Function.comp_def,Finset.mem_union,paid,or_false]
      refine (spec.2 e).trans ?_
      have weight : (originalWeight R w e : ℝ) ≤ (originalWeight A w e : ℝ) :=
        (NNRat.cast_le (K := ℝ)).mpr (residual_weight_le A w e)
      have factor : (efg n (totalEdgeWeight (graph R) (weights w)) : ℝ) ≤
          (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) :=
        Nat.cast_le.mpr (residual_factor_le A w)
      gcongr

def draw (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : List Bool) :
    Option ((Option (Finset (Edge n)) × Nat) × EncodedSolverBits.Tape) :=
  EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape

theorem draw_used (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : List Bool)
    (enough : trials*FairBitWords.width (cuts A w).length ≤ tape.length) :
    ∃ cut paid used, draw A w trials tape = some ((cut,paid),(tape.drop used,used)) ∧
      used ≤ trials*FairBitWords.width (cuts A w).length :=
  BinaryFamilySampler.choose_used _ _ _ enough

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
  let L := cuts A w
  let q := trials*FairBitWords.width L.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape => ((draw A w trials tape).map (fun r => r.1.1)).join)
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have eq : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose L trials)).map Prod.fst := by
    have h := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × Nat) => (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within L trials)
        (BinaryFamilySampler.choose_binary L trials))
    simpa only [p,q,PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,Option.join_some,draw] using h
  rw [eq]
  refine ⟨BinaryFamilySampler.choose_failure L (cuts_nonempty A w) trials,fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal L (cuts_nonempty A w) trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans ((cuts_spec A w).2 e)

end DirectedFlowCutGap.RationalPaidCorridorEdgeFamily
