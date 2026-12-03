import DirectedFlowCutGap.TwoSidedGroupedDistanceCover
import DirectedFlowCutGap.MeasuredFamilySampler

/-! Draw from the shorter oriented grouped family on the literal fair tape. -/
namespace DirectedFlowCutGap.GroupedEdgeFairTape

open scoped NNReal ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open TwoSidedGroupedDistanceCover (family family_spec orientationCount)

abbrev Draw (n : Nat) := Option ((Option (Finset (Fin n × Fin n)) × Nat) × EncodedSolverBits.Tape)

def draw {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : List Bool) :
    Draw n × Nat :=
  MeasuredFamilySampler.draw (family A w) trials tape

theorem draw_used {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : List Bool)
    (enough : trials*FairBitWords.width (family A w).length ≤ tape.length) :
    ∃ selected fee used, (draw A w trials tape).1 = some ((selected,fee),(tape.drop used,used)) ∧
      used ≤ trials*FairBitWords.width (family A w).length := by
  rw [draw,MeasuredFamilySampler.draw_eq]
  exact BinaryFamilySampler.choose_used _ _ _ enough

theorem draw_valid {n : Nat} (A : Adjacency n) (w : Weights n) {trials fee used : Nat}
    {tape rest : List Bool} {cut : Finset (Fin n × Fin n)}
    (returned : (draw A w trials tape).1 = some ((some cut,fee),(rest,used))) :
    cut ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) cut (edgeThresholdDemands (graph A) (weights w)) := by
  rw [draw,MeasuredFamilySampler.draw_eq] at returned
  have supported := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary (family A w) trials) returned
  exact (family_spec A w).2.2.1 cut ((BinaryFamilySampler.choose_supported (family A w) trials supported).1 cut (by simp))

theorem draw_paid {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : List Bool) :
    let horizon := 2*(orientationCount A w*n+1)
    (draw A w trials tape).2 ≤
      BinaryFamilySampler.budget horizon trials+BinaryFamilySampler.listCharge horizon := by
  intro horizon
  have size : (family A w).length ≤ horizon := (family_spec A w).2.1
  apply (MeasuredFamilySampler.draw_paid _ _ _).trans
  unfold BinaryFamilySampler.budget BinaryFamilySampler.listCharge
  gcongr

theorem draw_law_from_marginal {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat)
    (bound : Fin n × Fin n → ℝ)
    (marginals : ∀ e ∈ graphEdges (graph A),
      ((family A w).countP (fun X => decide (e ∈ X)) : ℝ)/(family A w).length ≤ bound e) :
    let cuts := family A w
    let q := trials*FairBitWords.width cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => (((draw A w trials tape).1.map (fun r => r.1.1)).join))
    p none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ bound e := by
  intro cuts q p
  have positive : 0 < cuts.length := (family_spec A w).1
  have law : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose cuts trials)).map Prod.fst := by
    have transferred := congrArg
      (PMF.map (fun o : Option (Option (Finset (Fin n × Fin n)) × Nat) => (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within cuts trials)
        (BinaryFamilySampler.choose_binary cuts trials))
    simpa only [p,q,cuts,draw,MeasuredFamilySampler.draw_eq,PMF.map_comp,Function.comp_def,
      Option.map_map,Option.map_some,Option.join_some] using transferred
  rw [law]
  refine ⟨BinaryFamilySampler.choose_failure cuts positive trials, ?_⟩
  intro e actual
  rw [BinaryFamilySampler.choose_marginal cuts positive trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (marginals e actual)

theorem draw_law_original_factor {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat)
    (enough : 2*orientationCount A w ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) :
    let cuts := family A w
    let q := trials*FairBitWords.width cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => (((draw A w trials tape).1.map (fun r => r.1.1)).join))
    p none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * weights w e := by
  apply draw_law_from_marginal
  intro e actual
  let k := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
  have positive : (0 : ℝ) < (family A w).length := by exact_mod_cast (family_spec A w).1
  apply (div_le_iff₀ positive).mpr
  have cap := TwoSidedGroupedDistanceCover.family_original_factor A w enough e actual
  have cast : ((family A w).countP (fun X => decide (e ∈ X)) : ℝ) ≤
      (family A w).length * (k : ℝ) * (weights w e : ℝ) := by exact_mod_cast cap
  exact cast.trans_eq (by ring)

theorem draw_law_checked_original_factor {n allowance : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat)
    (checked : TwoSidedGroupedDistanceCover.arcBudgetCheck A w allowance = true)
    (enough : 2*allowance ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) :
    let cuts := family A w
    let q := trials*FairBitWords.width cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => (((draw A w trials tape).1.map (fun r => r.1.1)).join))
    p none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * weights w e := by
  apply draw_law_from_marginal
  intro e actual
  let k := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
  have positive : (0 : ℝ) < (family A w).length := by exact_mod_cast (family_spec A w).1
  apply (div_le_iff₀ positive).mpr
  have cap := TwoSidedGroupedDistanceCover.family_checked_original_factor A w checked enough e actual
  have cast : ((family A w).countP (fun X => decide (e ∈ X)) : ℝ) ≤
      (family A w).length * (k : ℝ) * (weights w e : ℝ) := by exact_mod_cast cap
  exact cast.trans_eq (by ring)

end DirectedFlowCutGap.GroupedEdgeFairTape
