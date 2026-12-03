import DirectedFlowCutGap.CheckedCompactGroupedSupport
import DirectedFlowCutGap.GroupedEdgeFairTape

/-! Draw from the checked compact family with the original graph's marginal
allowance, including bounded rejection and the exact unread suffix. -/
namespace DirectedFlowCutGap.CheckedCompactFairTape

open scoped NNReal ENNReal
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open CheckedCompactGroupedSupport (checked checked_spec)

variable {n : Nat}

def draw (A : Adjacency n) (w : Weights n) (bound : Bits) (trials : Nat) (tape : Bits) :
    Option (GroupedEdgeFairTape.Draw n) :=
  (checked A w bound).map fun cuts => (MeasuredFamilySampler.draw cuts trials tape).1

theorem draw_used (A : Adjacency n) (w : Weights n) (bound : Bits) (trials : Nat) (tape : Bits)
    {cuts : List (Finset (Fin n × Fin n))} (ready : checked A w bound = some cuts)
    (enough : trials*FairBitWords.width cuts.length ≤ tape.length) :
    ∃ selected fee used, draw A w bound trials tape = some (some ((selected,fee),(tape.drop used,used))) ∧
      used ≤ trials*FairBitWords.width cuts.length := by
  obtain ⟨selected,fee,used,returned,small⟩ := BinaryFamilySampler.choose_used cuts trials tape enough
  refine ⟨selected,fee,used,?_,small⟩
  simp [draw,ready,MeasuredFamilySampler.draw_eq,returned]

theorem draw_valid (A : Adjacency n) (w : Weights n) (bound : Bits) {trials fee used : Nat}
    {tape rest : Bits} {cuts : List (Finset (Fin n × Fin n))} {cut : Finset (Fin n × Fin n)}
    (ready : checked A w bound = some cuts)
    (returned : draw A w bound trials tape = some (some ((some cut,fee),(rest,used)))) :
    cut ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) cut (edgeThresholdDemands (graph A) (weights w)) := by
  have result : (MeasuredFamilySampler.draw cuts trials tape).1 = some ((some cut,fee),(rest,used)) := by
    simpa [draw,ready] using returned
  rw [MeasuredFamilySampler.draw_eq] at result
  have supported := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary cuts trials) result
  have member := (BinaryFamilySampler.choose_supported cuts trials supported).1 cut (by simp)
  exact (checked_spec A w bound ready).2.2.1 cut member

theorem draw_law (A : Adjacency n) (w : Weights n) (bound : Bits) (trials : Nat)
    {cuts : List (Finset (Fin n × Fin n))} (ready : checked A w bound = some cuts) :
    let q := trials*FairBitWords.width cuts.length
    let law := (EncodedSolverBits.fairTape q).map fun tape =>
      (((draw A w bound trials tape).join.map (fun result => result.1.1)).join)
    law none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        (value bound : ℝ)*weights w e := by
  intro q law
  obtain ⟨positive,_,_,marginal⟩ := checked_spec A w bound ready
  have transfer : law = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose cuts trials)).map Prod.fst := by
    have observed := congrArg
      (PMF.map (fun o : Option (Option (Finset (Fin n × Fin n)) × Nat) => (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within cuts trials)
        (BinaryFamilySampler.choose_binary cuts trials))
    simpa only [law,q,draw,ready,Option.map_some,Option.join_some,MeasuredFamilySampler.draw_eq,
      PMF.map_comp,Function.comp_def,Option.map_map] using observed
  rw [transfer]
  refine ⟨BinaryFamilySampler.choose_failure cuts positive trials,?_⟩
  intro e actual
  rw [BinaryFamilySampler.choose_marginal cuts positive trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (cuts.countP (fun X => decide (e ∈ X)) : ℝ)/cuts.length := by positivity
  have slots : (0 : ℝ) < cuts.length := by exact_mod_cast positive
  have cap : (cuts.countP (fun X => decide (e ∈ X)) : ℝ) ≤
      cuts.length*(value bound : ℝ)*(weights w e : ℝ) := by exact_mod_cast marginal e actual
  have ratio : (cuts.countP (fun X => decide (e ∈ X)) : ℝ)/cuts.length ≤
      (value bound : ℝ)*(weights w e : ℝ) := (div_le_iff₀ slots).mpr (cap.trans_eq (by ring))
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans ratio


theorem draw_law_original_factor (A : Adjacency n) (w : Weights n) (bound : Bits) (trials : Nat)
    {cuts : List (Finset (Fin n × Fin n))} (ready : checked A w bound = some cuts)
    (fits : value bound ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) :
    let q := trials*FairBitWords.width cuts.length
    let law := (EncodedSolverBits.fairTape q).map fun tape =>
      (((draw A w bound trials tape).join.map (fun result => result.1.1)).join)
    law none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*weights w e := by
  intro q law
  obtain ⟨failure,marginal⟩ := draw_law A w bound trials ready
  have lifted : (value bound : ℝ) ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) :=
    by exact_mod_cast fits
  exact ⟨failure,fun e actual =>
    (marginal e actual).trans (mul_le_mul_of_nonneg_right lifted (NNReal.coe_nonneg _))⟩

end DirectedFlowCutGap.CheckedCompactFairTape
