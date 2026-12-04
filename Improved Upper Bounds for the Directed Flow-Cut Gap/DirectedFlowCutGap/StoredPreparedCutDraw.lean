import DirectedFlowCutGap.RationalDemandLightFamily
import DirectedFlowCutGap.MeasuredRescaleWire

namespace DirectedFlowCutGap.StoredPreparedCutDraw

open scoped NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open BinaryArithmetic (Bits)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalDemandLightFamily (PreparedCutResult tryAutoStoredPreparedCuts tryAutoStoredPreparedCuts_sound)
open EncodedSolverBits (Tape)
open ExactFlowCutGap (efg)

abbrev Draw (n : ℕ) := Option ((Option (Finset (Edge n)) × ℕ) × Tape)

def drawCut {n : ℕ} (result : PreparedCutResult n) (trials : ℕ) (tape : Bits) : Draw n :=
  result.cuts.bind fun cuts => EncodedSolverBits.run (BinaryFamilySampler.choose cuts trials) tape

def drawOnSource (k factor trials : ℕ) (source tape : Bits) :
    (Option (Σ n, PreparedCutResult n × Draw n)) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n, A, w⟩ =>
    let result := tryAutoStoredPreparedCuts A w k factor
    ⟨n, result, drawCut result trials tape⟩), parsed.2)

theorem drawOnSource_decoded {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩) (k factor trials : ℕ) (tape : Bits) :
    let result := tryAutoStoredPreparedCuts A w k factor
    (drawOnSource k factor trials source tape).1 = some ⟨n, result, drawCut result trials tape⟩ := by
  simp only [drawOnSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some]

theorem drawOnSource_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none)
    (k factor trials : ℕ) (tape : Bits) :
    (drawOnSource k factor trials source tape).1 = none := by
  simp only [drawOnSource, MeasuredRescaleWire.unpackPaid_value, invalid, Option.map_none]

theorem drawCut_used {n : ℕ} (result : PreparedCutResult n) {cuts : List (Finset (Edge n))}
    (accepted : result.cuts = some cuts) (trials : ℕ) (tape : Bits)
    (enough : trials * FairBitWords.width cuts.length ≤ tape.length) :
    ∃ cut paid used, drawCut result trials tape = some ((cut,paid),(tape.drop used,used)) ∧
      used ≤ trials * FairBitWords.width cuts.length := by
  simpa only [drawCut, accepted, Option.bind_some] using BinaryFamilySampler.choose_used cuts trials tape enough

theorem drawCut_valid {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    {cuts : List (Finset (Edge n))} (accepted : (tryAutoStoredPreparedCuts A w k factor).cuts = some cuts)
    (trials : ℕ) (tape : Bits) {cut : Finset (Edge n)} {paid used : ℕ} {rest : Bits}
    (drawn : drawCut (tryAutoStoredPreparedCuts A w k factor) trials tape = some ((some cut,paid),(rest,used))) :
    Good A w cut := by
  rw [drawCut, accepted, Option.bind_some] at drawn
  have support := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary cuts trials) drawn
  have member := (BinaryFamilySampler.choose_supported cuts trials support).1 cut (by simp)
  exact (tryAutoStoredPreparedCuts_sound A w k factor exactFactor accepted).2.2.1 cut member

theorem drawCut_law {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    {cuts : List (Finset (Edge n))} (accepted : (tryAutoStoredPreparedCuts A w k factor).cuts = some cuts)
    (trials : ℕ) :
    let q := trials * FairBitWords.width cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape =>
      ((drawCut (tryAutoStoredPreparedCuts A w k factor) trials tape).map (fun r => r.1.1)).join)
    p none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  obtain ⟨nonempty, _, _, marginals⟩ := tryAutoStoredPreparedCuts_sound A w k factor exactFactor accepted
  let q := trials * FairBitWords.width cuts.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape =>
    ((drawCut (tryAutoStoredPreparedCuts A w k factor) trials tape).map (fun r => r.1.1)).join)
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have law : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose cuts trials)).map Prod.fst := by
    have drawLaw := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × ℕ) => (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within cuts trials)
        (BinaryFamilySampler.choose_binary cuts trials))
    simpa only [p, q, PMF.map_comp, Function.comp_def, Option.map_map, Option.map_some, Option.join_some,
      drawCut, accepted, Option.bind_some] using drawLaw
  rw [law]
  refine ⟨BinaryFamilySampler.choose_failure cuts nonempty trials, fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal cuts nonempty trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (marginals e)


theorem drawCut_paid {n : ℕ} (result : PreparedCutResult n) {cuts : List (Finset (Edge n))}
    (accepted : result.cuts = some cuts) (trials : ℕ) (tape : Bits)
    {outcome : Option (Finset (Edge n))} {paid : ℕ} {remaining : Tape}
    (drawn : drawCut result trials tape = some ((outcome, paid), remaining)) :
    paid ≤ BinaryFamilySampler.budget cuts.length trials + BinaryFamilySampler.listCharge cuts.length := by
  rw [drawCut, accepted, Option.bind_some] at drawn
  have seen := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary cuts trials) drawn
  exact (BinaryFamilySampler.choose_supported cuts trials seen).2

theorem drawOnSource_parse_paid (k factor trials : ℕ) (source tape : Bits) :
    (drawOnSource k factor trials source tape).2 ≤
      MeasuredRescaleWire.unpackBudget (((drawOnSource k factor trials source tape).1.map Sigma.fst).getD 0)
        source.length := by
  have raw := MeasuredRescaleWire.unpackPaid_paid source
  unfold drawOnSource
  dsimp only
  generalize (MeasuredRescaleWire.unpackPaid source).1 = decoded at raw ⊢
  cases decoded with
  | none => exact raw
  | some frame =>
    obtain ⟨dimension, adjacency, weights⟩ := frame
    exact raw

end DirectedFlowCutGap.StoredPreparedCutDraw
