import DirectedFlowCutGap.MeasuredTrialNumbers

/-! Use the measured controls, processed weights and residual horizon
in the same computation that produces the cuts. -/
namespace DirectedFlowCutGap.MeasuredRoundTrial

open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalTunableEdgeFamily (processed)
open MeasuredCheckedFactorWire (safe exhaustive)
open MeasuredBinaryCorridorTrial (history)
open MeasuredCheckedCorridor (step)
open AddressedReflexiveCorridor (buildRows)

variable {n : ℕ}

structure Data (n : ℕ) where
  N : ℕ
  b : ℕ
  width : ℕ
  rounds : ℕ
  clipped : Weights n

def prepare (B : Adjacency n) (w : Weights n) (m input a : ℕ) : Data n × ℕ :=
  let c := MeasuredTrialNumbers.run n m input a
  let q := MeasuredClippedWeights.run w c.1.precision
  let T := MeasuredResidualRounds.run B w c.1.learning c.1.factor
  (⟨c.1.learning,c.1.factor,c.1.width,T.1,q.1⟩,c.2+q.2+T.2+4)

theorem prepare_eq (B : Adjacency n) (w : Weights n) (m input a : ℕ) :
    (prepare B w m input a).1 =
    ⟨n*(a*m),5*a,MeasuredPrunedTrial.width a m input,
      RationalWeakFamily.factorRounds (n*(a*m)) (originalTotal B w) (5*a),processed (a*m) w⟩ := by
  simp only [prepare,MeasuredTrialNumbers.run_eq,MeasuredClippedWeights.run_eq,
    MeasuredResidualRounds.run_eq]

def finish (A B : Adjacency n) (w : Weights n) (a : ℕ) (d : Data n) :
    Option (List (Finset (Edge n))) × ℕ :=
  let paid := RationalQuadraticCorridorFamily.paidArcs A w a
  let proposal := if n-1 ≤ d.b then
      let ds := MeasuredCorridorProposal.prepare B d.clipped
      (step B d.clipped ds.1 d.b (safe exhaustive n B d.clipped d.b),ds.2)
    else
      let shared := MeasuredZeroPricePlan.plan B d.clipped d.width
      (CheckedPrunedHistory.next B d.clipped d.b shared.1,shared.2)
  let out := history (originalWeight B d.clipped) d.N d.b d.rounds proposal.1
  let answer := out.1.1.map fun h => h.cuts.map (· ∪ paid)
  (answer,proposal.2+out.1.2+3+out.2)

theorem finish_eq (A B : Adjacency n) (w : Weights n) (m input a : ℕ) :
    finish A B w a (prepare B w m input a).1 =
      RowPreparedTrial.fromRows A B w (processed (a*m) w) m input a := by
  rw [prepare_eq]
  rfl

def trial (A : Adjacency n) (w : Weights n) (m input a : ℕ) :
    Option (List (Finset (Edge n))) × ℕ :=
  let graph := buildRows A w a.bits
  let d := prepare graph.1 w m input a
  let out := finish A graph.1 w a d.1
  (out.1,out.2+graph.2+2+d.2)

def added (A : Adjacency n) (w : Weights n) (m input a : ℕ) : ℕ :=
  (prepare (buildRows A w a.bits).1 w m input a).2

theorem trial_eq (A : Adjacency n) (w : Weights n) (m input a : ℕ) :
    let old := RowPreparedTrial.trial A w m input a
    trial A w m input a = (old.1,old.2+added A w m input a) := by
  simp only [trial,finish_eq,RowPreparedTrial.trial,added]

def fields {R : Type*} [Semiring R] (x : R) := x + x*(2*x)

def budget {R : Type*} [Semiring R] (x : R) :=
  MeasuredTrialNumbers.budget x+MeasuredClippedWeights.budget x (fields x)+
    MeasuredResidualRounds.budget x+4

theorem added_paid {a m x : ℕ} (A : Adjacency n) (w : Weights n)
    (dim : n ≤ x) (inside : a ≤ n) (scale : m ≤ 2*x)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] x) :
    added A w m x a ≤ budget x := by
  have control := MeasuredTrialNumbers.run_paid dim inside scale
  have counts := MeasuredResidualRounds.run_paid (buildRows A w a.bits).1 w dim inside scale fit
  have wide : x ≤ fields x := Nat.le_add_right ..
  have vertices := (Nat.size_le.mpr n.lt_two_pow_self).trans (dim.trans wide)
  have k : (a*m).size ≤ fields x := (Nat.size_le.mpr (a*m).lt_two_pow_self).trans
    ((Nat.mul_le_mul (inside.trans dim) scale).trans (Nat.le_add_left ..))
  have weights := MeasuredClippedWeights.run_paid w vertices k
    (fun s t => BinaryFractionalWalkBounds.stored_mono (fit s t) wide)
  have raised : MeasuredClippedWeights.budget n (fields x) ≤
      MeasuredClippedWeights.budget x (fields x) := by
    unfold MeasuredClippedWeights.budget MeasuredDirectDemandMask.tableBudget BinaryArrayBatch.childCeiling
    gcongr
  simp only [added,prepare,MeasuredTrialNumbers.run_eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add control (weights.trans raised)) counts) 4

open Polynomial in
noncomputable def polynomial : Polynomial ℕ := X*budget X

theorem polynomial_eval (x : ℕ) : polynomial.eval x = x*budget x := by
  simp only [polynomial,budget,fields,MeasuredTrialNumbers.budget,MeasuredTrialNumbers.span,
    MeasuredClippedWeights.budget,MeasuredClippedWeights.factorBudget,MeasuredClippedWeights.cellBudget,
    MeasuredClippedWeights.width,MeasuredDirectDemandMask.tableBudget,BinaryArrayBatch.childCeiling,
    BinaryRationalNormalize.budget,BinaryRationalNormalize.budgetBits,BinaryEuclidean.stepBudget,
    MeasuredResidualRounds.budget,MeasuredResidualRounds.width,MeasuredFactorRounds.budget,
    MeasuredFactorRounds.span,BinaryEdgeFamilyArithmetic.sumBudget,BinaryVertexReductionArithmetic.aggregateWidth,
    BinaryRawRational.budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_zero]

end DirectedFlowCutGap.MeasuredRoundTrial
