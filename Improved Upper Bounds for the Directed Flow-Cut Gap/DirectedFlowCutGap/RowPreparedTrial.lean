import DirectedFlowCutGap.PrunedSourceBudget
import DirectedFlowCutGap.AddressedReflexiveCorridor

/-! Compute the light graph, threshold pairs, reflexive closure and
two Boolean products once for each reached trial. Both proposal
branches and the horizon read that same prepared corridor. -/
namespace DirectedFlowCutGap.RowPreparedTrial

open BinaryArithmetic (value_bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalTunableEdgeFamily (processed)
open RationalQuadraticCorridorGuard (corridorAdjacency)
open MeasuredCheckedFactorWire (safe exhaustive)
open MeasuredBinaryCorridorTrial (history)
open MeasuredCheckedCorridor (step)
open AddressedReflexiveCorridor (buildRows buildRows_refines buildRows_paid preparationRowsBudget)

variable {n input : ℕ}

def fromRows (A B : Adjacency n) (w q : Weights n) (m input a : ℕ) :
    Option (List (Finset (Edge n))) × ℕ :=
  let N := n*(a*m)
  let b := 5*a
  let T := RationalWeakFamily.factorRounds N (originalTotal B w) b
  let paid := RationalQuadraticCorridorFamily.paidArcs A w a
  let proposal := if n-1 ≤ b then
      let ds := MeasuredCorridorProposal.prepare B q
      (step B q ds.1 b (safe exhaustive n B q b),ds.2)
    else
      let shared := MeasuredZeroPricePlan.plan B q (MeasuredPrunedTrial.width a m input)
      (CheckedPrunedHistory.next B q b shared.1,shared.2)
  let out := history (originalWeight B q) N b T proposal.1
  let answer := out.1.1.map fun h => h.cuts.map (· ∪ paid)
  (answer,proposal.2+out.1.2+3+out.2)

theorem fromRows_eq (A : Adjacency n) (w : Weights n) (m input a : ℕ) :
    fromRows A (corridorAdjacency A w a) w (processed (a*m) w) m input a =
      MeasuredPrunedTrial.trial A w m input a := by
  simp only [fromRows,MeasuredPrunedTrial.trial]
  split <;> rfl

def trial (A : Adjacency n) (w : Weights n) (m input a : ℕ) :
    Option (List (Finset (Edge n))) × ℕ :=
  let graph := buildRows A w a.bits
  let run := fromRows A graph.1 w (processed (a*m) w) m input a
  (run.1,run.2+graph.2+2)

theorem trial_eq (A : Adjacency n) (w : Weights n) (m a : ℕ)
    (dim : n ≤ input) (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input) :
    let old := MeasuredPrunedTrial.trial A w m input a
    trial A w m input a = (old.1,old.2+(buildRows A w a.bits).2+2) := by
  have width : n.size ≤ input := (Nat.size_le.mpr n.lt_two_pow_self).trans dim
  simp only [trial,buildRows_refines A w a.bits width fit,value_bits,fromRows_eq]

theorem trial_paid (A : Adjacency n) (w : Weights n) (m a : ℕ) (inside : a ≤ n)
    (dim : n ≤ input) (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input) :
    (trial A w m input a).2 ≤ (MeasuredPrunedTrial.trial A w m input a).2+
      (preparationRowsBudget n input+2) := by
  have width : n.size ≤ input := (Nat.size_le.mpr n.lt_two_pow_self).trans dim
  have factor : a.bits.length ≤ input :=
    (Nat.size_eq_bits_len a).le.trans ((Nat.size_le_size inside).trans width)
  rw [trial_eq A w m a dim fit]
  simp only [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_right (buildRows_paid A w a.bits width fit factor) 2) _

end DirectedFlowCutGap.RowPreparedTrial
