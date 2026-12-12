import DirectedFlowCutGap.MeasuredCorridorProposal
import DirectedFlowCutGap.RationalClippedInputWidths

/-! Prepare the demand list once. Pay each reached candidate's reported fee
and the measured validation, including the first failed proposal. -/
namespace DirectedFlowCutGap.MeasuredCheckedCorridor

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalWeight originalTotal Good)
open RationalExactEdgeOracle (Edge)
open RationalTunableEdgeFamily (processed adjusted)
open RationalQuadraticCorridorGuard (corridorAdjacency)
open RationalCheckedCorridorOracle (cuts cutsWithValidation cutsWithValidation_eq cuts_paid_for_width)
open RationalWeakFamily (factorRounds)
open RationalClippedQueryWidths (queryWidth)
open NNRatStoredBounds (Bounded)
open MeasuredCorridorProposal (prepare checkOn checkOn_value checkOn_paid prepare_paid)

abbrev Proposal (n : ℕ) := (Edge n → ℚ≥0) → {es : List (Edge n) // es.length ≤ n*n} × ℕ

def step {n : ℕ} (B : Adjacency n) (q : Weights n) (D : List (Edge n)) (b : ℕ)
    (suggest : Proposal n) (c : Edge n → ℚ≥0) : (Finset (Edge n) × ℕ) × Bool :=
  let candidate := suggest c
  let result := checkOn B q D b c candidate.1.val
  ((candidate.1.val.toFinset,candidate.2+result.2+3),result.1)

def run {n : ℕ} (A : Adjacency n) (w : Weights n) (a m : ℕ) (suggest : Proposal n) :
    Option (List (Finset (Edge n))) × ℕ :=
  let B := corridorAdjacency A w a
  let q := processed (a*m) w
  let pairs := prepare B q
  let outcome := cutsWithValidation A w a m (step B q pairs.1 (5*a) suggest)
  (outcome.1,pairs.2+outcome.2+3)

def reported {n : ℕ} (A : Adjacency n) (w : Weights n) (a m : ℕ) (suggest : Proposal n)
    (c : Edge n → ℚ≥0) : Finset (Edge n) × ℕ :=
  let B := corridorAdjacency A w a
  let q := processed (a*m) w
  (step B q (prepare B q).1 (5*a) suggest c).1

theorem run_eq {n : ℕ} (A : Adjacency n) (w : Weights n) (a m : ℕ) (suggest : Proposal n) :
    run A w a m suggest =
      let B := corridorAdjacency A w a
      let q := processed (a*m) w
      let out := cuts A w a m (reported A w a m suggest)
      (out.1,(prepare B q).2+out.2+3) := by
  let B := corridorAdjacency A w a
  let q := processed (a*m) w
  let next := step B q (prepare B q).1 (5*a) suggest
  have same := cutsWithValidation_eq A w a m next
    (fun c => checkOn_value B q (5*a) c (suggest c).1.val)
  exact congrArg (fun out : Option (List (Finset (Edge n))) × ℕ =>
    (out.1,(prepare B q).2+out.2+3)) same

theorem run_sound {n a m : ℕ} (vertices : 0 < n) (positive : 0 < m)
    (A : Adjacency n) (w : Weights n) (aPos : 0 < a) (bounded : a ≤ n)
    (suggest : Proposal n) {L : List (Finset (Edge n))}
    (ok : (run A w a m suggest).1 = some L) :
    0 < L.length ∧
      L.length ≤ 2*(n*m)*(⌈RationalWeakFamily.edgeMagnitude (n*(n*m)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  rw [run_eq] at ok
  exact RationalCheckedCorridorOracle.cuts_sound_of_success vertices positive A w aPos bounded
    (reported A w a m suggest) ok

theorem processed_stored {n input : ℕ} (w : Weights n) (k : ℕ)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input) (s t : Fin n) :
    StoredBounded (processed k w)[s.val][t.val] (RationalClippedInputWidths.width k input + 1) := by
  let full : Adjacency n := Vector.replicate n (Vector.replicate n true)
  have bound := RationalClippedInputWidths.bounded full w k (s,t) (fit s t)
  simp only [full,originalWeight,Vector.getElem_replicate,ite_true] at bound
  have raw : Bounded (adjusted (n := n) k (RationalEdgeDecomposition.weightQ w (s,t)))
      (RationalClippedInputWidths.width k input) := by
    simpa only [RationalEdgeDecomposition.weightQ,BinaryFractionalWalkOracle.decodeCost,
      RationalEdgeThresholds.cost,processed,Vector.getElem_ofFn,Fin.eta,BinaryRawRational.encode_eq,
      BinaryRationalCeiling.decode_ofCode,RawNonnegativeRational.Code.value_ofNNRat] using bound
  simp only [processed,Vector.getElem_ofFn,Fin.eta]
  exact BinaryRawRational.encode_width raw

def rounds {n : ℕ} (A : Adjacency n) (w : Weights n) (a m : ℕ) : ℕ :=
  factorRounds (n*(a*m)) (originalTotal (corridorAdjacency A w a) w) (5*a)

def query {n : ℕ} (A : Adjacency n) (w : Weights n) (a m input : ℕ) : ℕ :=
  queryWidth (n*n) (n*(a*m)) (5*a) (RationalClippedInputWidths.width (a*m) input)
    (rounds A w a m)

def fieldCap {n : ℕ} (A : Adjacency n) (w : Weights n) (a m input : ℕ) : ℕ :=
  RationalClippedInputWidths.width (a*m) input + query A w a m input + (5*a).size

def budget {n : ℕ} (A : Adjacency n) (w : Weights n) (a m input cap : ℕ) : ℕ :=
  MeasuredCorridorProposal.preparationBudget n (RationalClippedInputWidths.width (a*m) input+1) +
    rounds A w a m*(cap+MeasuredCorridorProposal.budget n (fieldCap A w a m input)+3)+3

theorem run_paid {n input cap : ℕ} (A : Adjacency n) (w : Weights n) (a m : ℕ)
    (suggest : Proposal n) (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input)
    (paid : ∀ c, (∀ e, Bounded (c e) (query A w a m input)) → (suggest c).2 ≤ cap) :
    (run A w a m suggest).2 ≤ budget A w a m input cap := by
  let B := corridorAdjacency A w a
  let q := processed (a*m) w
  let W := RationalClippedInputWidths.width (a*m) input
  let F := fieldCap A w a m input
  have fields (e : Edge n) : Bounded (originalWeight B q e) W :=
    RationalClippedInputWidths.bounded B w (a*m) e (fit e.1 e.2)
  have each (c : Edge n → ℚ≥0) (fits : ∀ e, Bounded (c e) (query A w a m input)) :
      (reported A w a m suggest c).2 ≤ cap+MeasuredCorridorProposal.budget n F+3 := by
    have weightFits (e : Edge n) := NNRatStoredBounds.mono (fields e)
      (show W ≤ F by unfold F fieldCap W; omega)
    have priceFits (e : Edge n) := NNRatStoredBounds.mono (fits e)
      (show query A w a m input ≤ F by unfold F fieldCap; omega)
    have check := checkOn_paid B q (5*a) c (suggest c).1.val (suggest c).1.property
      weightFits priceFits (by unfold F fieldCap; omega)
    exact Nat.add_le_add_right (Nat.add_le_add (paid c fits) check) 3
  have billed := cuts_paid_for_width A w a m (reported A w a m suggest) fields each
  rw [run_eq]
  exact Nat.add_le_add_right (Nat.add_le_add (prepare_paid B q (processed_stored w (a*m) fit)) billed) 3

end DirectedFlowCutGap.MeasuredCheckedCorridor
