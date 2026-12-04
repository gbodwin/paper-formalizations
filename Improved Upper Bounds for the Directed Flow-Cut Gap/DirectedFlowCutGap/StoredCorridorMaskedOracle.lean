import DirectedFlowCutGap.StoredCorridorLightMask
import DirectedFlowCutGap.StoredPriceOracleHistory
import DirectedFlowCutGap.StoredCorridorDirectMask
import DirectedFlowCutGap.StoredCorridorMaskedSearch

namespace DirectedFlowCutGap.StoredCorridorMaskedOracle

open scoped NNRat
open BinaryRational (StoredBounded decode)
open BinaryFractionalRows (Row get)
open BinaryFractionalWalkOracle (Adjacency adjacent)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (Edge directDemandArcs allowedCorridorArcs corridorSearchWork)
open StoredCorridorCutMask (Mask toCut)
open StoredCorridorMaskedSearch (Candidates Result visit)
open EncodedRoundingInput (arrayBound tabulate tabulate_get tabulate_bound)

variable {n : ℕ}

private def flagCell (flags : Adjacency n) (i : Fin (n*n)) : Bool × ℕ :=
  let (s,t) := finProdFinEquiv.symm i
  adjacent flags s t

private def flatten (flags : Adjacency n) : Mask n × ℕ :=
  tabulate (flagCell flags)

private theorem flatten_value (X : Finset (Edge n)) :
    toCut (flatten (DirectDemandWire.mask X)).1 = X := by
  ext e
  rcases e with ⟨s,t⟩
  rw [StoredCorridorCutMask.mem_toCut]
  change (tabulate (flagCell (DirectDemandWire.mask X))).1[(finProdFinEquiv (s,t)).val] = true ↔ (s,t) ∈ X
  rw [tabulate_get]
  simp only [flagCell, Equiv.symm_apply_apply]
  change (DirectDemandWire.mask X)[s.val][t.val] = true ↔ _
  simp [DirectDemandWire.mask]

private theorem flatten_paid (flags : Adjacency n) :
    (flatten flags).2 ≤ n*n*18 + arrayBound (n*n) :=
  tabulate_bound (flagCell flags) 18 (fun i => by simp [flagCell, adjacent, EncodedArrayStorage.readCallback])

structure Setup (n : ℕ) where
  demands : List (Edge n)
  required : Mask n
  candidates : Candidates n

private def prepareWith (A : Adjacency n) (w : Weights n)
    (order : List (Edge n) → List (Edge n) × ℕ) : Setup n × ℕ :=
  let ds := ChargedEdgeThresholdDemands.demands A w
  let mandatory := MeasuredDirectDemandMask.forced A ds.1
  let required := flatten mandatory.1
  let ordered := order ds.1
  let candidates := StoredCorridorMaskedSearch.prepare ordered.1
  (⟨ds.1, required.1, candidates.1⟩, ds.2 + mandatory.2 + required.2 + ordered.2 + candidates.2)

/-- Build demand and suffix masks once before any priced traversal. -/
def prepare (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n)) : Setup n × ℕ :=
  prepareWith A w (fun ds => StoredCorridorCandidates.buildReversed A ds avoid)

theorem prepare_value (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n)) :
    let setup := (prepare A w avoid).1
    setup.demands = demands A w ∧
      toCut setup.required = directDemandArcs A (demands A w) ∧
      setup.candidates.edges = (allowedCorridorArcs A (demands A w) avoid).reverse ∧ setup.candidates.valid := by
  simp only [prepare, prepareWith, ChargedEdgeThresholdDemands.demands_value, StoredCorridorDirectMask.forced_value,
    flatten_value, StoredCorridorCandidates.buildReversed_value, true_and]
  exact StoredCorridorMaskedSearch.prepare_correct _

def prepareBudget (n width demandCount candidates : ℕ) : ℕ :=
  ChargedEdgeThresholdDemands.demandBudget n width + MeasuredDirectDemandMask.forcedBudget n demandCount +
    (n*n*18 + arrayBound (n*n)) + StoredCorridorCandidates.reversedBudget n demandCount +
    (candidates * (StoredCorridorCutMask.addEdgeBudget n+1) + 1)

theorem prepare_paid (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n)) {width : ℕ}
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (prepare A w avoid).2 ≤ prepareBudget n width (demands A w).length
      (allowedCorridorArcs A (demands A w) avoid).length := by
  have demandPaid := ChargedEdgeThresholdDemands.demands_paid A w fit
  have requiredPaid := MeasuredDirectDemandMask.forced_paid A (ChargedEdgeThresholdDemands.demands A w).1
  have flattenPaid := flatten_paid
    (MeasuredDirectDemandMask.forced A (ChargedEdgeThresholdDemands.demands A w).1).1
  have orderPaid := StoredCorridorCandidates.buildReversed_paid A (ChargedEdgeThresholdDemands.demands A w).1 avoid
  have suffixPaid := StoredCorridorMaskedSearch.prepare_paid
    (StoredCorridorCandidates.buildReversed A (ChargedEdgeThresholdDemands.demands A w).1 avoid).1
  rw [congrArg List.length (ChargedEdgeThresholdDemands.demands_value A w)] at requiredPaid orderPaid
  rw [congrArg List.length (StoredCorridorCandidates.buildReversed_value A
      (ChargedEdgeThresholdDemands.demands A w).1 avoid), List.length_reverse,
    congrArg (fun ds => (allowedCorridorArcs A ds avoid).length)
      (ChargedEdgeThresholdDemands.demands_value A w)] at suffixPaid
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add demandPaid requiredPaid)
    flattenPaid) orderPaid) suffixPaid

def search (A : Adjacency n) (setup : Setup n) (costs : Row (n*n)) : Result n :=
  visit costs A setup.demands setup.required (StoredCorridorCutMask.empty n) none setup.candidates

theorem search_exact (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n)) (costs : Row (n*n)) :
    (search A (prepare A w avoid).1 costs).reference =
      corridorSearchWork A (demands A w) avoid (fun e => (decode (StoredCorridorScore.price costs e)).value) := by
  obtain ⟨ds, required, candidates, valid⟩ := prepare_value A w avoid
  unfold search
  rw [StoredCorridorMaskedSearch.visit_refines _ _ _ _ _ _ _ valid,
    StoredCorridorCutMask.empty_cut, Option.map_none, ds, required, candidates,
    RationalExactEdgeOracle.corridorSearchWork_eq]
  rfl


/-- Classify and read forbidden arcs through a measured binary table. -/
def prepareFlagged (A : Adjacency n) (w : Weights n) (cutoff : BinaryRational.Fraction) : Setup n × ℕ :=
  let flags := StoredCorridorLightMask.build A w cutoff
  let prepared := prepareWith A w (fun ds => StoredCorridorCandidates.buildReversedMasked A ds flags.1)
  (prepared.1, flags.2 + prepared.2)

theorem prepareFlagged_eq (A : Adjacency n) (w : Weights n) (cutoff : BinaryRational.Fraction)
    (factor : ℚ≥0) (k : ℕ) (cutoffExact : (decode cutoff).value = RationalOriginalEdgeFamily.floor k factor) :
    (prepareFlagged A w cutoff).1 = (prepare A w (RationalOriginalEdgeFamily.light A w factor k)).1 := by
  have order (ds : List (Edge n)) :=
    StoredCorridorCandidates.buildReversedMasked_value A ds (StoredCorridorLightMask.build A w cutoff).1
      (RationalOriginalEdgeFamily.light A w factor k)
      (StoredCorridorLightMask.build_value A w cutoff factor k cutoffExact)
  simp only [prepareFlagged, prepare, prepareWith, order, StoredCorridorCandidates.buildReversed_value]

def prepareFlaggedBudget (n width demandCount candidateCount : ℕ) : ℕ :=
  StoredCorridorLightMask.budget n width + (
    ChargedEdgeThresholdDemands.demandBudget n width + MeasuredDirectDemandMask.forcedBudget n demandCount +
    (n*n*18 + arrayBound (n*n)) + StoredCorridorCandidates.maskedReversedBudget n demandCount +
    (candidateCount * (StoredCorridorCutMask.addEdgeBudget n+1) + 1))

theorem prepareFlagged_paid (A : Adjacency n) (w : Weights n) (cutoff : BinaryRational.Fraction)
    (factor : ℚ≥0) (k : ℕ) (cutoffExact : (decode cutoff).value = RationalOriginalEdgeFamily.floor k factor)
    {width : ℕ} (positive : 1 ≤ width)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) (cutoffFit : StoredBounded cutoff width) :
    (prepareFlagged A w cutoff).2 ≤ prepareFlaggedBudget n width (demands A w).length
      (allowedCorridorArcs A (demands A w) (RationalOriginalEdgeFamily.light A w factor k)).length := by
  let ds := ChargedEdgeThresholdDemands.demands A w
  let flags := StoredCorridorLightMask.build A w cutoff
  let avoid := RationalOriginalEdgeFamily.light A w factor k
  have flagsPaid := StoredCorridorLightMask.build_paid A w cutoff positive fit cutoffFit
  have demandPaid := ChargedEdgeThresholdDemands.demands_paid A w fit
  have requiredPaid := MeasuredDirectDemandMask.forced_paid A ds.1
  have flattenPaid := flatten_paid (MeasuredDirectDemandMask.forced A ds.1).1
  have orderPaid := StoredCorridorCandidates.buildReversedMasked_paid A ds.1 flags.1
  have suffixPaid := StoredCorridorMaskedSearch.prepare_paid
    (StoredCorridorCandidates.buildReversedMasked A ds.1 flags.1).1
  rw [congrArg List.length (ChargedEdgeThresholdDemands.demands_value A w)] at requiredPaid orderPaid
  rw [congrArg List.length (StoredCorridorCandidates.buildReversedMasked_value A ds.1 flags.1 avoid
      (StoredCorridorLightMask.build_value A w cutoff factor k cutoffExact)),
    List.length_reverse, congrArg (fun demandList => (allowedCorridorArcs A demandList avoid).length)
      (ChargedEdgeThresholdDemands.demands_value A w)] at suffixPaid
  exact Nat.add_le_add flagsPaid
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add demandPaid requiredPaid)
      flattenPaid) orderPaid) suffixPaid)

end DirectedFlowCutGap.StoredCorridorMaskedOracle
