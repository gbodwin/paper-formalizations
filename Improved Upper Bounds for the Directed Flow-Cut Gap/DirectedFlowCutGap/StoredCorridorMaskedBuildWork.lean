import DirectedFlowCutGap.StoredCorridorFlaggedHistory

namespace DirectedFlowCutGap.StoredCorridorMaskedBuildWork

open scoped NNRat
open BinaryRational (Fraction StoredBounded decode)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalOriginalEdgeFamily (light horizon)
open RationalExactEdgeOracle (allowedCorridorArcs)
open StoredCorridorMaskedHistory (build buildMasks updateBudget run_paid)
open BinaryLightPriceHistory (priceWidth)
open EncodedRoundingInput (arrayBound)

def updateBudgetFor (n width rounds : ℕ) : ℕ :=
  (n*n*(2048*(width+1)^2+4) + arrayBound (n*n)) +
    BinaryLightPriceHistory.prepareBound (n*n) width +
    (n*n + arrayBound (n*n) + rounds * (updateBudget n (priceWidth rounds (3*width+5)) (3*width+5)+2))

private theorem buildMasks_paid {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (cutoff rate step : Fraction) {width : ℕ} (positive : 1 ≤ width)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (cutoffFit : StoredBounded cutoff width) (rateFit : StoredBounded rate width)
    (stepFit : StoredBounded step width)
    (setup : StoredCorridorMaskedOracle.Setup n × ℕ) (setupBudget : ℕ)
    (agree : setup.1 = (StoredCorridorMaskedOracle.prepare A w (light A w factor k)).1)
    (prepared : setup.2 ≤ setupBudget) :
    let output := buildMasks A w k factor cutoff rate step setup
    let rounds := horizon A w factor k
    let ds := demands A w
    output.setupUnits ≤ setupBudget +
      StoredCorridorHorizon.budget n k factor width ∧
    output.updateUnits ≤ updateBudgetFor n width rounds ∧
    output.history.searchWork.priceUnits ≤ output.history.searchWork.visits *
      StoredCorridorMaskedSearch.priceNodeBudget n (priceWidth rounds (3*width+5)) ∧
    output.history.searchWork.closureUnits ≤ output.history.searchWork.closures *
      StoredCorridorMaskEvaluation.checkBudget n ds.length ∧
    output.history.searchWork.maskUnits ≤ output.history.searchWork.visits * StoredCorridorMaskedSearch.maskNodeBudget n := by
  let avoid := light A w factor k
  let rounds := horizon A w factor k
  let raised := BinaryLightCorridorHistory.raiseWeights A w cutoff
  obtain ⟨raisedFit, paidRaised⟩ :=
    BinaryLightCorridorHistory.raiseWeights_bounds A w cutoff positive (fun e => fit e.1 e.2) cutoffFit
  obtain ⟨factorsFit, paidFactors⟩ :=
    BinaryLightPriceHistory.prepare_bounds raised.1 rate step raisedFit rateFit stepFit
  obtain ⟨update, price, closure, mask⟩ :=
    run_paid A w avoid (BinaryLightPriceHistory.prepare raised.1 rate step).1 factorsFit rounds rounds le_rfl
  have exactDemands := (StoredCorridorMaskedOracle.prepare_value A w avoid).1
  rw [exactDemands] at closure
  have horizonPaid := StoredCorridorHorizon.build_paid A w k factor positive (fun e => fit e.1 e.2)
  simp only [buildMasks, agree, StoredCorridorHorizon.build_value]
  exact ⟨Nat.add_le_add prepared horizonPaid, Nat.add_le_add (Nat.add_le_add paidRaised paidFactors) update,
    price, closure, mask⟩

theorem build_paid {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (cutoff rate step : Fraction) {width : ℕ} (positive : 1 ≤ width)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (cutoffFit : StoredBounded cutoff width) (rateFit : StoredBounded rate width)
    (stepFit : StoredBounded step width) :
    let output := build A w k factor cutoff rate step
    let rounds := horizon A w factor k
    let ds := demands A w
    let allowed := allowedCorridorArcs A ds (light A w factor k)
    output.setupUnits ≤ StoredCorridorMaskedOracle.prepareBudget n width ds.length allowed.length +
      StoredCorridorHorizon.budget n k factor width ∧
    output.updateUnits ≤ updateBudgetFor n width rounds ∧
    output.searchWork.priceUnits ≤ output.searchWork.visits *
      StoredCorridorMaskedSearch.priceNodeBudget n (priceWidth rounds (3*width+5)) ∧
    output.searchWork.closureUnits ≤ output.searchWork.closures *
      StoredCorridorMaskEvaluation.checkBudget n ds.length ∧
    output.searchWork.maskUnits ≤ output.searchWork.visits * StoredCorridorMaskedSearch.maskNodeBudget n := by
  have setupPaid := StoredCorridorMaskedOracle.prepare_paid A w (light A w factor k) fit
  simp only [build]
  exact buildMasks_paid A w k factor cutoff rate step positive fit cutoffFit rateFit stepFit
    (StoredCorridorMaskedOracle.prepare A w (light A w factor k)) _ rfl setupPaid

theorem buildFlagged_paid {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (cutoff rate step : Fraction) (cutoffExact : (decode cutoff).value = RationalOriginalEdgeFamily.floor k (factor : ℚ≥0))
    {width : ℕ} (positive : 1 ≤ width)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (cutoffFit : StoredBounded cutoff width) (rateFit : StoredBounded rate width)
    (stepFit : StoredBounded step width) :
    let output := StoredCorridorFlaggedHistory.build A w k factor cutoff rate step
    let rounds := horizon A w factor k
    let ds := demands A w
    let allowed := allowedCorridorArcs A ds (light A w factor k)
    output.setupUnits ≤ StoredCorridorMaskedOracle.prepareFlaggedBudget n width ds.length allowed.length +
      StoredCorridorHorizon.budget n k factor width ∧
    output.updateUnits ≤ updateBudgetFor n width rounds ∧
    output.history.searchWork.priceUnits ≤ output.history.searchWork.visits *
      StoredCorridorMaskedSearch.priceNodeBudget n (priceWidth rounds (3*width+5)) ∧
    output.history.searchWork.closureUnits ≤ output.history.searchWork.closures *
      StoredCorridorMaskEvaluation.checkBudget n ds.length ∧
    output.history.searchWork.maskUnits ≤ output.history.searchWork.visits * StoredCorridorMaskedSearch.maskNodeBudget n := by
  have prepared := StoredCorridorMaskedOracle.prepareFlagged_paid A w cutoff factor k cutoffExact positive fit cutoffFit
  have agree := StoredCorridorMaskedOracle.prepareFlagged_eq A w cutoff factor k cutoffExact
  simp only [StoredCorridorFlaggedHistory.build]
  exact buildMasks_paid A w k factor cutoff rate step positive fit cutoffFit rateFit stepFit
    (StoredCorridorMaskedOracle.prepareFlagged A w cutoff) _ agree prepared

end DirectedFlowCutGap.StoredCorridorMaskedBuildWork
