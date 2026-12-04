import DirectedFlowCutGap.StoredCorridorMaskedHistory

namespace DirectedFlowCutGap.StoredCorridorMaskedBuildWork

open scoped NNRat
open BinaryRational (Fraction StoredBounded)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalOriginalEdgeFamily (light horizon)
open RationalExactEdgeOracle (allowedCorridorArcs)
open StoredCorridorMaskedHistory (build updateBudget run_paid)
open BinaryLightPriceHistory (priceWidth)
open EncodedRoundingInput (arrayBound)

def updateBudgetFor (n width rounds : ℕ) : ℕ :=
  (n*n*(2048*(width+1)^2+4) + arrayBound (n*n)) +
    BinaryLightPriceHistory.prepareBound (n*n) width +
    (n*n + arrayBound (n*n) + rounds * (updateBudget n (priceWidth rounds (3*width+5)) (3*width+5)+2))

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
  have prepared := StoredCorridorMaskedOracle.prepare_paid A w avoid fit
  have horizonPaid := StoredCorridorHorizon.build_paid A w k factor positive (fun e => fit e.1 e.2)
  simp only [build, StoredCorridorHorizon.build_value]
  exact ⟨Nat.add_le_add prepared horizonPaid, Nat.add_le_add (Nat.add_le_add paidRaised paidFactors) update,
    price, closure, mask⟩

end DirectedFlowCutGap.StoredCorridorMaskedBuildWork
