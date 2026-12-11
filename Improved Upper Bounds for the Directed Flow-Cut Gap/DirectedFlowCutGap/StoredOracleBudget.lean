import DirectedFlowCutGap.StoredPriceOracleHistory

/-! Bound an external measured priced-cut oracle on the widths that the
actual retained history reaches. -/
namespace DirectedFlowCutGap.StoredOracleBudget

open scoped NNRat
open BinaryRational (Fraction StoredBounded decode)
open BinaryLightPriceHistory (Row priceWidth)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open StoredPriceOracleHistory (RecordedOracle OracleWork runRecorded buildRecorded raiseWith)

private theorem run_prices {n : Nat} (factors : Row n) (oracle : RecordedOracle n)
    (reference : (Fin n → ℚ≥0) → Finset (Fin n))
    (agrees : ∀ prices, (oracle prices).1.1 = reference (fun i => (decode prices[i.val]).value))
    (rounds : Nat) :
    (runRecorded factors oracle rounds).1.1 = BinaryLightPriceHistory.run factors reference rounds := by
  rw [StoredPriceOracleHistory.runRecorded_value factors oracle (fun prices => (oracle prices).1) (fun _ => rfl)]
  exact StoredPriceOracleHistory.run_value factors _ reference agrees rounds

theorem reachedOracle_paid {n width : Nat} (factors : Row n) (oracle : RecordedOracle n)
    (reference : (Fin n → ℚ≥0) → Finset (Fin n))
    (agrees : ∀ prices, (oracle prices).1.1 = reference (fun i => (decode prices[i.val]).value))
    (fits : ∀ i : Fin n, StoredBounded factors[i.val] width) (limit cap : Nat)
    (paid : ∀ prices, (∀ i : Fin n, StoredBounded prices[i.val] (priceWidth limit width)) →
      (oracle prices).1.2.priceUnits+(oracle prices).2 ≤ cap)
    (t : Nat) (le : t ≤ limit) :
    let current := runRecorded factors oracle t
    current.1.2.priceUnits+current.2 ≤ t*cap := by
  induction t with
  | zero => simp [runRecorded]
  | succ t ih =>
    let prior := runRecorded factors oracle t
    have early : t ≤ limit := by omega
    have reachedFits (i : Fin n) :
        StoredBounded prior.1.1.prices[i.val] (priceWidth limit width) := by
      rw [show prior.1.1 = BinaryLightPriceHistory.run factors reference t from
        run_prices factors oracle reference agrees t]
      apply BinaryFractionalWalkBounds.stored_mono ((BinaryLightPriceHistory.run_bounds factors reference fits t).1 i)
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ early) _
    let next := oracle prior.1.1.prices
    have step := paid prior.1.1.prices reachedFits
    change prior.1.2.priceUnits + next.1.2.priceUnits + (prior.2+next.2) ≤ _
    rw [Nat.add_mul,Nat.one_mul]
    exact (show prior.1.2.priceUnits+next.1.2.priceUnits+(prior.2+next.2) =
      (prior.1.2.priceUnits+prior.2)+(next.1.2.priceUnits+next.2) from by ac_rfl).le.trans
      (Nat.add_le_add (ih early) step)

theorem raiseWith_recorded_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (rounds : Nat)
    (cutoff rate step : Fraction) (oracle : RecordedOracle (n*n))
    (reference : (Fin (n*n) → ℚ≥0) → Finset (Fin (n*n)))
    (agrees : ∀ prices, (oracle prices).1.1 = reference (fun i => (decode prices[i.val]).value))
    (positive : 1 ≤ width) (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (floorFit : StoredBounded cutoff width) (rateFit : StoredBounded rate width)
    (stepFit : StoredBounded step width)
    (cap : Nat)
    (paid : ∀ prices, (∀ i : Fin (n*n), StoredBounded prices[i.val] (priceWidth rounds (3*width+5))) →
      (oracle prices).1.2.priceUnits+(oracle prices).2 ≤ cap) :
    let result := raiseWith A w rounds cutoff rate step oracle
    result.1.1.2+result.1.2.priceUnits+result.2 ≤
      BinaryLightCorridorHistory.raisedPriceBudget n rounds width+rounds*cap := by
  let raised := (BinaryLightCorridorHistory.raiseWeights A w cutoff).1
  let factors := (BinaryLightPriceHistory.prepare raised rate step).1
  have weights := (BinaryLightCorridorHistory.raiseWeights_bounds A w cutoff positive fits floorFit).1
  have factorFits := (BinaryLightPriceHistory.prepare_bounds raised rate step weights rateFit stepFit).1
  have oracleWork := reachedOracle_paid factors oracle reference agrees factorFits rounds cap paid rounds le_rfl
  have updates := StoredPriceOracleHistory.raiseWith_update_paid A w rounds cutoff rate step oracle
    reference agrees positive fits floorFit rateFit stepFit
  change (raiseWith A w rounds cutoff rate step oracle).1.1.2+
    (runRecorded factors oracle rounds).1.2.priceUnits+(runRecorded factors oracle rounds).2 ≤ _
  exact (Nat.add_assoc ..).le.trans (Nat.add_le_add updates oracleWork)

end DirectedFlowCutGap.StoredOracleBudget
