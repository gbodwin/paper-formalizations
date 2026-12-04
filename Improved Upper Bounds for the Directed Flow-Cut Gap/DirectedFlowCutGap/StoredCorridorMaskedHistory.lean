import DirectedFlowCutGap.StoredCorridorMaskedOracle

namespace DirectedFlowCutGap.StoredCorridorMaskedHistory

open scoped NNRat
open RationalOriginalEdgeFamily (light horizon)
open BinaryRational (Fraction StoredBounded decode one)
open RationalExactEdgeOracle (Edge)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open BinaryLightPriceHistory (Row priceWidth)
open StoredCorridorCutMask (Mask toCut)
open StoredCorridorMaskedOracle (Setup)
open EncodedRoundingInput (tabulate tabulate_get tabulate_bound arrayBound)

variable {n : ℕ}

def cutIndices (mask : Mask n) : Finset (Fin (n*n)) :=
  (toCut mask).map finProdFinEquiv.toEmbedding

private theorem mask_bit (mask : Mask n) (i : Fin (n*n)) :
    mask[i.val] = decide (i ∈ cutIndices mask) := by
  apply Bool.eq_iff_iff.mpr
  simp only [cutIndices, Finset.mem_map_equiv, decide_eq_true_eq,
    StoredCorridorCutMask.mem_toCut, StoredCorridorCutMask.read, EncodedArrayStorage.readCallback,
    Equiv.apply_symm_apply]

private def updateCell (prices factors : Row (n*n)) (mask : Mask n) (i : Fin (n*n)) :
    Fraction × ℕ :=
  let flag := EncodedArrayStorage.readCallback mask i
  let result := BinaryLightPriceUpdate.update prices[i.val] factors[i.val] flag.1
  (result.1, result.2 + flag.2)

def update (prices factors : Row (n*n)) (mask : Mask n) : Row (n*n) × ℕ :=
  tabulate (updateCell prices factors mask)

theorem update_refines (prices factors : Row (n*n)) (mask : Mask n) :
    (update prices factors mask).1 = (BinaryLightPriceHistory.update prices factors (cutIndices mask)).1 := by
  apply Vector.ext
  intro i hi
  rw [update, BinaryLightPriceHistory.update, tabulate_get _ ⟨i,hi⟩, tabulate_get _ ⟨i,hi⟩]
  simp only [updateCell, EncodedArrayStorage.readCallback, mask_bit mask ⟨i,hi⟩]

def updateBudget (n priceWidth factorWidth : ℕ) : ℕ :=
  n*n * (2048 * (max priceWidth factorWidth+1)^2 + 9) + arrayBound (n*n)

theorem update_paid (prices factors : Row (n*n)) (mask : Mask n) {p f : ℕ}
    (pricesFit : ∀ i : Fin (n*n), StoredBounded prices[i.val] p)
    (factorsFit : ∀ i : Fin (n*n), StoredBounded factors[i.val] f) :
    (update prices factors mask).2 ≤ updateBudget n p f := by
  apply tabulate_bound
  intro i
  have paid := (BinaryLightPriceUpdate.update_bounds prices[i.val] factors[i.val]
    (EncodedArrayStorage.readCallback mask i).1 (pricesFit i) (factorsFit i)).2
  exact Nat.add_le_add_right paid 7

structure Work where
  priceUnits : ℕ
  closureUnits : ℕ
  maskUnits : ℕ
  visits : ℕ
  closures : ℕ
  priceChecks : ℕ

def Work.addSearch (w : Work) (result : StoredCorridorMaskedSearch.Result n) : Work :=
  ⟨w.priceUnits + result.priceWork, w.closureUnits + result.closureWork, w.maskUnits + result.maskWork,
    w.visits + result.visits, w.closures + result.closures, w.priceChecks + result.priceChecks⟩

structure History (n : ℕ) where
  prices : Row (n*n)
  cuts : List (Mask n)
  updateUnits : ℕ
  searchWork : Work

def run (A : Adjacency n) (prepared : Setup n) (factors : Row (n*n)) :
    ℕ → History n
  | 0 =>
    let initial := tabulate (fun _ : Fin (n*n) => (one, 1))
    ⟨initial.1, [], initial.2, ⟨0, 0, 0, 0, 0, 0⟩⟩
  | t+1 =>
    let prior := run A prepared factors t
    let searched := StoredCorridorMaskedOracle.search A prepared prior.prices
    let cut := searched.chosen.getD (StoredCorridorCutMask.empty n)
    let next := update prior.prices factors cut
    ⟨next.1, cut :: prior.cuts, prior.updateUnits + next.2 + 2, prior.searchWork.addSearch searched⟩

private theorem searchCut (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n)) (costs : Row (n*n)) :
    cutIndices ((StoredCorridorMaskedOracle.search A (StoredCorridorMaskedOracle.prepare A w avoid).1 costs).chosen.getD
      (StoredCorridorCutMask.empty n)) =
      StoredPriceOracleHistory.corridorReference A (demands A w) avoid (fun i => (decode costs[i.val]).value) := by
  have exactRecord := StoredCorridorMaskedOracle.search_exact A w avoid costs
  unfold StoredPriceOracleHistory.corridorReference cutIndices
  change _ = ((RationalExactEdgeOracle.corridorSearchWork A (demands A w) avoid
    (fun e => (decode (StoredCorridorScore.price costs e)).value)).result.getD ∅).map finProdFinEquiv.toEmbedding
  rw [← exactRecord]
  unfold StoredCorridorMaskedSearch.Result.reference
  cases (StoredCorridorMaskedOracle.search A (StoredCorridorMaskedOracle.prepare A w avoid).1 costs).chosen with
  | none => simp [StoredCorridorCutMask.empty_cut]
  | some cut => rfl

theorem run_refines (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n))
    (factors : Row (n*n)) (rounds : ℕ) :
    let measured := run A (StoredCorridorMaskedOracle.prepare A w avoid).1 factors rounds
    let reference := BinaryLightPriceHistory.run factors
      (StoredPriceOracleHistory.corridorReference A (demands A w) avoid) rounds
    measured.prices = reference.prices ∧ measured.cuts.map cutIndices = reference.cuts := by
  induction rounds with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨samePrices, sameCuts⟩ := ih
    constructor
    · simp only [run, BinaryLightPriceHistory.run, update_refines, searchCut, samePrices]
    · simp only [run, BinaryLightPriceHistory.run, List.map_cons, searchCut, samePrices, sameCuts]

theorem run_paid (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n)) (factors : Row (n*n))
    {factorWidth : ℕ} (factorsFit : ∀ i : Fin (n*n), StoredBounded factors[i.val] factorWidth)
    (limit rounds : ℕ) (within : rounds ≤ limit) :
    let prepared := (StoredCorridorMaskedOracle.prepare A w avoid).1
    let measured := run A prepared factors rounds
    let bits := priceWidth limit factorWidth
    measured.updateUnits ≤ n*n + arrayBound (n*n) + rounds * (updateBudget n bits factorWidth + 2) ∧
    measured.searchWork.priceUnits ≤ measured.searchWork.visits * StoredCorridorMaskedSearch.priceNodeBudget n bits ∧
    measured.searchWork.closureUnits ≤ measured.searchWork.closures *
      StoredCorridorMaskEvaluation.checkBudget n prepared.demands.length ∧
    measured.searchWork.maskUnits ≤ measured.searchWork.visits * StoredCorridorMaskedSearch.maskNodeBudget n := by
  let prepared := (StoredCorridorMaskedOracle.prepare A w avoid).1
  let bits := priceWidth limit factorWidth
  let bUpdate := updateBudget n bits factorWidth + 2
  let bPrice := StoredCorridorMaskedSearch.priceNodeBudget n bits
  let bClosure := StoredCorridorMaskEvaluation.checkBudget n prepared.demands.length
  let bMask := StoredCorridorMaskedSearch.maskNodeBudget n
  induction rounds with
  | zero =>
    have initial := tabulate_bound (fun _ : Fin (n*n) => (one, 1)) 1 (fun _ => le_rfl)
    exact ⟨by simpa only [run, Nat.mul_one, Nat.zero_mul, Nat.add_zero] using initial,
      by simp [run], by simp [run], by simp [run]⟩
  | succ t ih =>
    let prior := run A prepared factors t
    let reached := StoredCorridorMaskedOracle.search A prepared prior.prices
    let selected := reached.chosen.getD (StoredCorridorCutMask.empty n)
    have pricesFit : ∀ i : Fin (n*n), StoredBounded prior.prices[i.val] bits := by
      intro i
      rw [show prior.prices =
          (BinaryLightPriceHistory.run factors (StoredPriceOracleHistory.corridorReference A (demands A w) avoid)
            t).prices from (run_refines A w avoid factors t).1]
      apply BinaryFractionalWalkBounds.stored_mono
        ((BinaryLightPriceHistory.run_bounds factors _ factorsFit t).1 i)
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have updateCost := update_paid prior.prices factors selected pricesFit factorsFit
    have current : reached.priceWork ≤ reached.visits*bPrice ∧
        reached.closureWork ≤ reached.closures*bClosure ∧ reached.maskWork ≤ reached.visits*bMask :=
      StoredCorridorMaskedSearch.visit_paid _ _ _ _ _ _ _ (by simp [bits, priceWidth]) pricesFit
    obtain ⟨pastUpdate, pastPrice, pastClosure, pastMask⟩ := ih (by omega)
    obtain ⟨currentPrice, currentClosure, currentMask⟩ := current
    change prior.updateUnits + (update prior.prices factors selected).2 + 2 ≤
        n*n + arrayBound (n*n) + (t+1)*bUpdate ∧
      prior.searchWork.priceUnits + reached.priceWork ≤ (prior.searchWork.visits+reached.visits)*bPrice ∧
      prior.searchWork.closureUnits + reached.closureWork ≤ (prior.searchWork.closures+reached.closures)*bClosure ∧
      prior.searchWork.maskUnits + reached.maskWork ≤ (prior.searchWork.visits+reached.visits)*bMask
    refine ⟨?_, ?_, ?_, ?_⟩
    · have last : (update prior.prices factors selected).2 + 2 ≤ bUpdate :=
        Nat.add_le_add_right updateCost 2
      rw [Nat.add_assoc prior.updateUnits]
      calc
        _ ≤ (n*n + arrayBound (n*n) + t*bUpdate) + bUpdate := Nat.add_le_add pastUpdate last
        _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    · rw [Nat.add_mul]
      exact Nat.add_le_add pastPrice currentPrice
    · rw [Nat.add_mul]
      exact Nat.add_le_add pastClosure currentClosure
    · rw [Nat.add_mul]
      exact Nat.add_le_add pastMask currentMask

structure Built (n : ℕ) where
  history : RationalWeakFamily.History (Edge n)
  setupUnits : ℕ
  updateUnits : ℕ
  searchWork : Work

structure BuiltMasks (n : ℕ) where
  history : History n
  setupUnits : ℕ
  updateUnits : ℕ

/-- Share the stored-arithmetic rounds between the two corridor preparations. -/
def buildMasks (A : Adjacency n) (w : Weights n) (k factor : ℕ) (cutoff rate step : Fraction)
    (setup : Setup n × ℕ) : BuiltMasks n :=
  let rounds := StoredCorridorHorizon.build A w k factor
  let raised := BinaryLightCorridorHistory.raiseWeights A w cutoff
  let factors := BinaryLightPriceHistory.prepare raised.1 rate step
  let history := run A setup.1 factors.1 rounds.1
  ⟨history, setup.2 + rounds.2, raised.2 + factors.2 + history.updateUnits⟩

/-- Keep masks in the recurrence and materialize the ordered cuts at the boundary. -/
def build (A : Adjacency n) (w : Weights n) (k factor : ℕ) (cutoff rate step : Fraction) : Built n :=
  let built := buildMasks A w k factor cutoff rate step
    (StoredCorridorMaskedOracle.prepare A w (light A w factor k))
  ⟨⟨fun e => (decode built.history.prices[(finProdFinEquiv e).val]).value, built.history.cuts.map toCut⟩,
    built.setupUnits, built.updateUnits, built.history.searchWork⟩

private theorem restoreCut (mask : Mask n) :
    (cutIndices mask).map (finProdFinEquiv.symm.toEmbedding) = toCut mask := by
  ext e
  simp only [cutIndices, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]

set_option maxHeartbeats 1200000 in
theorem build_refines (A : Adjacency n) (w : Weights n) (k factor : ℕ) (cutoff rate step : Fraction) :
    (build A w k factor cutoff rate step).history =
      (StoredPriceOracleHistory.buildRaisedPrepared A w k factor cutoff rate step).1.1.1.1 := by
  rw [StoredPriceOracleHistory.buildRaisedPrepared_value, StoredPriceOracleHistory.buildRaisedRecorded_value,
    StoredPriceOracleHistory.buildRaised_value]
  let raised := BinaryLightCorridorHistory.raiseWeights A w cutoff
  let factors := (BinaryLightPriceHistory.prepare raised.1 rate step).1
  let rounds := horizon A w factor k
  let avoid := light A w factor k
  let prior := BinaryLightPriceHistory.run factors
    (StoredPriceOracleHistory.corridorReference A (demands A w) avoid) rounds
  let alternate := run A (StoredCorridorMaskedOracle.prepare A w avoid).1 factors rounds
  obtain ⟨prices, cuts⟩ := run_refines A w avoid factors rounds
  simp only [build, buildMasks, StoredCorridorHorizon.build_value]
  change (⟨fun e => (decode alternate.prices[(finProdFinEquiv e).val]).value, alternate.cuts.map toCut⟩ :
    RationalWeakFamily.History (Edge n)) =
      ⟨fun e => (decode prior.prices[(finProdFinEquiv e).val]).value,
        prior.cuts.map (Finset.map finProdFinEquiv.symm.toEmbedding)⟩
  congr 1
  · exact congrArg (fun row : Row (n*n) => fun e : Edge n => (decode row[(finProdFinEquiv e).val]).value) prices
  · rw [← cuts, List.map_map]
    apply List.map_congr_left
    intro cut _
    exact (restoreCut cut).symm

end DirectedFlowCutGap.StoredCorridorMaskedHistory
