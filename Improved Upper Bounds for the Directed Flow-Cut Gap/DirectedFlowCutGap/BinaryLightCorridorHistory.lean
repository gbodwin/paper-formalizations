import DirectedFlowCutGap.BinaryLightPriceHistory
import DirectedFlowCutGap.CountedLightFamilyBuilder

namespace DirectedFlowCutGap.BinaryLightCorridorHistory

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction decode)
open RationalEdgeThresholds (Weights demands)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge corridorSearchWork selectAvoiding)
open RationalOriginalEdgeFamily (floor scale light horizon build)
open BinaryLightPriceHistory (Row)
open RationalWeakFamily (History)

/-- Apply an edge-indexed oracle using a dense indexed price vector. -/
def indexedOracle {E : Type} {m : ℕ} (indices : E ≃ Fin m)
    (choose : (E → ℚ≥0) → Finset E) (cost : Fin m → ℚ≥0) : Finset (Fin m) :=
  (choose (fun e => cost (indices e))).map indices.toEmbedding

theorem indexed_refines {E : Type} [DecidableEq E] {m : ℕ} (indices : E ≃ Fin m)
    (weights : E → ℚ≥0) (rate step : ℚ≥0) (choose : (E → ℚ≥0) → Finset E) (t : ℕ) :
    let direct := RationalWeakFamily.run (fun i => weights (indices.symm i)) rate step
      (indexedOracle indices choose) t
    let reference := RationalWeakFamily.run weights rate step choose t
    (∀ e, direct.costs (indices e) = reference.costs e) ∧
      direct.cuts = reference.cuts.map (Finset.map indices.toEmbedding) := by
  induction t with
  | zero => exact ⟨fun _ => rfl, rfl⟩
  | succ t ih =>
    obtain ⟨cost, cuts⟩ := ih
    have same :
        (fun e => (RationalWeakFamily.run (fun i => weights (indices.symm i)) rate step
          (indexedOracle indices choose) t).costs (indices e)) =
        (RationalWeakFamily.run weights rate step choose t).costs := funext cost
    constructor
    · intro e
      simp only [RationalWeakFamily.run, indexedOracle, Finset.mem_map_equiv, Equiv.symm_apply_apply, cost]
    · simp only [RationalWeakFamily.run, indexedOracle, same, cuts, List.map_cons]

theorem restore_indexed_cuts {E : Type} {m : Nat} (indices : E ≃ Fin m) (cuts : List (Finset E)) :
    (cuts.map (Finset.map indices.toEmbedding)).map (Finset.map indices.symm.toEmbedding) = cuts := by
  induction cuts with
  | nil => rfl
  | cons cut cuts ih =>
    simp only [List.map_cons,ih]
    congr 1
    ext e
    simp only [Finset.mem_map_equiv,Equiv.symm_symm,Equiv.symm_apply_apply]

variable {n : ℕ}

private def choose (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (cost : Edge n → ℚ≥0) : Finset (Edge n) :=
  (corridorSearchWork A (demands A w) (light A w α k) cost).result.getD ∅

private def history (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (raised : Row (n*n)) (rate step : Fraction) : BinaryLightPriceHistory.History (n*n) :=
  BinaryLightPriceHistory.build raised rate step (indexedOracle finProdFinEquiv (choose A w α k))
    (horizon A w α k)

def buildWithStoredPrices (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (raised : Row (n*n)) (rate step : Fraction) : History (Edge n) × ℕ :=
  let stored := history A w α k raised rate step
  let index : Edge n ≃ Fin (n*n) := finProdFinEquiv
  (⟨fun e => (decode stored.prices[(index e).val]).value,
    stored.cuts.map (Finset.map index.symm.toEmbedding)⟩, stored.work)

theorem buildWithStoredPrices_refines (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (raised : Row (n*n)) (rate step : Fraction)
    (hw : ∀ i : Fin (n*n), (decode raised[i.val]).value =
      max (floor k α) (originalWeight A w (finProdFinEquiv.symm i)))
    (hr : (decode rate).value = 2*α) (hs : (decode step).value = scale k) :
    (buildWithStoredPrices A w α k raised rate step).1 = (CountedLightFamilyBuilder.buildCounted A w α k).1 := by
  let index : Edge n ≃ Fin (n*n) := finProdFinEquiv
  let floored (e : Edge n) := max (floor k α) (originalWeight A w e)
  let oracle := choose A w α k
  let t := horizon A w α k
  have weights :
      (fun i : Fin (n*n) => (decode raised[i.val]).value) = (fun i => floored (index.symm i)) := funext hw
  obtain ⟨binaryCosts, binaryCuts⟩ :=
    BinaryLightPriceHistory.build_refines raised rate step (indexedOracle index oracle) t
  rw [weights, hr, hs] at binaryCosts binaryCuts
  obtain ⟨indicesCosts, indicesCuts⟩ := indexed_refines index floored (2*α) (scale k) oracle t
  have reference : RationalWeakFamily.run floored (2*α) (scale k) oracle t = build A w α k := by
    have chooseEq : oracle = (fun costs => (selectAvoiding A (demands A w) (light A w α k) costs).getD ∅) := by
      funext costs
      change (corridorSearchWork A (demands A w) (light A w α k) costs).result.getD ∅ = _
      rw [RationalExactEdgeOracle.corridorSearchWork_result]
    rw [chooseEq]
    rfl
  rw [CountedLightFamilyBuilder.buildCounted_value, ← reference]
  change (⟨fun e => (decode (history A w α k raised rate step).prices[(index e).val]).value,
    (history A w α k raised rate step).cuts.map (Finset.map index.symm.toEmbedding)⟩ : History (Edge n)) = _
  congr 1
  · funext e
    exact (binaryCosts (index e)).trans (indicesCosts e)
  · change (BinaryLightPriceHistory.build raised rate step (indexedOracle index oracle) t).cuts.map _ = _
    rw [binaryCuts,indicesCuts,restore_indexed_cuts]
    rfl

theorem buildWithStoredPrices_bounds (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (raised : Row (n*n)) (rate step : Fraction) {width : ℕ}
    (hw : ∀ i : Fin (n*n), BinaryRational.StoredBounded raised[i.val] width)
    (hr : BinaryRational.StoredBounded rate width) (hs : BinaryRational.StoredBounded step width) :
    let t := horizon A w α k
    let f := 3*width+5
    (buildWithStoredPrices A w α k raised rate step).2 ≤
      BinaryLightPriceHistory.prepareBound (n*n) width + (n*n + EncodedRoundingInput.arrayBound (n*n) +
        t * (BinaryLightPriceHistory.updateBound (n*n) (BinaryLightPriceHistory.priceWidth t f) f + 2)) :=
  (BinaryLightPriceHistory.build_bounds raised rate step (indexedOracle finProdFinEquiv (choose A w α k))
    (horizon A w α k) hw hr hs).2

private def raiseCell (A : Adjacency n) (w : Weights n) (cutoff : Fraction)
    (e : Edge n) : Fraction × ℕ :=
  let word := if A[e.1.val][e.2.val] then w[e.1.val][e.2.val] else BinaryRational.zero
  let compared := BinaryRational.le word cutoff
  (if compared.1 then cutoff else word, compared.2 + 4)

private theorem raiseCell_value (A : Adjacency n) (w : Weights n) (cutoff : Fraction) (e : Edge n) :
    (decode (raiseCell A w cutoff e).1).value =
      max (decode cutoff).value (originalWeight A w e) := by
  let word := if A[e.1.val][e.2.val] then w[e.1.val][e.2.val] else BinaryRational.zero
  have actual : (decode word).value = originalWeight A w e := by
    rcases e with ⟨u, v⟩
    by_cases h : A[u.val][v.val] = true <;>
      simp [word, h, originalWeight, RationalEdgeDecomposition.weightQ, RationalEdgeThresholds.cost,
        BinaryFractionalWalkOracle.decodeCost]
  have leWord : (BinaryRational.le word cutoff).1 = true ↔ (decode word).value ≤ (decode cutoff).value := by
    rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true]
  change (decode (if (BinaryRational.le word cutoff).1 then cutoff else word)).value = _
  by_cases cmp : (BinaryRational.le word cutoff).1 = true
  · simp only [ite_eq_left cmp, ← actual, max_eq_left (leWord.mp cmp)]
  · simp only [ite_eq_right cmp, ← actual, max_eq_right (le_of_not_ge (fun h => cmp (leWord.mpr h)))]

def raiseWeights (A : Adjacency n) (w : Weights n) (cutoff : Fraction) : Row (n*n) × ℕ :=
  EncodedRoundingInput.tabulate fun i => raiseCell A w cutoff (finProdFinEquiv.symm i)

theorem raiseWeights_value (A : Adjacency n) (w : Weights n) (cutoff : Fraction) (i : Fin (n*n)) :
    (decode (raiseWeights A w cutoff).1[i.val]).value =
      max (decode cutoff).value (originalWeight A w (finProdFinEquiv.symm i)) := by
  rw [raiseWeights, EncodedRoundingInput.tabulate_get, raiseCell_value]

theorem raiseWeights_bounds (A : Adjacency n) (w : Weights n) (cutoff : Fraction) {width : ℕ}
    (pos : 1 ≤ width) (hw : ∀ e : Edge n, BinaryRational.StoredBounded w[e.1.val][e.2.val] width)
    (hf : BinaryRational.StoredBounded cutoff width) :
    (∀ i : Fin (n*n), BinaryRational.StoredBounded (raiseWeights A w cutoff).1[i.val] width) ∧
      (raiseWeights A w cutoff).2 ≤ n*n*(2048*(width+1)^2+4) + EncodedRoundingInput.arrayBound (n*n) := by
  have bounds (e : Edge n) :
      BinaryRational.StoredBounded (raiseCell A w cutoff e).1 width ∧
        (raiseCell A w cutoff e).2 ≤ 2048*(width+1)^2+4 := by
    let word := if A[e.1.val][e.2.val] then w[e.1.val][e.2.val] else BinaryRational.zero
    have wordFit : BinaryRational.StoredBounded word width := by
      unfold word
      split
      · exact hw e
      · exact ⟨by simp [BinaryRational.zero], pos⟩
    change BinaryRational.StoredBounded (if (BinaryRational.le word cutoff).1 then cutoff else word) width ∧
      (BinaryRational.le word cutoff).2 + 4 ≤ _
    refine ⟨by split <;> assumption, Nat.add_le_add_right (BinaryRational.le_charge wordFit hf) 4⟩
  constructor
  · intro i
    rw [raiseWeights, EncodedRoundingInput.tabulate_get]
    exact (bounds _).1
  · exact EncodedRoundingInput.tabulate_bound _ _ (fun i => (bounds (finProdFinEquiv.symm i)).2)

/-- Construct the raised-price input using the original stored edge fields and
the supplied binary cutoff. Record that preparation and the stored price work. -/
def buildRaised (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (cutoff rate step : Fraction) : History (Edge n) × ℕ :=
  let raised := raiseWeights A w cutoff
  let result := buildWithStoredPrices A w α k raised.1 rate step
  (result.1, raised.2 + result.2)

theorem buildRaised_refines (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (cutoff rate step : Fraction) (hf : (decode cutoff).value = floor k α)
    (hr : (decode rate).value = 2*α) (hs : (decode step).value = scale k) :
    (buildRaised A w α k cutoff rate step).1 = (CountedLightFamilyBuilder.buildCounted A w α k).1 := by
  change (buildWithStoredPrices A w α k (raiseWeights A w cutoff).1 rate step).1 = _
  refine buildWithStoredPrices_refines A w α k (raiseWeights A w cutoff).1 rate step ?_ hr hs
  intro i
  rw [raiseWeights_value, hf]

def raisedPriceBudget (n rounds width : ℕ) : ℕ :=
  let f := 3*width+5
  (n*n*(2048*(width+1)^2+4) + EncodedRoundingInput.arrayBound (n*n)) +
    (BinaryLightPriceHistory.prepareBound (n*n) width + (n*n + EncodedRoundingInput.arrayBound (n*n) +
      rounds * (BinaryLightPriceHistory.updateBound (n*n) (BinaryLightPriceHistory.priceWidth rounds f) f + 2)))

theorem buildRaised_bounds (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (cutoff rate step : Fraction) {width : ℕ}
    (pos : 1 ≤ width) (hw : ∀ e : Edge n, BinaryRational.StoredBounded w[e.1.val][e.2.val] width)
    (hf : BinaryRational.StoredBounded cutoff width)
    (hr : BinaryRational.StoredBounded rate width) (hs : BinaryRational.StoredBounded step width) :
    (buildRaised A w α k cutoff rate step).2 ≤ raisedPriceBudget n (horizon A w α k) width := by
  obtain ⟨raisedFit, raisedFee⟩ := raiseWeights_bounds A w cutoff pos hw hf
  exact Nat.add_le_add raisedFee (buildWithStoredPrices_bounds A w α k _ _ _ raisedFit hr hs)

end DirectedFlowCutGap.BinaryLightCorridorHistory
