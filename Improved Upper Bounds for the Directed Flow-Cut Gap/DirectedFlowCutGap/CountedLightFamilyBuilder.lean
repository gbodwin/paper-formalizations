import DirectedFlowCutGap.RationalOriginalEdgeFamily

namespace DirectedFlowCutGap.CountedLightFamilyBuilder

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge allowedCorridorArcs corridorSearchWork selectAvoiding)
open RationalOriginalEdgeFamily (floor scale light horizon build)

private structure Counters where
  visits : ℕ
  closures : ℕ
  lowerBounds : ℕ

variable {n : ℕ}

private def runCounted (w : Edge n → ℚ≥0) (α η : ℚ≥0)
    (oracle : (Edge n → ℚ≥0) → RationalExactEdgeOracle.PriceBoundSearchWork (Edge n)) :
    ℕ → RationalWeakFamily.History (Edge n) × Counters
  | 0 => (⟨fun _ => 1, []⟩, ⟨0, 0, 0⟩)
  | t+1 =>
    let prior := runCounted w α η oracle t
    let found := oracle prior.1.costs
    let cut := found.result.getD ∅
    (⟨fun e => prior.1.costs e * (if e ∈ cut then 1 + η / (w e * α) else 1),
      cut :: prior.1.cuts⟩,
      ⟨prior.2.visits + found.visits, prior.2.closures + found.closureChecks,
        prior.2.lowerBounds + found.priceChecks⟩)

private theorem runCounted_value (w : Edge n → ℚ≥0) (α η : ℚ≥0)
    (oracle : (Edge n → ℚ≥0) → RationalExactEdgeOracle.PriceBoundSearchWork (Edge n))
    (t : ℕ) :
    (runCounted w α η oracle t).1 =
      RationalWeakFamily.run w α η (fun c => (oracle c).result.getD ∅) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [runCounted, RationalWeakFamily.run, ih]

private theorem runCounted_bounds (w : Edge n → ℚ≥0) (α η : ℚ≥0)
    (oracle : (Edge n → ℚ≥0) → RationalExactEdgeOracle.PriceBoundSearchWork (Edge n))
    (cap : ℕ)
    (bound : ∀ c, (oracle c).visits ≤ cap ∧ (oracle c).closureChecks ≤ 2 * (oracle c).visits ∧
      (oracle c).priceChecks ≤ (oracle c).visits)
    (t : ℕ) :
    let paid := (runCounted w α η oracle t).2
    paid.visits ≤ t * cap ∧ paid.closures ≤ 2 * paid.visits ∧ paid.lowerBounds ≤ paid.visits := by
  induction t with
  | zero => simp [runCounted]
  | succ t ih =>
    let prior := runCounted w α η oracle t
    let found := oracle prior.1.costs
    obtain ⟨visits, closures, lowerBounds⟩ := bound prior.1.costs
    obtain ⟨pastVisits, pastClosures, pastLower⟩ := ih
    change found.visits ≤ cap at visits
    change found.closureChecks ≤ 2 * found.visits at closures
    change found.priceChecks ≤ found.visits at lowerBounds
    change prior.2.visits ≤ t * cap at pastVisits
    change prior.2.closures ≤ 2 * prior.2.visits at pastClosures
    change prior.2.lowerBounds ≤ prior.2.visits at pastLower
    change prior.2.visits + found.visits ≤ (t+1)*cap ∧
      prior.2.closures + found.closureChecks ≤ 2*(prior.2.visits + found.visits) ∧
      prior.2.lowerBounds + found.priceChecks ≤ prior.2.visits + found.visits
    rw [Nat.add_mul, Nat.one_mul]
    exact ⟨Nat.add_le_add pastVisits visits, by omega, Nat.add_le_add pastLower lowerBounds⟩

/-- The alternate cut builder counts the calls in the executed corridor search.
The counts exclude arithmetic inside those calls and the price updates. -/
def buildCounted (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ) :
    RationalWeakFamily.History (Edge n) × (ℕ × ℕ × ℕ) :=
  let run := runCounted (fun e => max (floor k α) (originalWeight A w e)) (2*α) (scale k)
    (corridorSearchWork A (demands A w) (light A w α k)) (horizon A w α k)
  (run.1, run.2.visits, run.2.closures, run.2.lowerBounds)

theorem buildCounted_value (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ) :
    (buildCounted A w α k).1 = build A w α k := by
  simp only [buildCounted, runCounted_value, RationalExactEdgeOracle.corridorSearchWork_result]
  rfl

theorem buildCounted_bounds (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ) :
    let result := (buildCounted A w α k).2
    let candidateCount := (allowedCorridorArcs A (demands A w) (light A w α k)).length
    result.1 ≤ horizon A w α k * 2^(candidateCount+1) ∧
      result.2.1 ≤ 2*result.1 ∧ result.2.2 ≤ result.1 := by
  unfold buildCounted
  apply runCounted_bounds
  intro c
  obtain ⟨visits, closures, prices⟩ :=
    RationalExactEdgeOracle.corridorSearchWork_bounds A (demands A w) (light A w α k) c
  exact ⟨(Nat.le_succ _).trans visits, closures, prices⟩

/-- The price words remain bounded by the update multiplier width times the
number of rounds, including after the final counted oracle call. -/
theorem buildCounted_cost_width (A : Adjacency n) (w : Weights n) (α : ℚ≥0)
    (k width : ℕ) (e : Edge n)
    (fit : let q := 1 + scale k / (max (floor k α) (originalWeight A w e) * (2*α))
           q.num ≤ 2^width ∧ q.den ≤ 2^width) :
    let price := (buildCounted A w α k).1.costs e
    let bound := width * horizon A w α k + 1
    price.num.size ≤ bound ∧ price.den.size ≤ bound := by
  let raised (a : Edge n) := max (floor k α) (originalWeight A w a)
  let oracle (c : Edge n → ℚ≥0) := (selectAvoiding A (demands A w) (light A w α k) c).getD ∅
  let rounds := horizon A w α k
  let history := RationalWeakFamily.run raised (2*α) (scale k) oracle rounds
  let count := history.cuts.countP (fun X => decide (e ∈ X))
  have roundsFit : count ≤ rounds :=
    List.countP_le_length.trans (RationalWeakFamily.run_length raised (2*α) (scale k) oracle rounds).le
  let multiplier := 1 + scale k / (raised e * (2*α))
  have power : history.costs e = multiplier ^ count :=
    RationalWeakFamily.cost_power raised (2*α) (scale k) oracle rounds e
  have component {m : ℕ} (bound : m ≤ 2^width) : (m^count).size ≤ width*rounds+1 := by
    apply Nat.size_le.mpr
    calc
      m^count ≤ (2^width)^count := Nat.pow_le_pow_left bound _
      _ = 2^(width*count) := (pow_mul ..).symm
      _ ≤ 2^(width*rounds) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ roundsFit)
      _ < 2^(width*rounds+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  rw [buildCounted_value]
  change (history.costs e).num.size ≤ width*rounds+1 ∧ (history.costs e).den.size ≤ width*rounds+1
  rw [power, NNRat.num_pow, NNRat.den_pow]
  exact ⟨component fit.1, component fit.2⟩

end DirectedFlowCutGap.CountedLightFamilyBuilder
