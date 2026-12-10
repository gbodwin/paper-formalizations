import DirectedFlowCutGap.RationalOriginalEdgeFamily
import DirectedFlowCutGap.RationalLargeBudgetEdgeFamily

/-! Reuse the reached priced-cut counters while materializing each round's
price vector. The paid counters count oracle steps and updated entries. -/
namespace DirectedFlowCutGap.RationalReachedFamilyWork

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (Edge PriceBoundSearchWork)
open RationalEdgeDecomposition (originalTotal originalWeight modifiedWeight)

structure Work where
  visits : Nat
  closures : Nat
  priceBounds : Nat
  updates : Nat

private def edgeIndex (n : Nat) : Edge n ≃ Fin (n*n) := finProdFinEquiv

private def priceVector {n : Nat} (cost : Edge n → ℚ≥0) : Vector ℚ≥0 (n*n) :=
  Vector.ofFn fun i => cost ((edgeIndex n).symm i)

private def readPrices {n : Nat} (prices : Vector ℚ≥0 (n*n)) (e : Edge n) : ℚ≥0 :=
  prices.get (edgeIndex n e)

private theorem readPrices_vector {n : Nat} (cost : Edge n → ℚ≥0) (e : Edge n) :
    readPrices (priceVector cost) e = cost e := by
  change (Vector.ofFn (fun i => cost ((edgeIndex n).symm i)))[(edgeIndex n e).val] = _
  rw [Vector.getElem_ofFn,Equiv.symm_apply_apply]

private structure State (n : Nat) where
  prices : Vector ℚ≥0 (n*n)
  cuts : List (Finset (Edge n))
  work : Work

private def advance {n : Nat} (prior : State n) (multipliers : Vector ℚ≥0 (n*n))
    (selection : PriceBoundSearchWork (Edge n)) : State n :=
  let cut := selection.result.getD ∅
  let prices := priceVector fun e =>
    if e ∈ cut then readPrices prior.prices e * readPrices multipliers e else readPrices prior.prices e
  ⟨prices,cut::prior.cuts,⟨prior.work.visits+selection.visits,prior.work.closures+selection.closureChecks,
    prior.work.priceBounds+selection.priceChecks,prior.work.updates+cut.card⟩⟩

private def runStored {n : Nat} (multipliers : Vector ℚ≥0 (n*n))
    (oracle : (Edge n → ℚ≥0) → PriceBoundSearchWork (Edge n)) : Nat → State n
  | 0 => ⟨priceVector (fun _ => 1),[],⟨0,0,0,0⟩⟩
  | rounds+1 =>
    let prior := runStored multipliers oracle rounds
    advance prior multipliers (oracle (readPrices prior.prices))

private def runForward {n : Nat} (multipliers : Vector ℚ≥0 (n*n))
    (oracle : (Edge n → ℚ≥0) → PriceBoundSearchWork (Edge n)) : Nat → State n → State n
  | 0,state => state
  | t+1,state => runForward multipliers oracle t (advance state multipliers (oracle (readPrices state.prices)))

private theorem runForward_advance {n : Nat} (multipliers : Vector ℚ≥0 (n*n))
    (oracle : (Edge n → ℚ≥0) → PriceBoundSearchWork (Edge n)) (rounds : Nat) (state : State n) :
    let prior := runForward multipliers oracle rounds state
    runForward multipliers oracle rounds (advance state multipliers (oracle (readPrices state.prices))) =
      advance prior multipliers (oracle (readPrices prior.prices)) := by
  induction rounds generalizing state with
  | zero => rfl
  | succ rounds ih => exact ih (advance state multipliers (oracle (readPrices state.prices)))

private def runTail {n : Nat} (multipliers : Vector ℚ≥0 (n*n))
    (oracle : (Edge n → ℚ≥0) → PriceBoundSearchWork (Edge n)) (rounds : Nat) : State n :=
  runForward multipliers oracle rounds ⟨priceVector (fun _ => 1),[],⟨0,0,0,0⟩⟩

@[csimp] private theorem runStored_compiler_eq : @runStored = @runTail := by
  funext n multipliers oracle rounds
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
    simp only [runStored,ih,runTail,runForward]
    exact (runForward_advance multipliers oracle rounds _).symm

private def expose {n : Nat} (state : State n) : RationalWeakFamily.History (Edge n) :=
  ⟨readPrices state.prices,state.cuts⟩

def run {n : Nat} (w : Edge n → ℚ≥0) (α η : ℚ≥0)
    (oracle : (Edge n → ℚ≥0) → PriceBoundSearchWork (Edge n)) (rounds : Nat) :
    RationalWeakFamily.History (Edge n) × Work :=
  let multipliers := priceVector (fun e => 1+η/(w e*α))
  let history := runStored multipliers oracle rounds
  (expose history,history.work)

theorem run_value {n : Nat} (w : Edge n → ℚ≥0) (α η : ℚ≥0)
    (oracle : (Edge n → ℚ≥0) → PriceBoundSearchWork (Edge n)) (rounds : Nat) :
    (run w α η oracle rounds).1 = RationalWeakFamily.run w α η (fun c => (oracle c).result.getD ∅) rounds := by
  induction rounds with
  | zero =>
    change (⟨readPrices (priceVector fun _ => 1),[]⟩ : RationalWeakFamily.History (Edge n)) = ⟨fun _ => 1,[]⟩
    congr 1
    funext e
    exact readPrices_vector _ e
  | succ rounds ih =>
    let prior := runStored (priceVector (fun e => 1+η/(w e*α))) oracle rounds
    let ordinary := RationalWeakFamily.run w α η (fun c => (oracle c).result.getD ∅) rounds
    have exactPrior : expose prior = ordinary := ih
    have prices : readPrices prior.prices = ordinary.costs := congrArg RationalWeakFamily.History.costs exactPrior
    have cuts : prior.cuts = ordinary.cuts := congrArg RationalWeakFamily.History.cuts exactPrior
    change expose (advance prior (priceVector (fun e => 1+η/(w e*α))) (oracle (readPrices prior.prices))) = _
    simp only [expose,advance,RationalWeakFamily.run,prices,cuts]
    congr 1
    funext e
    rw [readPrices_vector,readPrices_vector]
    split <;> simp [ordinary]

theorem run_paid {n : Nat} (w : Edge n → ℚ≥0) (α η : ℚ≥0)
    (oracle : (Edge n → ℚ≥0) → PriceBoundSearchWork (Edge n)) (rounds cap : Nat)
    (paid : ∀ c, (oracle c).visits ≤ cap ∧ (oracle c).closureChecks ≤ 2*(oracle c).visits ∧
      (oracle c).priceChecks ≤ (oracle c).visits) :
    let work := (run w α η oracle rounds).2
    work.visits ≤ rounds*cap ∧ work.closures ≤ 2*work.visits ∧ work.priceBounds ≤ work.visits ∧
      work.updates ≤ rounds*(n*n) := by
  induction rounds with
  | zero => simp [run,runStored]
  | succ rounds ih =>
    let prior := runStored (priceVector (fun e => 1+η/(w e*α))) oracle rounds
    let reached := oracle (readPrices prior.prices)
    obtain ⟨visits,closures,prices,updates⟩ := ih
    obtain ⟨visitFee,closureFee,priceFee⟩ := paid (readPrices prior.prices)
    have found : (reached.result.getD ∅).card ≤ n*n := by
      simpa [RationalExactEdgeOracle.Edge,Fintype.card_prod] using Finset.card_le_univ (reached.result.getD ∅)
    change prior.work.visits ≤ _ at visits
    change prior.work.closures ≤ 2*prior.work.visits at closures
    change prior.work.priceBounds ≤ prior.work.visits at prices
    change prior.work.updates ≤ _ at updates
    change reached.visits ≤ _ at visitFee
    change reached.closureChecks ≤ 2*reached.visits at closureFee
    change reached.priceChecks ≤ reached.visits at priceFee
    change prior.work.visits+reached.visits ≤ (rounds+1)*cap ∧
      prior.work.closures+reached.closureChecks ≤ 2*(prior.work.visits+reached.visits) ∧
      prior.work.priceBounds+reached.priceChecks ≤ prior.work.visits+reached.visits ∧
      prior.work.updates+(reached.result.getD ∅).card ≤ (rounds+1)*(n*n)
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add]
    exact ⟨Nat.add_le_add visits visitFee,Nat.add_le_add closures closureFee,
      Nat.add_le_add prices priceFee,Nat.add_le_add updates found⟩

private def originalOracle {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (scale : Nat) :=
  RationalExactEdgeOracle.selectAvoidingWithWork A (demands A w) (RationalOriginalEdgeFamily.light A w α scale)

def original {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0) : RationalWeakFamily.History (Edge n) × Work :=
  if α=0 then (⟨fun _ => 1,[∅]⟩,⟨0,0,0,0⟩)
  else
    let scale := RationalOriginalEdgeFamily.chooseScale A w α
    run (fun e => max (RationalOriginalEdgeFamily.floor scale α) (originalWeight A w e))
      (2*α) (RationalOriginalEdgeFamily.scale scale) (originalOracle A w α scale)
      (RationalOriginalEdgeFamily.horizon A w α scale)

theorem original_value {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0) :
    (original A w α).1 = RationalOriginalEdgeFamily.adaptive A w α := by
  unfold original RationalOriginalEdgeFamily.adaptive
  split
  · rfl
  · simp only [run_value,originalOracle,RationalExactEdgeOracle.selectAvoidingWithWork_value]
    rfl

theorem original_paid {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0) :
    let scale := RationalOriginalEdgeFamily.chooseScale A w α
    let available := RationalOriginalEdgeFamily.light A w α scale
    let rounds := RationalOriginalEdgeFamily.horizon A w α scale
    let work := (original A w α).2
    work.visits ≤ rounds*RationalExactEdgeOracle.selectionBudget A (demands A w) available ∧
      work.closures ≤ 2*work.visits ∧ work.priceBounds ≤ work.visits ∧ work.updates ≤ rounds*(n*n) := by
  dsimp only [original]
  split
  · simp
  · apply run_paid
    intro c
    exact RationalExactEdgeOracle.selectAvoidingWithWork_paid A (demands A w) _ c

def processedOracle {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0)
    (prices : Edge n → ℚ≥0) : PriceBoundSearchWork (Edge n) :=
  let v := RationalLargeBudgetEdgeFamily.processed w
  RationalExactEdgeOracle.selectAvoidingWithWork A (demands A v) ∅
    (RationalWeakFamily.penalizedCosts (modifiedWeight A w) α prices)

def processed {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0) : RationalWeakFamily.History (Edge n) × Work :=
  if α=0 then (⟨fun _ => 1,[∅]⟩,⟨0,0,0,0⟩)
  else run (fun e => max ((n : ℚ≥0)⁻¹) (modifiedWeight A w e)) α ((2*(n : ℚ≥0))⁻¹)
    (processedOracle A w α) (RationalWeakFamily.edgeRounds n (originalTotal A w))

theorem processed_value {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0) :
    (processed A w α).1 = if α=0 then ⟨fun _ => 1,[∅]⟩ else RationalEdgeDecomposition.build A w α
      (RationalExactEdgeOracle.run A (RationalLargeBudgetEdgeFamily.processed w)) := by
  unfold processed
  split
  · rfl
  · simp only [run_value,processedOracle,RationalExactEdgeOracle.selectAvoidingWithWork_value]
    rfl

theorem processed_paid {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0) :
    let rounds := RationalWeakFamily.edgeRounds n (originalTotal A w)
    let work := (processed A w α).2
    work.visits ≤ rounds*RationalExactEdgeOracle.selectionBudget A
      (demands A (RationalLargeBudgetEdgeFamily.processed w)) ∅ ∧
      work.closures ≤ 2*work.visits ∧ work.priceBounds ≤ work.visits ∧ work.updates ≤ rounds*(n*n) := by
  dsimp only [processed]
  split
  · simp
  · apply run_paid
    intro c
    exact RationalExactEdgeOracle.selectAvoidingWithWork_paid A (demands A (RationalLargeBudgetEdgeFamily.processed w)) ∅ _

end DirectedFlowCutGap.RationalReachedFamilyWork
