import DirectedFlowCutGap.MeasuredZeroPricePlan

/-! Binary proposals and charged tree visits with a forbidden set. -/
namespace DirectedFlowCutGap.MeasuredPrunedProposal

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryFractionalRows (Row get)
open BinaryRational (decode StoredBounded)
open RawNonnegativeRational (Code)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (Edge allowedCorridorArcs corridorSearchWork corridorSearchWork_result
  corridorSearchWork_bounds)
open EncodedRoundingInput (tabulate tabulate_get tabulate_bound arrayBound)
open StoredCorridorCutMask (Mask read toCut empty empty_cut mem_toCut)
open StoredCorridorMaskedSearch (Result visit_paid priceNodeBudget maskNodeBudget)
open StoredCorridorMaskedOracle (Setup search prepare search_exact prepare_value)
open StoredCorridorMaskEvaluation (checkBudget)
open MeasuredCheckedCorridor (Proposal)
open MeasuredCheckedFactorWire (exhaustive)
open NNRatStoredBounds (Bounded)
open RetainedTapeInput (allPairs)

open MeasuredAutomaticSearch (result quote quote_paid quote_value selected extract extract_eq
  propose charge node budget)
open CheckedPricePruning (choose zeros accepted prune_zeros)
open RationalWeakFamily (penalizedCosts)
open MeasuredZeroPricePlan (plan plan_value)

variable {n : ℕ}

theorem result_eq (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    (result A (prepare A w avoid).1 c).reference = corridorSearchWork A (demands A w) avoid c := by
  rw [result,search_exact,quote_value]

theorem selected_eq (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    toCut (selected (result A (prepare A w avoid).1 c)) = choose A w avoid c := by
  rw [choose,← corridorSearchWork_result,
    ← result_eq]
  simp only [selected,Result.reference]
  cases (result A (prepare A w avoid).1 c).chosen <;> simp [empty_cut]

theorem selected_set (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    (propose A (prepare A w avoid).1 c).1.val.toFinset = choose A w avoid c := by
  change (extract (selected (result A (prepare A w avoid).1 c))).val.toFinset = _
  rw [extract_eq,selected_eq]
  ext e
  simp [RetainedTapeInput.mem_allPairs]

theorem charge_paid (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n)) {B : ℕ} {c : Edge n → ℚ≥0}
    (fit : ∀ e, Bounded (c e) B) :
    let r := result A (prepare A w avoid).1 c
    r.visits+1 ≤ 2^((allowedCorridorArcs A (demands A w) avoid).length+1) ∧
    charge r ≤ r.visits * node n B (demands A w).length := by
  let plan := (prepare A w avoid).1
  let r := result A plan c
  have eq := result_eq A w avoid c
  obtain ⟨visits,closures,prices⟩ := corridorSearchWork_bounds A (demands A w) avoid c
  rw [← eq] at visits closures prices
  change r.closures ≤ 2*r.visits at closures
  change r.priceChecks ≤ r.visits at prices
  have fitRow := (quote_paid fit).1
  have costs : r.priceWork ≤ r.visits*priceNodeBudget n (B+1) ∧
      r.closureWork ≤ r.closures*checkBudget n plan.demands.length ∧
      r.maskWork ≤ r.visits*maskNodeBudget n :=
    visit_paid _ _ _ _ _ _ _ (Nat.succ_pos B) fitRow
  obtain ⟨price,closure,mask⟩ := costs
  have ds : plan.demands = demands A w := (prepare_value A w avoid).1
  rw [ds] at closure
  have closed := closure.trans (Nat.mul_le_mul_right _ closures)
  refine ⟨visits,?_⟩
  change charge r ≤ r.visits * node n B (demands A w).length
  unfold charge node
  calc
    _ ≤ r.visits+2*r.visits+r.visits+r.visits*priceNodeBudget n (B+1)+
        (2*r.visits)*checkBudget n (demands A w).length+r.visits*maskNodeBudget n :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add_left closures _) prices) price) closed) mask
    _ = _ := by ring

theorem propose_paid (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n)) {B : ℕ} {c : Edge n → ℚ≥0}
    (fit : ∀ e, Bounded (c e) B) :
    (propose A (prepare A w avoid).1 c).2 ≤ budget n B (demands A w).length
      (2^((allowedCorridorArcs A (demands A w) avoid).length+1)) := by
  obtain ⟨visits,paid⟩ := charge_paid A w avoid fit
  have cap := paid.trans (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans visits))
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (quote_paid fit).2 cap) _) _

theorem accepted_zero {B : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] B) (b : ℕ) (c : Edge n → ℚ≥0) :
    let p := penalizedCosts (RationalEdgeDecomposition.originalWeight A w) b c
    accepted A w b p (propose A (plan A w B).1 p).1.val.toFinset =
      accepted A w b p (RationalExactEdgeOracle.run A w p) := by
  dsimp only
  rw [plan_value A w fit,selected_set]
  exact prune_zeros A w b c

end DirectedFlowCutGap.MeasuredPrunedProposal
