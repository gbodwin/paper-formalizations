import DirectedFlowCutGap.MeasuredAutomaticDraw
import DirectedFlowCutGap.StoredCorridorMaskedOracle

/-! Reuse the exact masked corridor search on adaptive price queries.
Keep the existing candidate order and convert a winning mask directly
to a proposal list. The tree bound depends on the actual candidate count. -/
namespace DirectedFlowCutGap.MeasuredAutomaticSearch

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

variable {n : ℕ}

def quote (c : Edge n → ℚ≥0) : Row (n*n) × ℕ :=
  tabulate fun i => BinaryRawRational.encode (Code.ofNNRat (c (finProdFinEquiv.symm i)))

theorem quote_value (c : Edge n → ℚ≥0) :
    (fun e : Edge n => (decode (StoredCorridorScore.price (quote c).1 e)).value) = c := by
  funext e
  simp only [quote,StoredCorridorScore.price,BinaryFractionalRows.get,tabulate_get,Equiv.symm_apply_apply,
    BinaryRawRational.encode_value,Code.value_ofNNRat]

theorem quote_paid {B : ℕ} {c : Edge n → ℚ≥0} (fit : ∀ e, Bounded (c e) B) :
    (∀ i, StoredBounded (get (quote c).1 i) (B+1)) ∧
    (quote c).2 ≤ n*n*(40*(B+2)^2)+arrayBound (n*n) := by
  constructor
  · intro i
    simp only [quote,BinaryFractionalRows.get,tabulate_get]
    exact BinaryRawRational.encode_width (fit _)
  · exact tabulate_bound _ _ (fun i => BinaryRawRational.encode_paid (fit _))

def result (A : Adjacency n) (plan : Setup n) (c : Edge n → ℚ≥0) : Result n :=
  search A plan (quote c).1

theorem result_eq (A : Adjacency n) (w : Weights n) (c : Edge n → ℚ≥0) :
    (result A (prepare A w ∅).1 c).reference = corridorSearchWork A (demands A w) ∅ c := by
  rw [result,search_exact,quote_value]

def selected (r : Result n) : Mask n := r.chosen.getD (empty n)

theorem selected_eq (A : Adjacency n) (w : Weights n) (c : Edge n → ℚ≥0) :
    toCut (selected (result A (prepare A w ∅).1 c)) = RationalExactEdgeOracle.run A w c := by
  rw [RationalExactEdgeOracle.run,RationalExactEdgeOracle.select,← corridorSearchWork_result,
    ← result_eq]
  simp only [selected,Result.reference]
  cases (result A (prepare A w ∅).1 c).chosen <;> simp [empty_cut]

def extract (mask : Mask n) : {es : List (Edge n) // es.length ≤ n*n} :=
  ⟨(allPairs n).filter fun e => (read mask e).1,
    (List.length_filter_le ..).trans (by simp [allPairs])⟩

theorem extract_eq (mask : Mask n) :
    (extract mask).val = (allPairs n).filter (fun e => decide (e ∈ toCut mask)) := by
  have same : (fun e => decide (e ∈ toCut mask)) = fun e => (read mask e).1 := by
    funext e
    simp [mem_toCut]
  rw [same]
  rfl

def charge (r : Result n) : ℕ :=
  r.visits + r.closures + r.priceChecks + r.priceWork + r.closureWork + r.maskWork

def propose (A : Adjacency n) (plan : Setup n) : Proposal n := fun c =>
  let row := quote c
  let r := search A plan row.1
  (extract (selected r),row.2+charge r+10*(n*n)+5)

theorem propose_eq (A : Adjacency n) (w : Weights n) (b : ℕ) (c : Edge n → ℚ≥0) :
    (propose A (prepare A w ∅).1 c).1 = (exhaustive n A w b c).1 := by
  apply Subtype.ext
  change (extract (selected (result A (prepare A w ∅).1 c))).val =
    (allPairs n).filter (fun e => decide (e ∈ RationalExactEdgeOracle.run A w c))
  rw [extract_eq,selected_eq]

def node (n B d : ℕ) : ℕ :=
  1+2+1+priceNodeBudget n (B+1)+2*checkBudget n d+maskNodeBudget n

theorem charge_paid (A : Adjacency n) (w : Weights n) {B : ℕ} {c : Edge n → ℚ≥0}
    (fit : ∀ e, Bounded (c e) B) :
    let r := result A (prepare A w ∅).1 c
    r.visits+1 ≤ 2^((allowedCorridorArcs A (demands A w) ∅).length+1) ∧
    charge r ≤ r.visits * node n B (demands A w).length := by
  let plan := (prepare A w ∅).1
  let r := result A plan c
  have eq := result_eq A w c
  obtain ⟨visits,closures,prices⟩ := corridorSearchWork_bounds A (demands A w) ∅ c
  rw [← eq] at visits closures prices
  change r.closures ≤ 2*r.visits at closures
  change r.priceChecks ≤ r.visits at prices
  have fitRow := (quote_paid fit).1
  have costs : r.priceWork ≤ r.visits*priceNodeBudget n (B+1) ∧
      r.closureWork ≤ r.closures*checkBudget n plan.demands.length ∧
      r.maskWork ≤ r.visits*maskNodeBudget n :=
    visit_paid _ _ _ _ _ _ _ (Nat.succ_pos B) fitRow
  obtain ⟨price,closure,mask⟩ := costs
  have ds : plan.demands = demands A w := (prepare_value A w ∅).1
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

def budget (n B d v : ℕ) : ℕ :=
  n*n*(40*(B+2)^2)+arrayBound (n*n)+v*node n B d+10*(n*n)+5

theorem propose_paid (A : Adjacency n) (w : Weights n) {B : ℕ} {c : Edge n → ℚ≥0}
    (fit : ∀ e, Bounded (c e) B) :
    (propose A (prepare A w ∅).1 c).2 ≤ budget n B (demands A w).length
      (2^((allowedCorridorArcs A (demands A w) ∅).length+1)) := by
  obtain ⟨visits,paid⟩ := charge_paid A w fit
  have cap := paid.trans (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans visits))
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (quote_paid fit).2 cap) _) _

end DirectedFlowCutGap.MeasuredAutomaticSearch
