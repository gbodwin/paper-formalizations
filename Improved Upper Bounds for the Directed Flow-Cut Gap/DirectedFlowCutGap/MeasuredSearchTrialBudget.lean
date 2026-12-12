import DirectedFlowCutGap.MeasuredSearchCosts

/-! Separate the allowance for a trial into its previous validation
budget and a polynomial times the number of available tree nodes. -/
namespace DirectedFlowCutGap.MeasuredSearchTrialBudget

open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (Edge allowedCorridorArcs)
open RationalQuadraticCorridorGuard (corridorAdjacency)
open RationalTunableEdgeFamily (processed)
open AutomaticBinaryScan (roundCap perTrial allowance_mono base_le)
open MeasuredFactorBudget (depth field_bound rounds_bound)
open MeasuredAutomaticSearchTrial (work)
open MeasuredSearchCosts (setup setup_eq setup_mono query query_le)
open MeasuredCheckedCorridor (rounds)
open MeasuredCheckedPriceLoop (priceBudget perRound)
open MeasuredCheckedPriceRows (gainWidth gainBudget cellBudget queryBudget queryWidth updateBudget)
open BinaryEdgeFamilyArithmetic (sumBudget)
open BinaryVertexReductionArithmetic (aggregateWidth)

variable {n : ℕ}

theorem demand_count (A : Adjacency n) (w : Weights n) : (demands A w).length ≤ n*n := by
  unfold demands
  exact (List.length_filter_le ..).trans_eq (by simp [List.length_flatMap])

theorem arc_count (A : Adjacency n) (D : List (Edge n)) :
    (allowedCorridorArcs A D ∅).length ≤ n*n := by
  unfold allowedCorridorArcs
  exact (List.length_filter_le ..).trans ((List.length_filter_le ..).trans
    ((List.length_filter_le ..).trans_eq (by simp [RetainedTapeInput.allPairs])))

def candidates (A : Adjacency n) (w : Weights n) (m a : ℕ) : ℕ :=
  let B := corridorAdjacency A w a
  if n-1 ≤ 5*a then 0 else (allowedCorridorArcs B (demands B (processed (a*m) w)) ∅).length

theorem candidates_le (A : Adjacency n) (w : Weights n) (m a : ℕ) :
    candidates A w m a ≤ n*n := by
  simp only [candidates]
  split
  · exact Nat.zero_le _
  · exact arc_count ..

def field {R : Type*} [Semiring R] (x : R) :=
  let stored := x*x+1+x*x+x
  let step := 5*x+2*(x*(x*x))+(stored+x*(x*x)+5*x)+1
  stored+((x*x+1)*(step*roundCap x+stored+1)+5*x+1)+5*x

def extra {R : Type*} [Semiring R] (x : R) :=
  perTrial x + roundCap x*query x (field x) (x*x) + setup x (field x+1) (x*x) (x*x)

theorem extra_eval (p : Polynomial ℕ) (x : ℕ) : (extra p).eval x = extra (p.eval x) := by
  simp only [extra,MeasuredSearchCosts.query_eval,MeasuredSearchCosts.setup_eval,field,perTrial,
    MeasuredBinaryCorridorTrial.allowance,AutomaticBinaryScan.fieldCap,roundCap,depth,gainBudget,
    cellBudget,priceBudget,perRound,queryBudget,queryWidth,gainWidth,updateBudget,sumBudget,
    aggregateWidth,BinaryRawRational.budget,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_one]

private theorem separate (A : Adjacency n) (w : Weights n) (m a input cap : ℕ) :
    MeasuredBinaryCorridorTrial.budget A w a m input cap ≤
      MeasuredCheckedCorridor.budget A w a m input (n*n) +
      (MeasuredBinaryCorridorTrial.allowance n (MeasuredBinaryCorridorTrial.baseWidth n a m input)
        (rounds A w a m) + rounds A w a m * cap) := by
  unfold MeasuredBinaryCorridorTrial.budget MeasuredCheckedCorridor.budget
  simp only [Nat.mul_add]
  omega

theorem work_le {m a input x v : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input)
    (dim : n ≤ x) (pos : 0 < a) (inside : a ≤ n) (scale : m ≤ x) (fields : input ≤ x)
    (nodes : 2^(candidates A w m a+1) ≤ v) :
    work A w m a input ≤ MeasuredCheckedCorridor.budget A w a m input (n*n) + v*extra x := by
  have one : 1 ≤ v := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans nodes
  have count : rounds A w a m ≤ roundCap x := rounds_bound A w fit dim pos inside scale fields
  have price : MeasuredBinaryCorridorTrial.allowance n
      (MeasuredBinaryCorridorTrial.baseWidth n a m input) (rounds A w a m) ≤ v*perTrial x :=
    (allowance_mono dim (base_le dim inside scale fields) count).trans
      (Nat.le_mul_of_pos_left _ one)
  simp only [work,extra,Nat.mul_add v]
  split
  · unfold MeasuredBinaryCorridorTrial.budget
    exact Nat.add_le_add_left ((price.trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)) _
  · rename_i below
    let B := corridorAdjacency A w a
    let q := processed (a*m) w
    let d := (demands B q).length
    let r := (allowedCorridorArcs B (demands B q) ∅).length
    have cells := Nat.mul_le_mul dim dim
    have ds : d ≤ x*x := (demand_count B q).trans cells
    have rs : r ≤ x*x := (arc_count B _).trans cells
    have span : MeasuredCheckedCorridor.fieldCap A w a m input ≤ field x :=
      field_bound A w fit dim pos inside scale fields
    unfold MeasuredCheckedCorridor.fieldCap at span
    have enc : RationalClippedInputWidths.width (a*m) input ≤ field x := by omega
    have words : MeasuredCheckedCorridor.query A w a m input ≤ field x := by omega
    have start := setup_mono dim (Nat.add_le_add_right enc 1) ds rs
    have init := start.trans (Nat.le_mul_of_pos_left _ one)
    have room : 2^(r+1) ≤ v := by simpa only [candidates,below,ite_false] using nodes
    have fee := query_le dim words ds room one
    have total := (Nat.mul_le_mul count fee).trans_eq
      (Nat.mul_left_comm (roundCap x) v (query x (field x) (x*x)))
    rw [setup_eq,← Nat.add_assoc (MeasuredCheckedCorridor.budget _ _ _ _ _ _)]
    exact Nat.add_le_add ((separate ..).trans
      (Nat.add_le_add_left (Nat.add_le_add price total) _)) init

end DirectedFlowCutGap.MeasuredSearchTrialBudget
