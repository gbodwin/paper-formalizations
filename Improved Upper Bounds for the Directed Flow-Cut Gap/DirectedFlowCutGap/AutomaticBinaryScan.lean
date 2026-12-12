import DirectedFlowCutGap.MeasuredBinaryCorridorTrial
import DirectedFlowCutGap.AutomaticCheckedDraw

/-! Use retained binary prices throughout the graph-only scan. Share
the parsed graph and bound all added charges by the frame length. -/
namespace DirectedFlowCutGap.AutomaticBinaryScan

open scoped NNRat NNReal BigOperators
open BinaryArithmetic (Bits value_bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge)
open RationalTunableEdgeFamily (processed)
open RationalEdgeDecomposition (originalTotal)
open MeasuredRescaleWire (unpack unpackPaid unpackPaid_value)
open RationalCheckedFactorScan (scan)
open MeasuredCheckedFactorWire (Output safe exhaustive)
open MeasuredBinaryCorridorTrial (baseWidth allowance)
open RationalQuadraticCorridorGuard (corridorAdjacency)
open TotalMassClipping (multiplier multiplier_dimension)
open MeasuredCheckedPriceLoop (priceBudget perRound)
open MeasuredCheckedPriceRows (gainWidth gainBudget cellBudget queryBudget queryWidth updateBudget)
open MeasuredFactorBudget (depth)
open BinaryEdgeFamilyArithmetic (sumBudget)
open BinaryVertexReductionArithmetic (aggregateWidth)

def trial {n : ℕ} (A : Adjacency n) (w : Weights n) (m a : ℕ) :=
  MeasuredBinaryCorridorTrial.run A w a m
    (safe exhaustive n (corridorAdjacency A w a) (processed (a*m) w) (5*a))

def solve (source : Bits) : Option Output × ℕ :=
  let input := unpackPaid source
  match input.1 with
  | none => (none,input.2+2)
  | some ⟨n,(A,w)⟩ =>
    if 2 ≤ n ∧ 1 ≤ originalTotal A w then
      let found := scan (trial A w (multiplier A w)) n
      (found.1.map (fun pair => ⟨n,pair⟩),input.2+found.2+9)
    else (some ⟨n,(0,[∅])⟩,input.2+3)

private theorem scan_value {n : ℕ} (A : Adjacency n) (w : Weights n) (m t : ℕ) :
    (scan (trial A w m) t).1 = (scan (MeasuredCheckedFactorWire.trial A w m exhaustive) t).1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [scan]
    cases left : (scan (trial A w m) t).1 with
    | none =>
      simp only [← ih,left,trial,MeasuredBinaryCorridorTrial.run_value,MeasuredCheckedFactorWire.trial]
    | some x =>
      simp only [← ih,left]

theorem solve_value (source : Bits) : (solve source).1 = (AutomaticCheckedFamily.solve source).1 := by
  cases parsed : (unpackPaid source).1 with
  | none => simp only [solve,AutomaticCheckedFamily.solve,parsed]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    simp only [solve,AutomaticCheckedFamily.solve,parsed,MeasuredCheckedFactorWire.run,value_bits,
      TotalMassClipping.multiplier_pos,ite_true,scan_value]
    split <;> rfl

def fieldCap {R : Type*} [Semiring R] (x : R) : R :=
  x*x+1+x*x+x+x*(x*x)+5*x+2*(x*(x*x))

def roundCap {R : Type*} [Semiring R] (x : R) : R :=
  2*(x*x)*depth (x*(x*x)) (x*x*(x+2)+1)+1

private theorem small_size {n x : ℕ} (le : n ≤ x) : n.size ≤ x :=
  (Nat.size_le.mpr n.lt_two_pow_self).trans le

theorem base_le {n a m input x : ℕ} (dim : n ≤ x) (parameter : a ≤ n)
    (scale : m ≤ x) (fields : input ≤ x) :
    baseWidth n a m input ≤ fieldCap x := by
  have aa := parameter.trans dim
  have first := small_size (show a*m ≤ x*x by gcongr)
  have second := small_size (show n*(a*m) ≤ x*(x*x) by gcongr)
  have third := small_size (show 5*a ≤ 5*x by gcongr)
  have fourth := small_size (show 2*(n*(a*m)) ≤ 2*(x*(x*x)) by gcongr)
  unfold baseWidth RationalClippedInputWidths.width fieldCap
  gcongr

theorem allowance_mono {n B T x D U : ℕ} (dim : n ≤ x) (words : B ≤ D) (len : T ≤ U) :
    allowance n B T ≤ allowance x D U := by
  have gain : gainWidth B ≤ gainWidth D := by unfold gainWidth; gcongr
  have work : T*gainWidth B ≤ U*gainWidth D := Nat.mul_le_mul len gain
  have entry := Nat.add_le_add words work
  have w : queryWidth n (B+T*gainWidth B) ≤ queryWidth x (D+U*gainWidth D) := by
    unfold queryWidth
    gcongr
  have sums : sumBudget n (B+T*gainWidth B) ≤ sumBudget x (D+U*gainWidth D) := by
    unfold sumBudget BinaryRawRational.budget aggregateWidth
    gcongr
  have quoted : queryBudget n (B+T*gainWidth B) ≤ queryBudget x (D+U*gainWidth D) := by
    unfold queryBudget BinaryRawRational.budget
    gcongr
  have step : perRound n B T ≤ perRound x D U := by
    unfold perRound updateBudget BinaryRawRational.budget
    gcongr
  unfold allowance gainBudget priceBudget cellBudget BinaryRawRational.budget
  gcongr

def perTrial {R : Type*} [Semiring R] (x : R) := allowance x (fieldCap x) (roundCap x)

private theorem trial_paid {n a m input x : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input)
    (pos : 0 < a) (inside : a ≤ n) (dim : n ≤ x) (scale : m ≤ x) (fields : input ≤ x) :
    (trial A w m a).2 ≤ (MeasuredCheckedFactorWire.trial A w m exhaustive a).2 + perTrial x := by
  let oracle := safe exhaustive n (corridorAdjacency A w a) (processed (a*m) w) (5*a)
  have rounds : MeasuredCheckedCorridor.rounds A w a m ≤ roundCap x :=
    MeasuredFactorBudget.rounds_bound A w fit dim pos inside scale fields
  have cap := allowance_mono dim (base_le dim inside scale fields) rounds
  have price := (MeasuredBinaryCorridorTrial.trial_price_paid A w a m oracle fit).trans cap
  simp only [trial,MeasuredBinaryCorridorTrial.run,MeasuredBinaryCorridorTrial.trial_value,
    MeasuredCheckedFactorWire.trial]
  exact Nat.add_le_add_left price _

theorem scan_paid {n m input x : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input)
    (dim : n ≤ x) (scale : m ≤ x) (fields : input ≤ x) (t : ℕ) (inside : t ≤ n) :
    (scan (trial A w m) t).2 ≤
      (scan (MeasuredCheckedFactorWire.trial A w m exhaustive) t).2 + t*perTrial x := by
  induction t with
  | zero => simp [scan]
  | succ t ih =>
    have prev := ih (Nat.le_of_succ_le inside)
    have extra := trial_paid A w fit (Nat.succ_pos t) inside dim scale fields
    rw [Nat.succ_eq_add_one] at extra
    simp only [scan]
    cases prior : (scan (trial A w m) t).1 <;>
      simp only [← scan_value,prior,Nat.succ_mul] <;> omega

def extra {R : Type*} [Semiring R] (x : R) := x*perTrial (x+2*(x*x)+1)

open Polynomial in
noncomputable def extraPolynomial : Polynomial ℕ := extra X

theorem extra_eval (x : ℕ) : extraPolynomial.eval x = extra x := by
  simp only [extraPolynomial,extra,perTrial,allowance,fieldCap,roundCap,depth,gainBudget,
    cellBudget,priceBudget,perRound,queryBudget,queryWidth,gainWidth,updateBudget,sumBudget,
    aggregateWidth,BinaryRawRational.budget,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one]

theorem solve_paid (source : Bits) :
    (solve source).2 ≤ (AutomaticCheckedFamily.solve source).2 + extraPolynomial.eval source.length := by
  rw [extra_eval]
  cases parsed : (unpackPaid source).1 with
  | none => simp only [solve,AutomaticCheckedFamily.solve,parsed]; omega
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    obtain ⟨dim,fit⟩ := MeasuredRescaleWire.unpack_fields ((unpackPaid_value source).symm.trans parsed)
    simp only [solve,AutomaticCheckedFamily.solve,parsed]
    split
    · rename_i valid
      let x := source.length+2*(source.length*source.length)+1
      have span : source.length ≤ x := by unfold x; omega
      have scale : multiplier A w ≤ x := by
        refine (multiplier_dimension A w valid.2 (by omega)).trans
          ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul dim dim)).trans ?_)
        unfold x
        omega
      have paid := scan_paid A w fit (dim.trans span) scale span n le_rfl
      have total : n*perTrial x ≤ extra source.length := Nat.mul_le_mul_right _ dim
      simp only [MeasuredCheckedFactorWire.run,parsed,value_bits,TotalMassClipping.multiplier_pos,ite_true]
      omega
    · omega

end DirectedFlowCutGap.AutomaticBinaryScan
