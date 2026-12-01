import DirectedFlowCutGap.BinaryNaturalOperations
import DirectedFlowCutGap.EncodedEdgeSolver
import DirectedFlowCutGap.BinaryBoundedSampler
import DirectedFlowCutGap.MachineRoundDrawBound
import DirectedFlowCutGap.MachineNaturalSize
import DirectedFlowCutGap.MachineNaturalProduct
import DirectedFlowCutGap.MachineNaturalSum

/-! Compute the amplification parameters and the draw bound used by the
original input solvers, charging each binary operation. -/
namespace DirectedFlowCutGap.BinarySolverOuterControls

open BinaryNaturalOperations (size_le_self)
open BinaryNaturalOperations (add mul)
open EncodedVertexAmplification (confidenceExponent roundDrawBound)

structure Controls where
  draws : ℕ
  extra : ℕ
  confidence : ℕ
  paid : ℕ

private theorem size_width (n : ℕ) : max 1 n.size=FairBitWords.width n := by
  by_cases h : 0<n
  · rw [BinaryBoundedSampler.size_eq_width h,max_eq_right]
    exact FairBitWords.width_pos n
  · have zero : n=0 := by omega
    subst n
    decide

private def draws (m : ℕ) : ℕ × ℕ :=
  let square := mul m m
  let vertices := mul 4 square.1
  let network := mul 6 vertices.1
  let pair := mul network.1 network.1
  let cube := mul pair.1 network.1
  let repeats := add cube.1 2
  let scan := mul 2 pair.1
  let all := mul repeats.1 scan.1
  (all.1,square.2+vertices.2+network.2+pair.2+cube.2+repeats.2+scan.2+all.2)

private theorem draws_value (m : ℕ) : (draws m).1=roundDrawBound m := by
  simp only [draws,BinaryNaturalOperations.mul_value,BinaryNaturalOperations.add_value,
    roundDrawBound,EncodedUniformRounding.drawBound]
  ring

private def paddedDimension (n width : ℕ) : ℕ × ℕ :=
  let endpoints := mul 2 n
  let layers := add width 3
  let vertices := mul endpoints.1 layers.1
  (vertices.1,endpoints.2+layers.2+vertices.2)

private theorem padded_value (n : ℕ) :
    (paddedDimension n (max 1 n.size)).1=2*n*(Nat.log2 n+4) := by
  simp only [paddedDimension,BinaryNaturalOperations.mul_value,BinaryNaturalOperations.add_value,
    size_width,FairBitWords.width]

private def prepare (n κ : ℕ) (useLine : Bool) : Controls :=
  let count := BinaryNaturalOperations.width n
  let width := max 1 count.1
  let dim := if useLine then paddedDimension n width else (n,0)
  let exponent := mul width κ
  let trials := add exponent.1 1
  let bound := draws dim.1
  ⟨bound.1,exponent.1,trials.1,count.2+dim.2+exponent.2+trials.2+bound.2+12⟩

def vertex (n κ : ℕ) : Controls := prepare n κ false

def edge (n κ : ℕ) : Controls := prepare n κ true

@[simp] theorem vertex_draws (n κ : ℕ) : (vertex n κ).draws=roundDrawBound n := by
  unfold vertex prepare
  dsimp only
  rw [ite_eq_right (by decide : ¬ false = true),draws_value]

@[simp] theorem edge_draws (n κ : ℕ) : (edge n κ).draws=EncodedEdgeSolver.drawBound n := by
  unfold edge prepare
  dsimp only
  rw [ite_eq_left (rfl : true = true),draws_value,BinaryNaturalOperations.width_value,padded_value]
  rfl

private theorem extras (n κ : ℕ) (useLine : Bool) :
    (prepare n κ useLine).extra=confidenceExponent n κ := by
  have changeWidth : max 1 (max 1 n).size = max 1 n.size := by
    by_cases h : 1 ≤ n
    · rw [max_eq_right h]
    · have eq : n=0 := by omega
      subst n
      decide
  simp only [prepare,BinaryNaturalOperations.width_value,BinaryNaturalOperations.mul_value,
    confidenceExponent,← size_width,changeWidth]

@[simp] theorem vertex_extra (n κ : ℕ) : (vertex n κ).extra=confidenceExponent n κ := extras n κ false

@[simp] theorem edge_extra (n κ : ℕ) : (edge n κ).extra=confidenceExponent n κ := extras n κ true

private theorem confidence (n κ : ℕ) (useLine : Bool) :
    (prepare n κ useLine).confidence=confidenceExponent n κ+1 := by
  have same : (prepare n κ useLine).confidence=(prepare n κ useLine).extra+1 := by
    simp only [prepare,BinaryNaturalOperations.add_value]
  exact same.trans (congrArg (·+1) (extras n κ useLine))

@[simp] theorem vertex_confidence (n κ : ℕ) : (vertex n κ).confidence=confidenceExponent n κ+1 :=
  confidence n κ false

@[simp] theorem edge_confidence (n κ : ℕ) : (edge n κ).confidence=confidenceExponent n κ+1 :=
  confidence n κ true

private def paidWidth {R : Type*} [Semiring R] (m : R) : R :=
  let q := 24*(m+1)^2
  q^3+2*q^2+q+m+8

private def drawsBudget {R : Type*} [Semiring R] (m : R) : R :=
  8*(BinaryRawRational.budget (paidWidth m)+4)

private theorem draws_paid (m : ℕ) : (draws m).2 ≤ drawsBudget m := by
  let q := 24*(m+1)^2
  let W := paidWidth m
  let s := mul m m
  let vertices := mul 4 s.1
  let a := mul 6 vertices.1
  let b := mul a.1 a.1
  let c := mul b.1 a.1
  let u := add c.1 2
  let v := mul 2 b.1
  have square : m*m ≤ (m+1)^2 := by rw [pow_two]; gcongr <;> omega
  have verticesValue : vertices.1=4*(m*m) := by simp only [vertices,s,BinaryNaturalOperations.mul_value]
  have asize : a.1 ≤ q := by
    rw [show a.1=6*vertices.1 from BinaryNaturalOperations.mul_value ..,verticesValue]
    unfold q
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left 24 square
  have sSize : s.1 ≤ q := by
    rw [show s.1=m*m from BinaryNaturalOperations.mul_value ..]
    exact square.trans (le_mul_of_one_le_left (Nat.zero_le _) (by decide))
  have vSize : vertices.1 ≤ q := by
    rw [verticesValue]
    exact (Nat.mul_le_mul_left 4 square).trans (Nat.mul_le_mul_right _ (by decide))
  have bSize : b.1 ≤ q^2 := by
    rw [show b.1=a.1*a.1 from BinaryNaturalOperations.mul_value ..,pow_two]
    exact Nat.mul_le_mul asize asize
  have cSize : c.1 ≤ q^3 := by
    rw [show c.1=b.1*a.1 from BinaryNaturalOperations.mul_value ..,pow_succ]
    exact Nat.mul_le_mul bSize asize
  have uSize : u.1 ≤ q^3+2 := by
    rw [show u.1=c.1+2 from BinaryNaturalOperations.add_value ..]
    exact Nat.add_le_add_right cSize _
  have vBound : v.1 ≤ 2*q^2 := by
    rw [show v.1=2*b.1 from BinaryNaturalOperations.mul_value ..]
    exact Nat.mul_le_mul_left _ bSize
  have mBound : m ≤ W := by change m ≤ q^3+2*q^2+q+m+8; omega
  have qBound : q ≤ W := by change q ≤ q^3+2*q^2+q+m+8; omega
  have q2 : q^2 ≤ W := by change q^2 ≤ q^3+2*q^2+q+m+8; omega
  have q3 : q^3+2 ≤ W := by change q^3+2 ≤ q^3+2*q^2+q+m+8; omega
  have pairBound : 2*q^2 ≤ W := by change 2*q^2 ≤ q^3+2*q^2+q+m+8; omega
  have small : ∀ (x : ℕ), x ≤ 6 → x.size ≤ W := by
    intro x h
    apply (size_le_self _).trans
    change x ≤ q^3+2*q^2+q+m+8
    omega
  have sq := BinaryNaturalOperations.mul_paid ((size_le_self _).trans mBound) ((size_le_self _).trans mBound)
  have p2 := BinaryNaturalOperations.mul_paid (small 4 (by decide)) ((size_le_self _).trans (sSize.trans qBound))
  have p3 := BinaryNaturalOperations.mul_paid (small 6 le_rfl) ((size_le_self _).trans (vSize.trans qBound))
  have p4 := BinaryNaturalOperations.mul_paid ((size_le_self _).trans (asize.trans qBound)) ((size_le_self _).trans (asize.trans qBound))
  have p5 := BinaryNaturalOperations.mul_paid ((size_le_self _).trans (bSize.trans q2)) ((size_le_self _).trans (asize.trans qBound))
  have p6 := BinaryNaturalOperations.add_paid ((size_le_self _).trans (cSize.trans (by omega))) (small 2 (by decide))
  have p7 := BinaryNaturalOperations.mul_paid (small 2 (by decide)) ((size_le_self _).trans (bSize.trans q2))
  have p8 := BinaryNaturalOperations.mul_paid ((size_le_self _).trans (uSize.trans q3))
    ((size_le_self _).trans (vBound.trans pairBound))
  change s.2+vertices.2+a.2+b.2+c.2+u.2+v.2+(mul u.1 v.1).2 ≤ 8*(BinaryRawRational.budget W+4)
  change s.2 ≤ _ at sq
  change vertices.2 ≤ _ at p2
  change a.2 ≤ _ at p3
  change b.2 ≤ _ at p4
  change c.2 ≤ _ at p5
  change u.2 ≤ _ at p6
  change v.2 ≤ _ at p7
  omega

private def sizeBound {R : Type*} [Semiring R] (n κ : R) : R :=
  (n+1)*(κ+1)+2*n+κ+n+8

def budget {R : Type*} [Semiring R] (n κ : R) : R :=
  drawsBudget (2*n*(n+4)+n)+5*(BinaryRawRational.budget (sizeBound n κ)+4)+24*(n+1)^2+16

private theorem draws_mono {u v : ℕ} (h : u ≤ v) : drawsBudget u ≤ drawsBudget v := by
  unfold drawsBudget paidWidth BinaryRawRational.budget
  dsimp only
  gcongr

theorem budget_mono {n m κ c : ℕ} (hn : n ≤ m) (hc : κ ≤ c) : budget n κ ≤ budget m c := by
  unfold budget drawsBudget paidWidth BinaryRawRational.budget sizeBound
  dsimp only
  gcongr

open Polynomial in
theorem budget_eval (a b : Polynomial ℕ) (x : ℕ) : (budget a b).eval x=budget (a.eval x) (b.eval x) := by
  simp only [budget,drawsBudget,paidWidth,sizeBound,BinaryRawRational.budget,eval_mul,eval_add,eval_ofNat,eval_pow,eval_one]

private theorem prepare_paid (n κ : ℕ) (useLine : Bool) : (prepare n κ useLine).paid ≤ budget n κ := by
  let W := sizeBound n κ
  let c := BinaryNaturalOperations.width n
  let w := max 1 c.1
  let x := mul w κ
  let y := add x.1 1
  let dim := if useLine then paddedDimension n w else (n,0)
  have wl : w ≤ n+1 := max_le (by omega) ((BinaryNaturalOperations.width_value _).trans_le ((size_le_self _).trans (by omega)))
  have wW : w ≤ W := wl.trans (by unfold W sizeBound; omega)
  have kW : κ ≤ W := by unfold W sizeBound; omega
  have nW : n ≤ W := by unfold W sizeBound; omega
  have oW : 1 ≤ W := by unfold W sizeBound; omega
  have ex : x.1 ≤ (n+1)*κ := (BinaryNaturalOperations.mul_value _ _).trans_le (Nat.mul_le_mul_right _ wl)
  have exW : x.1 ≤ W := by
    apply ex.trans
    have h := Nat.mul_le_mul_left (n+1) (show κ ≤ κ+1 by omega)
    unfold W sizeBound
    omega
  have hcost : c.2 ≤ 24*(n+1)^2+4 := BinaryNaturalOperations.width_paid (size_le_self _)
  have ecost : x.2 ≤ BinaryRawRational.budget W+4 :=
    BinaryNaturalOperations.mul_paid ((size_le_self _).trans wW) ((size_le_self _).trans kW)
  have ycost : y.2 ≤ BinaryRawRational.budget W+4 :=
    BinaryNaturalOperations.add_paid ((size_le_self _).trans exW) ((size_le_self _).trans oW)
  have dimMagnitude : dim.1 ≤ 2*n*(n+4)+n := by
    cases useLine
    · change n ≤ _
      omega
    · change (paddedDimension n (max 1 c.1)).1 ≤ _
      rw [show c.1=n.size from BinaryNaturalOperations.width_value _,padded_value]
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_self _) _)).trans (Nat.le_add_right ..)
  have dimCost : dim.2 ≤ 3*(BinaryRawRational.budget W+4) := by
    cases useLine
    · exact Nat.zero_le _
    · let first := mul 2 n
      let second := add w 3
      have h2 : 2 ≤ W := by unfold W sizeBound; omega
      have h3 : 3 ≤ W := by unfold W sizeBound; omega
      have a : first.1 ≤ W := (BinaryNaturalOperations.mul_value ..).trans_le (by unfold W sizeBound; omega)
      have b : second.1 ≤ W := (BinaryNaturalOperations.add_value ..).trans_le (by unfold W sizeBound; omega)
      have pa : first.2 ≤ BinaryRawRational.budget W+4 :=
        BinaryNaturalOperations.mul_paid ((size_le_self 2).trans h2) ((size_le_self _).trans nW)
      have pb : second.2 ≤ BinaryRawRational.budget W+4 :=
        BinaryNaturalOperations.add_paid ((size_le_self _).trans wW) ((size_le_self 3).trans h3)
      have pc := BinaryNaturalOperations.mul_paid ((size_le_self _).trans a) ((size_le_self _).trans b)
      change first.2+second.2+(mul first.1 second.1).2 ≤ _
      omega
  have d := (draws_paid dim.1).trans (draws_mono dimMagnitude)
  change c.2+dim.2+x.2+y.2+(draws dim.1).2+12 ≤ budget n κ
  unfold budget
  change _ ≤ drawsBudget (2*n*(n+4)+n)+5*(BinaryRawRational.budget W+4)+24*(n+1)^2+16
  omega

theorem vertex_paid (n κ : ℕ) : (vertex n κ).paid ≤ budget n κ := prepare_paid n κ false

theorem edge_paid (n κ : ℕ) : (edge n κ).paid ≤ budget n κ := prepare_paid n κ true

attribute [irreducible] vertex edge

@[inline] private def assembleControls (size draw : ℕ → ℕ × ℕ)
    (pad product sum : ℕ → ℕ → ℕ × ℕ) (n κ : ℕ) (useLine : Bool) : Controls :=
  let count := size n
  let width := max 1 count.1
  let dimension := if useLine then pad n width else (n,0)
  let exponent := product width κ
  let trials := sum exponent.1 1
  let bound := draw dimension.1
  ⟨bound.1,exponent.1,trials.1,count.2+dimension.2+exponent.2+trials.2+bound.2+12⟩

private theorem assembleControls_values (sizeA sizeB draw : ℕ → ℕ × ℕ)
    (padA padB productA productB sumA sumB : ℕ → ℕ → ℕ × ℕ)
    (sizeValue : ∀ n, (sizeA n).1 = (sizeB n).1)
    (padValue : ∀ n width, (padA n width).1 = (padB n width).1)
    (productValue : ∀ u v, (productA u v).1 = (productB u v).1)
    (sumValue : ∀ u v, (sumA u v).1 = (sumB u v).1)
    (n κ : ℕ) (useLine : Bool) :
    let a := assembleControls sizeA draw padA productA sumA n κ useLine
    let b := assembleControls sizeB draw padB productB sumB n κ useLine
    a.draws = b.draws ∧ a.extra = b.extra ∧ a.confidence = b.confidence := by
  let widthA := max 1 (sizeA n).1
  let widthB := max 1 (sizeB n).1
  let dimensionA := (if useLine then padA n widthA else (n,0)).1
  let dimensionB := (if useLine then padB n widthB else (n,0)).1
  let exponentA := (productA widthA κ).1
  let exponentB := (productB widthB κ).1
  have widths : widthA = widthB := congrArg (max 1) (sizeValue n)
  have dimensions : dimensionA = dimensionB := by
    dsimp only [dimensionA,dimensionB]
    cases useLine
    · simp only [Bool.false_eq_true,ite_false]
    · simp only [ite_true]
      exact (padValue n widthA).trans (congrArg (fun width => (padB n width).1) widths)
  have exponents : exponentA = exponentB :=
    (productValue widthA κ).trans (congrArg (fun width => (productB width κ).1) widths)
  have trials : (sumA exponentA 1).1 = (sumB exponentB 1).1 :=
    (sumValue exponentA 1).trans (congrArg (fun exponent => (sumB exponent 1).1) exponents)
  change (draw dimensionA).1 = (draw dimensionB).1 ∧ exponentA = exponentB ∧
    (sumA exponentA 1).1 = (sumB exponentB 1).1
  exact ⟨congrArg (fun dimension => (draw dimension).1) dimensions,exponents,trials⟩

private def prepareWithMachineDraws (n κ : ℕ) (useLine : Bool) : Controls :=
  assembleControls BinaryNaturalOperations.width MachineRoundDrawBound.runNat paddedDimension mul add n κ useLine

def vertexWithMachineDraws (n κ : ℕ) : Controls := prepareWithMachineDraws n κ false
def edgeWithMachineDraws (n κ : ℕ) : Controls := prepareWithMachineDraws n κ true

private theorem prepareWithMachineDraws_values (n κ : ℕ) (useLine : Bool) :
    let previous := prepare n κ useLine
    let current := prepareWithMachineDraws n κ useLine
    current.draws = previous.draws ∧ current.extra = previous.extra ∧ current.confidence = previous.confidence := by
  simp only [prepare,prepareWithMachineDraws,assembleControls,draws_value,(MachineRoundDrawBound.runNat_spec _).1,true_and]

set_option maxHeartbeats 1200000 in
theorem vertexWithMachineDraws_values (n κ : ℕ) :
    let previous := vertex n κ
    let current := vertexWithMachineDraws n κ
    current.draws = previous.draws ∧ current.extra = previous.extra ∧ current.confidence = previous.confidence := by
  unfold vertexWithMachineDraws vertex
  exact prepareWithMachineDraws_values n κ false

set_option maxHeartbeats 1200000 in
theorem edgeWithMachineDraws_values (n κ : ℕ) :
    let previous := edge n κ
    let current := edgeWithMachineDraws n κ
    current.draws = previous.draws ∧ current.extra = previous.extra ∧ current.confidence = previous.confidence := by
  unfold edgeWithMachineDraws edge
  exact prepareWithMachineDraws_values n κ true

def machineDrawsExtra {R : Type*} [Semiring R] (n : R) : R :=
  MachineRoundDrawBound.naturalBudget (2*n*(n+4)+n)

open Polynomial in
theorem machineDrawsExtra_eval (n : Polynomial ℕ) (x : ℕ) :
    (machineDrawsExtra n).eval x = machineDrawsExtra (n.eval x) := by
  simp only [machineDrawsExtra,MachineRoundDrawBound.naturalBudget_eval,eval_add,eval_mul,eval_ofNat]

theorem machineDrawsExtra_mono {n m : ℕ} (fits : n ≤ m) :
    machineDrawsExtra n ≤ machineDrawsExtra m := by
  unfold machineDrawsExtra
  apply MachineRoundDrawBound.naturalBudget_mono
  gcongr

private theorem prepareWithMachineDraws_paid (n κ : ℕ) (useLine : Bool) :
    (prepareWithMachineDraws n κ useLine).paid ≤ (prepare n κ useLine).paid+machineDrawsExtra n := by
  let c := BinaryNaturalOperations.width n
  let width := max 1 c.1
  let dimension := if useLine then paddedDimension n width else (n,0)
  let x := mul width κ
  let y := add x.1 1
  have dimensionValue : dimension.1 ≤ 2*n*(n+4)+n := by
    cases useLine
    · change n ≤ _
      exact Nat.le_add_left _ _
    · change (paddedDimension n (max 1 c.1)).1 ≤ _
      rw [show c.1=n.size from BinaryNaturalOperations.width_value _,padded_value]
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_self _) _)).trans (Nat.le_add_right ..)
  have narrowed := MachineRoundDrawBound.naturalBudget_mono ((size_le_self dimension.1).trans dimensionValue)
  have paid := (MachineRoundDrawBound.runNat_spec dimension.1).2.trans narrowed
  change c.2+dimension.2+x.2+y.2+(MachineRoundDrawBound.runNat dimension.1).2+12 ≤
    (c.2+dimension.2+x.2+y.2+(draws dimension.1).2+12)+machineDrawsExtra n
  change _ ≤ machineDrawsExtra n at paid
  omega

set_option maxHeartbeats 1200000 in
theorem vertexWithMachineDraws_paid (n κ : ℕ) :
    (vertexWithMachineDraws n κ).paid ≤ (vertex n κ).paid+machineDrawsExtra n := by
  unfold vertexWithMachineDraws vertex
  exact prepareWithMachineDraws_paid n κ false

set_option maxHeartbeats 1200000 in
theorem edgeWithMachineDraws_paid (n κ : ℕ) :
    (edgeWithMachineDraws n κ).paid ≤ (edge n κ).paid+machineDrawsExtra n := by
  unfold edgeWithMachineDraws edge
  exact prepareWithMachineDraws_paid n κ true

private def productWidth {R : Type*} [Semiring R] (n κ : R) : R := 4*(n+κ+2)
private def sumWidth {R : Type*} [Semiring R] (n κ : R) : R := 4*(n+κ+2)^2

private def paddedMachineDimension (n width : ℕ) : ℕ × ℕ :=
  let endpoints := MachineNaturalProduct.runNat 2 n
  let layers := MachineNaturalSum.runNat width 3
  let final := MachineNaturalProduct.runNat endpoints.1 layers.1
  (final.1,endpoints.2+layers.2+final.2)

private theorem paddedMachine_values (n width : ℕ) :
    (paddedMachineDimension n width).1 = (paddedDimension n width).1 := by
  simp only [paddedMachineDimension,paddedDimension,(MachineNaturalProduct.runNat_spec _ _).1,
    (MachineNaturalSum.runNat_spec _ _).1,BinaryNaturalOperations.mul_value,BinaryNaturalOperations.add_value]

private theorem productSizeWidths (n width κ : ℕ) (fits : width ≤ n+1) :
    (2 : ℕ).size+n.size ≤ productWidth n κ ∧ (2*n).size+(width+3).size ≤ productWidth n κ := by
  have first := size_le_self 2
  have second := size_le_self n
  have third := size_le_self (2*n)
  have fourth := size_le_self (width+3)
  unfold productWidth
  exact ⟨by omega,by omega⟩

private theorem widthPlusThree_fits (n width κ : ℕ) (fits : width ≤ n+1) :
    width.size+(3 : ℕ).size ≤ sumWidth n κ := by
  have w := size_le_self width
  have three := size_le_self 3
  let m := n+κ+2
  have square : m ≤ m^2 := by nlinarith
  change _ ≤ 4*m^2
  dsimp only [m] at *
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
private theorem paddedMachine_paid (n width κ : ℕ) (fits : width ≤ n+1) :
    (paddedMachineDimension n width).2 ≤ (paddedDimension n width).2+
      2*MachineNaturalProduct.naturalBudget (productWidth n κ)+MachineNaturalSum.naturalBudget (sumWidth n κ) := by
  let endpoints := MachineNaturalProduct.runNat 2 n
  let retained := mul 2 n
  let layers := MachineNaturalSum.runNat width 3
  let oldLayers := add width 3
  let result := MachineNaturalProduct.runNat endpoints.1 layers.1
  let baseline := mul retained.1 oldLayers.1
  let P := productWidth n κ
  let S := sumWidth n κ
  have e : endpoints.1 = 2*n := (MachineNaturalProduct.runNat_spec 2 n).1
  have l : layers.1 = width+3 := (MachineNaturalSum.runNat_spec width 3).1
  obtain ⟨firstWidth,lastWidth⟩ := productSizeWidths n width κ fits
  have finalWidth : endpoints.1.size+layers.1.size ≤ P := by
    rw [e,l]
    exact lastWidth
  have paidFirst := (MachineNaturalProduct.runNat_spec 2 n).2.trans (MachineNaturalProduct.naturalBudget_mono firstWidth)
  have paidLayers := (MachineNaturalSum.runNat_spec width 3).2.trans
    (MachineNaturalSum.naturalBudget_mono (widthPlusThree_fits n width κ fits))
  have paidFinal := (MachineNaturalProduct.runNat_spec endpoints.1 layers.1).2.trans (MachineNaturalProduct.naturalBudget_mono finalWidth)
  change endpoints.2 ≤ MachineNaturalProduct.naturalBudget P at paidFirst
  change layers.2 ≤ MachineNaturalSum.naturalBudget S at paidLayers
  change result.2 ≤ MachineNaturalProduct.naturalBudget P at paidFinal
  change endpoints.2+layers.2+result.2 ≤
    retained.2+oldLayers.2+baseline.2+2*MachineNaturalProduct.naturalBudget P+MachineNaturalSum.naturalBudget S
  omega

private def prepareWithMachineArithmetic (n κ : ℕ) (useLine : Bool) : Controls :=
  assembleControls MachineNaturalSize.runNat MachineRoundDrawBound.runNat paddedMachineDimension
    MachineNaturalProduct.runNat MachineNaturalSum.runNat n κ useLine

def vertexWithMachineArithmetic (n κ : ℕ) : Controls := prepareWithMachineArithmetic n κ false
def edgeWithMachineArithmetic (n κ : ℕ) : Controls := prepareWithMachineArithmetic n κ true

attribute [local irreducible] paddedMachineDimension paddedDimension in
private theorem preparedDimension_same (n width : ℕ) (useLine : Bool) :
    (if useLine then paddedMachineDimension n width else (n,0)).1 =
      (if useLine then paddedDimension n width else (n,0)).1 := by
  cases useLine
  · simp only [Bool.false_eq_true,ite_false]
  · simpa only [ite_true] using paddedMachine_values n width

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem prepareWithMachineArithmetic_values (n κ : ℕ) (useLine : Bool) :
    let previous := prepareWithMachineDraws n κ useLine
    let current := prepareWithMachineArithmetic n κ useLine
    current.draws = previous.draws ∧ current.extra = previous.extra ∧ current.confidence = previous.confidence := by
  unfold prepareWithMachineArithmetic prepareWithMachineDraws
  exact assembleControls_values MachineNaturalSize.runNat BinaryNaturalOperations.width MachineRoundDrawBound.runNat
    paddedMachineDimension paddedDimension MachineNaturalProduct.runNat mul MachineNaturalSum.runNat add
    (fun m => (MachineNaturalSize.runNat_spec m).1.trans (BinaryNaturalOperations.width_value m).symm)
    paddedMachine_values
    (fun u v => (MachineNaturalProduct.runNat_spec u v).1.trans (BinaryNaturalOperations.mul_value u v).symm)
    (fun u v => (MachineNaturalSum.runNat_spec u v).1.trans (BinaryNaturalOperations.add_value u v).symm)
    n κ useLine

def machineArithmeticExtra {R : Type*} [Semiring R] (n κ : R) : R :=
  MachineNaturalSize.naturalBudget n+3*MachineNaturalProduct.naturalBudget (productWidth n κ)+
    2*MachineNaturalSum.naturalBudget (sumWidth n κ)

open Polynomial in
theorem machineArithmeticExtra_eval (n κ : Polynomial ℕ) (x : ℕ) :
    (machineArithmeticExtra n κ).eval x = machineArithmeticExtra (n.eval x) (κ.eval x) := by
  simp only [machineArithmeticExtra,MachineNaturalSize.naturalBudget_eval,MachineNaturalProduct.naturalBudget_eval,
    MachineNaturalSum.naturalBudget_eval,productWidth,sumWidth,eval_add,eval_mul,eval_pow,eval_ofNat]

attribute [local gcongr] MachineNaturalSize.naturalBudget_mono MachineNaturalProduct.naturalBudget_mono
  MachineNaturalSum.naturalBudget_mono in
theorem machineArithmeticExtra_mono {n N κ K : ℕ} (dimension : n ≤ N) (confidence : κ ≤ K) :
    machineArithmeticExtra n κ ≤ machineArithmeticExtra N K := by
  unfold machineArithmeticExtra productWidth sumWidth
  gcongr

private theorem confidenceWord_fits (n width κ : ℕ) (fits : width ≤ n+1) :
    (width*κ).size+(1 : ℕ).size ≤ sumWidth n κ := by
  let m := n+κ+2
  have w : width ≤ m := by dsimp only [m]; omega
  have k : κ ≤ m := by dsimp only [m]; omega
  have product : width*κ ≤ m^2 := by rw [pow_two]; exact Nat.mul_le_mul w k
  have count := size_le_self (width*κ)
  have one := size_le_self 1
  have oneM : 1 ≤ m := by dsimp only [m]; omega
  have room : 1 ≤ m^2 := by
    simpa only [pow_two,Nat.one_mul] using (Nat.mul_le_mul oneM oneM)
  change _ ≤ 4*m^2
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
private theorem prepareWithMachineArithmetic_paid (n κ : ℕ) (useLine : Bool) :
    (prepareWithMachineArithmetic n κ useLine).paid ≤
      (prepareWithMachineDraws n κ useLine).paid+machineArithmeticExtra n κ := by
  let beforeCount := BinaryNaturalOperations.width n
  let currentCount := MachineNaturalSize.runNat n
  let w := max 1 n.size
  let priorDimension := if useLine then paddedDimension n w else (n,0)
  let actualDimension := if useLine then paddedMachineDimension n w else (n,0)
  let previousExponent := mul w κ
  let actualExponent := MachineNaturalProduct.runNat w κ
  let actualTrials := MachineNaturalSum.runNat actualExponent.1 1
  let priorTrials := add previousExponent.1 1
  let P := productWidth n κ
  let S := sumWidth n κ
  have countValue : currentCount.1 = n.size := (MachineNaturalSize.runNat_spec n).1
  have priorCountValue : beforeCount.1 = n.size := BinaryNaturalOperations.width_value n
  have width : w ≤ n+1 := max_le (by omega) ((size_le_self n).trans (Nat.le_succ _))
  have dimensionValue : actualDimension.1 = priorDimension.1 := preparedDimension_same n w useLine
  have expValue : actualExponent.1 = w*κ := (MachineNaturalProduct.runNat_spec w κ).1
  have dimensionCost : actualDimension.2 ≤ priorDimension.2+
      2*MachineNaturalProduct.naturalBudget P+MachineNaturalSum.naturalBudget S := by
    cases useLine
    · exact Nat.zero_le _
    · exact paddedMachine_paid n w κ width
  have setup := (MachineNaturalSize.runNat_spec n).2.trans (MachineNaturalSize.naturalBudget_mono (size_le_self n))
  have expWidth : w.size+κ.size ≤ P := by
    have w1 := size_le_self w
    have k := size_le_self κ
    simp only [P,productWidth]
    omega
  have expCost := (MachineNaturalProduct.runNat_spec w κ).2.trans (MachineNaturalProduct.naturalBudget_mono expWidth)
  have trialsWidth : actualExponent.1.size+(1 : ℕ).size ≤ S := by
    rw [expValue]
    exact confidenceWord_fits n w κ width
  have trialsCost := (MachineNaturalSum.runNat_spec actualExponent.1 1).2.trans
    (MachineNaturalSum.naturalBudget_mono trialsWidth)
  change currentCount.2 ≤ MachineNaturalSize.naturalBudget n at setup
  change actualExponent.2 ≤ MachineNaturalProduct.naturalBudget P at expCost
  change actualTrials.2 ≤ MachineNaturalSum.naturalBudget S at trialsCost
  unfold prepareWithMachineArithmetic prepareWithMachineDraws
  change currentCount.2+(if useLine then paddedMachineDimension n (max 1 currentCount.1) else (n,0)).2+
      (MachineNaturalProduct.runNat (max 1 currentCount.1) κ).2+
      (MachineNaturalSum.runNat (MachineNaturalProduct.runNat (max 1 currentCount.1) κ).1 1).2+
      (MachineRoundDrawBound.runNat (if useLine then paddedMachineDimension n (max 1 currentCount.1) else (n,0)).1).2+12 ≤
    beforeCount.2+(if useLine then paddedDimension n (max 1 beforeCount.1) else (n,0)).2+
      (mul (max 1 beforeCount.1) κ).2+(add (mul (max 1 beforeCount.1) κ).1 1).2+
      (MachineRoundDrawBound.runNat (if useLine then paddedDimension n (max 1 beforeCount.1) else (n,0)).1).2+12+
        machineArithmeticExtra n κ
  rw [countValue,priorCountValue]
  change currentCount.2+actualDimension.2+actualExponent.2+actualTrials.2+
      (MachineRoundDrawBound.runNat actualDimension.1).2+12 ≤
    beforeCount.2+priorDimension.2+previousExponent.2+priorTrials.2+
      (MachineRoundDrawBound.runNat priorDimension.1).2+12+
      (MachineNaturalSize.naturalBudget n+3*MachineNaturalProduct.naturalBudget P+2*MachineNaturalSum.naturalBudget S)
  rw [dimensionValue]
  omega

set_option maxHeartbeats 1000000 in
theorem vertexWithMachineArithmetic_refines (n κ : ℕ) :
    let before := vertexWithMachineDraws n κ
    let after := vertexWithMachineArithmetic n κ
    after.draws = before.draws ∧ after.extra = before.extra ∧ after.confidence = before.confidence ∧
      after.paid ≤ before.paid+machineArithmeticExtra n κ := by
  obtain ⟨a,b,c⟩ := prepareWithMachineArithmetic_values n κ false
  unfold vertexWithMachineDraws vertexWithMachineArithmetic
  exact ⟨a,b,c,prepareWithMachineArithmetic_paid n κ false⟩

set_option maxHeartbeats 1000000 in
theorem edgeWithMachineArithmetic_refines (n κ : ℕ) :
    let before := edgeWithMachineDraws n κ
    let after := edgeWithMachineArithmetic n κ
    after.draws = before.draws ∧ after.extra = before.extra ∧ after.confidence = before.confidence ∧
      after.paid ≤ before.paid+machineArithmeticExtra n κ := by
  obtain ⟨a,b,c⟩ := prepareWithMachineArithmetic_values n κ true
  unfold edgeWithMachineDraws edgeWithMachineArithmetic
  exact ⟨a,b,c,prepareWithMachineArithmetic_paid n κ true⟩

end DirectedFlowCutGap.BinarySolverOuterControls
