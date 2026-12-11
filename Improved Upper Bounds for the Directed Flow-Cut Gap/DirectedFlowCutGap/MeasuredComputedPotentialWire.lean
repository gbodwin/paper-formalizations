import DirectedFlowCutGap.MeasuredPotentialPeriod
import DirectedFlowCutGap.ComputedPotentialWire
import DirectedFlowCutGap.BinaryDivision
import DirectedFlowCutGap.BinaryNaturalView

/-! Decode the source and perform common-period scaling with charged binary
arithmetic before handing the scaled lengths to the potential search. -/
namespace DirectedFlowCutGap.MeasuredComputedPotentialWire

open scoped BigOperators
open BinaryArithmetic
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
variable {n : Nat}

private def scale (period : Bits) (length : BinaryRational.Fraction) : Nat × Nat :=
  let divided := BinaryDivision.divide period length.den
  let multiplied := mulCanonical divided.quotient length.num
  let decoded := BinaryNaturalView.decode multiplied.1
  (decoded.1,divided.steps+multiplied.2+decoded.2+8)

private theorem scale_value (period : Bits) (length : BinaryRational.Fraction) :
    (scale period length).1 = (value period/value length.den)*value length.num := by
  simp only [scale,BinaryNaturalView.decode_value,(canonical_values _ _).2.1,
    (BinaryDivision.divide_spec _ _).1]

private def scaleBudget (width : Nat) : Nat :=
  1536*(width+1)^2+16*(2*width+1)^2+8

private theorem scale_paid {period : Bits} {length : BinaryRational.Fraction} {B : Nat}
    (hp : period.length ≤ B) (hd : length.den.length ≤ B) (hn : length.num.length ≤ B) :
    (scale period length).2 ≤ scaleBudget B := by
  let divided := BinaryDivision.divide period length.den
  let multiplied := mulCanonical divided.quotient length.num
  have quotient : divided.quotient.length ≤ B := by
    apply (show divided.quotient.length ≤ period.length from ?_).trans hp
    rw [(BinaryDivision.divide_spec period length.den).2.2.1]
    exact Nat.size_le.mpr ((Nat.div_le_self _ _).trans_lt (value_lt period))
  have multipliedWidth : multiplied.1.length ≤ 2*B := by
    rw [(canonical_values divided.quotient length.num).2.2.2]
    apply Nat.size_le.mpr
    have pow (bits : Bits) (width : bits.length ≤ B) : value bits < 2^B :=
      (value_lt bits).trans_le (Nat.pow_le_pow_right (by decide) width)
    rw [two_mul, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (pow _ quotient) (pow _ hn).le (by positivity)
  have payDiv : divided.steps ≤ 1024*(B+1)^2 := BinaryDivision.divide_charge_bound hp hd
  have payMul : multiplied.2 ≤ 512*(B+1)^2 := (canonical_charges quotient hn).2
  have payDecode := (BinaryNaturalView.decode_paid multiplied.1).trans
    (show 16*(multiplied.1.length+1)^2 ≤ 16*(2*B+1)^2 by gcongr)
  change divided.steps+multiplied.2+(BinaryNaturalView.decode multiplied.1).2+8 ≤ scaleBudget B
  unfold scaleBudget
  omega

private def entries (w : Weights n) (period : Bits) : Vector (Nat × Nat) (n*n) :=
  Vector.ofFn fun i =>
    let edge := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).symm i
    scale period w[edge.1.val][edge.2.val]

structure Prepared (n : Nat) where
  period : Nat
  scaled : Vector (Nat × Nat) (n*n)

private def compute (w : Weights n) : Prepared n × Nat :=
  let period := MeasuredPotentialPeriod.evaluate w
  let decoded := BinaryNaturalView.decode period.1
  let scaled := entries w period.1
  (⟨decoded.1,scaled⟩,period.2+decoded.2+(∑ i : Fin (n*n), (scaled[i.val].2+4))+8)

private def arithmeticBudget (width : Nat) : Nat :=
  (width^2+1)*(512*(width^3+2)^2+4)+16*(width^3+2)^2+
    width^2*(scaleBudget (width^3+1)+4)+8

private theorem compute_paid {source : Bits} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (compute w).2 ≤ arithmeticBudget source.length := by
  obtain ⟨dimension,fields⟩ := MeasuredRescaleWire.unpack_fields parsed
  let L := source.length
  let B := L^3+1
  have enough : L ≤ B := by
    by_cases h : L = 0
    · simp [h, B]
    · have positive : 1 ≤ L := by omega
      have square : 1 ≤ L^2 := Nat.one_le_pow 2 _ positive
      calc
        L = 1*L := by simp
        _ ≤ L^2*L := Nat.mul_le_mul_right L square
        _ ≤ B := by simp [B,pow_succ]
  have hp : (MeasuredPotentialPeriod.evaluate w).1.length ≤ B := MeasuredPotentialPeriod.evaluate_width parsed
  let word := (MeasuredPotentialPeriod.evaluate w).1
  have dw : word.length+1 ≤ L^3+2 := Nat.add_le_add_right hp 1
  have dec : (BinaryNaturalView.decode word).2 ≤ 16*(L^3+2)^2 :=
    (BinaryNaturalView.decode_paid word).trans (by gcongr)
  have per : (MeasuredPotentialPeriod.evaluate w).2 ≤ (L^2+1)*(512*(L^3+2)^2+4) :=
    MeasuredPotentialPeriod.evaluate_paid parsed
  have many : n*n ≤ L^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul dimension dimension
  have row (i : Fin (n*n)) : ((entries w word)[i.val].2+4) ≤ scaleBudget B+4 := by
    let e := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).symm i
    simp only [entries,Vector.getElem_ofFn,Fin.eta]
    exact Nat.add_le_add_right (scale_paid hp ((fields e.1 e.2).2.trans enough)
      ((fields e.1 e.2).1.trans enough)) 4
  have total : (∑ i : Fin (n*n), ((entries w word)[i.val].2+4)) ≤ L^2*(scaleBudget B+4) := by
    calc
      _ ≤ ∑ _i : Fin (n*n), (scaleBudget B+4) := Finset.sum_le_sum (fun i _ => row i)
      _ = n*n*(scaleBudget B+4) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ many
  change (MeasuredPotentialPeriod.evaluate w).2+(BinaryNaturalView.decode word).2+
    (∑ i : Fin (n*n), ((entries w word)[i.val].2+4))+8 ≤ arithmeticBudget L
  unfold arithmeticBudget
  change _ ≤ (L^2+1)*(512*(L^3+2)^2+4)+16*(L^3+2)^2+L^2*(scaleBudget B+4)+8
  omega

private def potential (A : Adjacency n) (data : Prepared n) : Fin n → Nat :=
  ComputedPotential.coordinates A fun e => data.scaled[(finProdFinEquiv e).val].1

private theorem compute_period (w : Weights n) :
    (compute w).1.period = RationalComputedPotential.period w := by
  simp only [compute,BinaryNaturalView.decode_value,MeasuredPotentialPeriod.evaluate_value]

private theorem compute_potential (A : Adjacency n) (w : Weights n) :
    potential A (compute w).1 = RationalComputedPotential.potential A w := by
  rw [RationalComputedPotential.potential_value]
  unfold potential
  apply congrArg (ComputedPotential.coordinates A)
  funext e
  simp only [compute,entries,Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply,scale_value,
    MeasuredPotentialPeriod.evaluate_value,RationalComputedPotential.scaled]
  rfl

private def frame (result : PotentialBandCut.Result n) : Bits :=
  (MeasuredPairedOutputCodec.edge ⟨n,.cut (DirectDemandWire.mask result.1.1),result.2.1⟩).1

/-- The fee records the parser and binary scaling. The subsequent potential
search, cut selection and frame construction retain their previous algorithms. -/
def draw (source tape : Bits) : Option Bits × Nat :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  match parsed.1 with
  | none => (none,parsed.2+3)
  | some ⟨_,A,w⟩ =>
    let data := compute w
    ((PotentialBandCut.checkedDraw A w (potential A data.1) data.1.period tape).map frame,
      parsed.2+data.2+4)

theorem draw_value (source tape : Bits) : (draw source tape).1 = ComputedPotentialWire.draw source tape := by
  unfold draw ComputedPotentialWire.draw
  dsimp only
  rw [MeasuredRescaleWire.unpackPaid_value]
  cases MeasuredRescaleWire.unpack source with
  | none => rfl
  | some data =>
    obtain ⟨n,A,w⟩ := data
    simp only [compute_period,compute_potential,Option.bind_some,RationalComputedPotential.draw]
    rfl

def preparationBudget (source : Bits) : Nat :=
  MeasuredRescaleWire.unpackBudget (((MeasuredRescaleWire.unpack source).map Sigma.fst).getD 0)
    source.length+arithmeticBudget source.length+4

theorem draw_preparation_paid (source tape : Bits) : (draw source tape).2 ≤ preparationBudget source := by
  have parse := MeasuredRescaleWire.unpackPaid_paid source
  rw [MeasuredRescaleWire.unpackPaid_value] at parse
  unfold draw preparationBudget
  dsimp only
  rw [MeasuredRescaleWire.unpackPaid_value]
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [parsed,Option.map_none,Option.getD_none] at parse ⊢
    omega
  | some decoded =>
    obtain ⟨n,A,w⟩ := decoded
    simp only [parsed,Option.map_some,Option.getD_some] at parse ⊢
    have paid := compute_paid parsed
    omega

/-- The preparation bound can be stated using only the literal input width. -/
def sourcePreparationBudget (width : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget width width+arithmeticBudget width+4

theorem draw_source_preparation_paid (source tape : Bits) :
    (draw source tape).2 ≤ sourcePreparationBudget source.length := by
  apply (draw_preparation_paid source tape).trans
  let n := ((MeasuredRescaleWire.unpack source).map Sigma.fst).getD 0
  have dimension : n ≤ source.length := by
    unfold n
    cases parsed : MeasuredRescaleWire.unpack source with
    | none => simp
    | some data =>
      obtain ⟨n,A,w⟩ := data
      exact (MeasuredRescaleWire.unpack_fields parsed).1
  have layout : 20*n*n+12*n+8 ≤ 20*source.length*source.length+12*source.length+8 := by
    gcongr
  unfold preparationBudget sourcePreparationBudget MeasuredRescaleWire.unpackBudget
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left layout (ChargedSourceAssembly.parseBudget source.length)) 5)
    (arithmeticBudget source.length)) 4

/-- Reuse the retained search table for each target and charge its path extraction.
Signed coordinate arithmetic and subsequent cut selection keep the previous algorithms. -/
def drawWithCachedPaths (source tape : Bits) : Option Bits × Nat :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  match parsed.1 with
  | none => (none,parsed.2+3)
  | some ⟨_,A,w⟩ =>
    let data := compute w
    let coordinates := ComputedPotential.cachedCoordinates A fun e => data.1.scaled[(finProdFinEquiv e).val].1
    ((PotentialBandCut.checkedDraw A w coordinates.1 data.1.period tape).map frame,
      parsed.2+data.2+coordinates.2+4)

theorem drawWithCachedPaths_value (source tape : Bits) :
    (drawWithCachedPaths source tape).1 = ComputedPotentialWire.draw source tape := by
  rw [← draw_value]
  unfold drawWithCachedPaths draw
  dsimp only
  cases (MeasuredRescaleWire.unpackPaid source).1 with
  | none => rfl
  | some data =>
    obtain ⟨n,A,w⟩ := data
    simp only [ComputedPotential.cachedCoordinates_value, potential]

def cachedPreparationBudget (n width : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget n width+arithmeticBudget width+4+
    (n*(ComputedPotential.cachedPathBudget n+4)+4)

theorem drawWithCachedPaths_paid (source tape : Bits) : (drawWithCachedPaths source tape).2 ≤
    cachedPreparationBudget (((MeasuredRescaleWire.unpack source).map Sigma.fst).getD 0) source.length := by
  have parse := MeasuredRescaleWire.unpackPaid_paid source
  rw [MeasuredRescaleWire.unpackPaid_value] at parse
  unfold drawWithCachedPaths cachedPreparationBudget
  dsimp only
  rw [MeasuredRescaleWire.unpackPaid_value]
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [parsed,Option.map_none,Option.getD_none] at parse ⊢
    omega
  | some decoded =>
    obtain ⟨n,A,w⟩ := decoded
    simp only [parsed,Option.map_some,Option.getD_some] at parse ⊢
    have prepared := compute_paid parsed
    have search := ComputedPotential.cachedCoordinates_paid A
      (fun e => (compute w).1.scaled[(finProdFinEquiv e).val].1)
    omega

/-- Compute the exact conservative-factor certificate with the measured
binary scale and one retained path search per target. -/
def factorWithCachedPaths {n : ℕ} (A : Adjacency n) (w : Weights n) : Option Nat × Nat :=
  let data := compute w
  let coordinates := ComputedPotential.cachedCoordinates A fun e => data.1.scaled[(finProdFinEquiv e).val].1
  (PotentialBandCut.exactFactor A w coordinates.1 data.1.period,data.2+coordinates.2+4)

theorem factorWithCachedPaths_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (factorWithCachedPaths A w).1 = RationalComputedPotential.exactFactor A w := by
  change PotentialBandCut.exactFactor A w
      (ComputedPotential.cachedCoordinates A (fun e => (compute w).1.scaled[(finProdFinEquiv e).val].1)).1
      (compute w).1.period = _
  rw [ComputedPotential.cachedCoordinates_value,compute_period]
  change PotentialBandCut.exactFactor A w (potential A (compute w).1) (RationalComputedPotential.period w) = _
  rw [compute_potential]
  rfl

def factorSourceWithCachedPaths (source : Bits) : Option Nat × Nat :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  match parsed.1 with
  | none => (none,parsed.2+3)
  | some ⟨_,A,w⟩ =>
    let factor := factorWithCachedPaths A w
    (factor.1,parsed.2+factor.2)

theorem factorSourceWithCachedPaths_value (source : Bits) :
    (factorSourceWithCachedPaths source).1 = ComputedPotentialWire.factor source := by
  unfold factorSourceWithCachedPaths ComputedPotentialWire.factor
  dsimp only
  rw [MeasuredRescaleWire.unpackPaid_value]
  cases MeasuredRescaleWire.unpack source with
  | none => rfl
  | some data =>
    obtain ⟨n,A,w⟩ := data
    exact factorWithCachedPaths_value A w

theorem factorSourceWithCachedPaths_paid (source : Bits) : (factorSourceWithCachedPaths source).2 ≤
    cachedPreparationBudget (((MeasuredRescaleWire.unpack source).map Sigma.fst).getD 0) source.length := by
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  rw [MeasuredRescaleWire.unpackPaid_value] at parser
  unfold factorSourceWithCachedPaths cachedPreparationBudget
  dsimp only
  rw [MeasuredRescaleWire.unpackPaid_value]
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [parsed,Option.map_none,Option.getD_none] at parser ⊢
    omega
  | some input =>
    obtain ⟨n,A,w⟩ := input
    simp only [parsed,Option.map_some,Option.getD_some] at parser ⊢
    have prepared := compute_paid parsed
    have search := ComputedPotential.cachedCoordinates_paid A
      (fun e => (compute w).1.scaled[(finProdFinEquiv e).val].1)
    simp only [factorWithCachedPaths]
    omega

end DirectedFlowCutGap.MeasuredComputedPotentialWire
