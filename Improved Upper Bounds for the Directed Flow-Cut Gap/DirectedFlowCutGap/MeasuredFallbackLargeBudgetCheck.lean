import DirectedFlowCutGap.MeasuredFallbackResidualMass

/-! Compare the large-budget guard using bounded stored binary arithmetic. -/
namespace DirectedFlowCutGap.MeasuredFallbackLargeBudgetCheck

open scoped NNRat
open BinaryArithmetic (Bits value lessEqual)
open BinaryFractionalWalkOracle (Adjacency graph)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower useLargeBudget)

private def asFraction (word : Bits) : Fraction := ⟨word,[true],by decide⟩

private theorem asFraction_value (word : Bits) :
    (decode (asFraction word)).value = (value word : ℚ≥0) := by
  simp [asFraction,BinaryRational.decode,RawNonnegativeRational.Code.value,value]

private theorem mul_value (a b : Fraction) :
    (decode (BinaryRational.mul a b).1).value = (decode a).value*(decode b).value := by
  rw [BinaryRational.mul_decode,RawNonnegativeRational.Code.value_mul]

private theorem le_value (a b : Fraction) :
    (BinaryRational.le a b).1 = true ↔ (decode a).value ≤ (decode b).value := by
  simp only [BinaryRational.le_decode,RawNonnegativeRational.Code.le_eq_true]

def check (vertices lower : Nat) (mass : Fraction) : Bool × Nat :=
  let v := DirectNaturalView.encode vertices
  let f := DirectNaturalView.encode lower
  let nonempty := lessEqual [true] v.1
  let positive := lessEqual [true] f.1
  let setup := v.2+f.2+nonempty.2+positive.2
  if nonempty.1 && positive.1 then
    let predecessor := BinaryDivision.sub v.1 [true]
    let slots := BinaryRational.mul (asFraction v.1) (asFraction predecessor.1)
    let available := BinaryRational.mul mass (asFraction f.1)
    let enough := BinaryRational.le slots.1 available.1
    (enough.1,setup+predecessor.2+slots.2+available.2+enough.2+8)
  else (false,setup+4)

theorem check_value (vertices lower : Nat) (mass : Fraction) :
    (check vertices lower mass).1 =
      decide (0 < vertices ∧ 0 < lower ∧ ((vertices*(vertices-1) : Nat) : ℚ≥0) ≤
        (decode mass).value*(lower : ℚ≥0)) := by
  let v := (DirectNaturalView.encode vertices).1
  let f := (DirectNaturalView.encode lower).1
  let predecessor := BinaryDivision.sub v [true]
  have vValue : value v = vertices := by simp only [v,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have fValue : value f = lower := by simp only [f,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have one : value [true] = 1 := rfl
  have predValue : value predecessor.1 = vertices-1 := by
    rw [(BinaryDivision.sub_spec ..).1,vValue,one]
  have nonempty : (lessEqual [true] v).1=true ↔ 0 < vertices := by
    rw [(BinaryArithmetic.lessEqual_spec ..).1,one,vValue]
    rfl
  have positive : (lessEqual [true] f).1=true ↔ 0 < lower := by
    rw [(BinaryArithmetic.lessEqual_spec ..).1,one,fValue]
    rfl
  have numerical :
      (BinaryRational.le (BinaryRational.mul (asFraction v) (asFraction predecessor.1)).1
        (BinaryRational.mul mass (asFraction f)).1).1 = true ↔
      ((vertices*(vertices-1) : Nat) : ℚ≥0) ≤ (decode mass).value*(lower : ℚ≥0) := by
    simp only [le_value,mul_value,asFraction_value,vValue,predValue,fValue,Nat.cast_mul]
  have activation : ((lessEqual [true] v).1 && (lessEqual [true] f).1) = true ↔
      0 < vertices ∧ 0 < lower := by
    simp only [Bool.and_eq_true,nonempty,positive]
  apply Bool.eq_iff_iff.mpr
  by_cases active : 0 < vertices ∧ 0 < lower
  · have pass : ((lessEqual [true] (DirectNaturalView.encode vertices).1).1 &&
      (lessEqual [true] (DirectNaturalView.encode lower).1).1) = true := activation.mpr active
    simpa only [check,ite_eq_left pass,decide_eq_true_eq,active.1,active.2,true_and] using numerical
  · have refuse : ¬ (((lessEqual [true] (DirectNaturalView.encode vertices).1).1 &&
      (lessEqual [true] (DirectNaturalView.encode lower).1).1) = true) := fun found => active (activation.mp found)
    simp only [check,ite_eq_right refuse,decide_eq_true_eq,Bool.false_eq_true,false_iff]
    exact fun impossible => active ⟨impossible.1,impossible.2.1⟩

private def commonWidth (width massWidth : Nat) : Nat := width+massWidth+1

def budget (width massWidth : Nat) : Nat :=
  let W := commonWidth width massWidth
  2*(16*(width+1)^2)+2*(17*(width+2))+64*(width+2)+
    2*(2048*(W+1)^2)+2048*(2*W+2)^2+8

theorem check_paid {vertices lower width massWidth : Nat} (mass : Fraction)
    (one : 1 ≤ width) (vFit : vertices.size ≤ width) (fFit : lower.size ≤ width)
    (massFit : StoredBounded mass massWidth) : (check vertices lower mass).2 ≤ budget width massWidth := by
  let v := DirectNaturalView.encode vertices
  let f := DirectNaturalView.encode lower
  let pred := BinaryDivision.sub v.1 [true]
  let W := commonWidth width massWidth
  have wordLength (x : Nat) : (DirectNaturalView.encode x).1.length = x.size := by
    simp only [DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
  have vl : v.1.length ≤ width := (wordLength vertices).trans_le vFit
  have fl : f.1.length ≤ width := (wordLength lower).trans_le fFit
  have predBounds := BinaryDivision.sub_spec v.1 [true]
  have predL : pred.1.length ≤ width := by
    have predValue : value v.1 - value [true] = vertices-1 := by
      simp only [v,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
      rfl
    rw [show pred.1.length = (vertices-1).size from predBounds.2.1.trans (congrArg Nat.size predValue)]
    exact (Nat.size_le_size (Nat.sub_le ..)).trans vFit
  have wordFee {x : Nat} (fit : x.size ≤ width) :
      (DirectNaturalView.encode x).2 ≤ 16*(width+1)^2 := by
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid x).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right fit 1) 2))
  have compareFee {word : Bits} (fit : word.length ≤ width) :
      (lessEqual [true] word).2 ≤ 17*(width+2) :=
    (BinaryArithmetic.lessEqual_spec ..).2.trans
      (Nat.mul_le_mul_left 17 ((Nat.add_le_add_right (max_le one fit) 1).trans (Nat.le_succ _)))
  have predFee : pred.2 ≤ 64*(width+2) := by
    have fee : pred.2 ≤ 64*(v.1.length+1+1) := predBounds.2.2
    exact fee.trans (Nat.mul_le_mul_left 64 (by omega))
  have fitWord {word : Bits} (fit : word.length ≤ width) : StoredBounded (asFraction word) W :=
    ⟨fit.trans (by unfold W commonWidth; omega),one.trans (by unfold W commonWidth; omega)⟩
  have original : StoredBounded mass W :=
    BinaryFractionalWalkBounds.stored_mono massFit (by unfold W commonWidth; omega)
  let slots := BinaryRational.mul (asFraction v.1) (asFraction pred.1)
  let available := BinaryRational.mul mass (asFraction f.1)
  have vFee : v.2 ≤ 16*(width+1)^2 := wordFee vFit
  have fFee : f.2 ≤ 16*(width+1)^2 := wordFee fFit
  have nonemptyFee := compareFee vl
  have positiveFee := compareFee fl
  have slotFee : slots.2 ≤ 2048*(W+1)^2 := BinaryRational.mul_charge (fitWord vl) (fitWord predL)
  have availableFee : available.2 ≤ 2048*(W+1)^2 := BinaryRational.mul_charge original (fitWord fl)
  have slotFit : StoredBounded slots.1 (2*W+1) := by
    rw [two_mul]
    exact BinaryRational.mul_stored_bounded (BinaryFractionalRows.stored_raw_bound (fitWord vl))
      (BinaryFractionalRows.stored_raw_bound (fitWord predL))
  have availableFit : StoredBounded available.1 (2*W+1) := by
    rw [two_mul]
    exact BinaryRational.mul_stored_bounded (BinaryFractionalRows.stored_raw_bound original)
      (BinaryFractionalRows.stored_raw_bound (fitWord fl))
  have enoughFee : (BinaryRational.le slots.1 available.1).2 ≤ 2048*(2*W+2)^2 :=
    BinaryRational.le_charge slotFit availableFit
  change (if (lessEqual [true] v.1).1 && (lessEqual [true] f.1).1 then
    ((BinaryRational.le slots.1 available.1).1,v.2+f.2+(lessEqual [true] v.1).2+(lessEqual [true] f.1).2+
      pred.2+slots.2+available.2+(BinaryRational.le slots.1 available.1).2+8)
    else (false,v.2+f.2+(lessEqual [true] v.1).2+(lessEqual [true] f.1).2+4)).2 ≤ _
  change _ ≤ 2*(16*(width+1)^2)+2*(17*(width+2))+64*(width+2)+
    2*(2048*(W+1)^2)+2048*(2*W+2)^2+8
  split <;> simp only <;> omega

def withOriginal (n : Nat) (original : MeasuredFallbackResidualMass.Result) : Bool × Nat :=
  check n original.lower original.mass

theorem withOriginal_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (withOriginal n (MeasuredFallbackResidualMass.build A w)).1 = useLargeBudget A w := by
  simp only [withOriginal,check_value,MeasuredFallbackResidualMass.lower_value,MeasuredFallbackResidualMass.mass_value]
  rfl

def budgetAt (n width : Nat) : Nat := budget width (n*n*(width+1)+1)

theorem withOriginal_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (withOriginal n (MeasuredFallbackResidualMass.build A w)).2 ≤ budgetAt n width := by
  have lower : (MeasuredFallbackResidualMass.build A w).lower ≤ n := by
    rw [MeasuredFallbackResidualMass.lower_value]
    exact (RationalGuardedLargeBudgetEdgeFamily.certifiedLower_le A w).trans
      ((ExactFlowCutGap.efg_le_path_length n (totalEdgeWeight (graph A) (weights w))).trans (Nat.sub_le ..))
  exact check_paid _ one size ((Nat.size_le_size lower).trans size)
    (MeasuredUnitBudgetPreparation.arcMass_bounds A w one fit).1

theorem budgetAt_mono {n m width wider : Nat} (vertices : n ≤ m) (fit : width ≤ wider) :
    budgetAt n width ≤ budgetAt m wider := by
  dsimp only [budgetAt,budget,commonWidth]
  gcongr

end DirectedFlowCutGap.MeasuredFallbackLargeBudgetCheck
