import DirectedFlowCutGap.MeasuredFallbackMassBackend
import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeFamily

/-! Record the original mass and the small exact lower-factor certificate
used by the literal residual guards. -/
namespace DirectedFlowCutGap.MeasuredFallbackResidualMass

open scoped NNRat
open BinaryArithmetic (Bits value lessEqual)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalTotal)
open MeasuredFallbackMassBackend (Backend checked)

private def threeHalves : Fraction := ⟨[true,true],[false,true],by decide⟩

private theorem threeHalves_value : (decode threeHalves).value = (3/2 : ℚ≥0) := rfl

structure Result where
  mass : Fraction
  subunit : Bool
  lower : Nat
  work : Nat

private def classify (vertices : Bits) (mass : Fraction) : Bool × Nat × Nat :=
  let four := lessEqual [false,false,true] vertices
  let three := lessEqual [true,true] vertices
  let two := lessEqual [false,true] vertices
  let atLeastOne := BinaryRational.le BinaryRational.one mass
  let atMostOne := BinaryRational.le mass BinaryRational.one
  let atLeastThreeHalves := BinaryRational.le threeHalves mass
  let lower := if four.1 && !atMostOne.1 then 2
    else if three.1 && atLeastThreeHalves.1 then 2
    else if two.1 && atLeastOne.1 then 1 else 0
  (!atLeastOne.1,lower,four.2+three.2+two.2+atLeastOne.2+atMostOne.2+atLeastThreeHalves.2+12)

private def summarize (n : Nat) (mass : Fraction) (sumWork : Nat) : Result :=
  let vertices := DirectNaturalView.encode n
  let classes := classify vertices.1 mass
  ⟨mass,classes.1,classes.2.1,vertices.2+sumWork+classes.2.2+20*n*n+12*n+4⟩

def build {n : Nat} (A : Adjacency n) (w : Weights n) : Result :=
  let mass := MeasuredUnitBudgetPreparation.arcMass A w
  summarize n mass.1 mass.2

def buildUsing {n : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n) : Result :=
  let total := backend.build A w
  summarize n total.mass (total.arithmeticWork+total.addressWork)

def buildChecked {n : Nat} (A : Adjacency n) (w : Weights n) : Result :=
  buildUsing checked A w

theorem buildUsing_shape {n : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n) :
    let measured := buildUsing backend A w
    let old := build A w
    (measured.mass,measured.subunit,measured.lower) = (old.mass,old.subunit,old.lower) := by
  have mass : (backend.build A w).mass = (MeasuredUnitBudgetPreparation.arcMass A w).1 :=
    congrArg Prod.fst (backend.exactValue A w)
  simp only [buildUsing,build,summarize,mass]

theorem buildChecked_shape {n : Nat} (A : Adjacency n) (w : Weights n) :
    let measured := buildChecked A w
    let old := build A w
    (measured.mass,measured.subunit,measured.lower) = (old.mass,old.subunit,old.lower) :=
  buildUsing_shape checked A w

theorem buildUsing_work {n : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n) :
    (buildUsing backend A w).work = (build A w).work+(backend.build A w).addressWork := by
  have mass : (backend.build A w).mass = (MeasuredUnitBudgetPreparation.arcMass A w).1 :=
    congrArg Prod.fst (backend.exactValue A w)
  have arithmetic : (backend.build A w).arithmeticWork = (MeasuredUnitBudgetPreparation.arcMass A w).2 :=
    congrArg Prod.snd (backend.exactValue A w)
  simp only [buildUsing,build,summarize,mass,arithmetic]
  omega

theorem buildChecked_work {n : Nat} (A : Adjacency n) (w : Weights n) :
    (buildChecked A w).work = (build A w).work+(MeasuredFallbackCheckedMass.build A w).addressWork :=
  buildUsing_work checked A w

theorem mass_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (decode (build A w).mass).value = originalTotal A w :=
  MeasuredUnitBudgetPreparation.arcMass_value A w

private theorem le_value (a b : Fraction) :
    (BinaryRational.le a b).1 = true ↔ (decode a).value ≤ (decode b).value := by
  simp only [BinaryRational.le_decode,RawNonnegativeRational.Code.le_eq_true]

private theorem one_value : (decode BinaryRational.one).value=1 := by
  simp only [BinaryRational.decode_one,RawNonnegativeRational.Code.value_one]

theorem subunit_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (build A w).subunit = decide (originalTotal A w < 1) := by
  let mass := (MeasuredUnitBudgetPreparation.arcMass A w).1
  have lower : (BinaryRational.le BinaryRational.one mass).1=true ↔ 1 ≤ originalTotal A w := by
    rw [le_value,one_value,MeasuredUnitBudgetPreparation.arcMass_value A w]
  apply Bool.eq_iff_iff.mpr
  change (! (BinaryRational.le BinaryRational.one mass).1) = true ↔ _
  rw [decide_eq_true_eq,← not_le,← lower]
  cases (BinaryRational.le BinaryRational.one mass).1 <;> decide

theorem lower_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (build A w).lower = RationalGuardedLargeBudgetEdgeFamily.certifiedLower A w := by
  let bits := (DirectNaturalView.encode n).1
  let mass := (MeasuredUnitBudgetPreparation.arcMass A w).1
  let total := originalTotal A w
  have nat_value : value bits = n := by simp only [bits,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have mass_value : (decode mass).value = total := MeasuredUnitBudgetPreparation.arcMass_value A w
  have fourValue : value [false,false,true]=4 := by decide
  have threeValue : value [true,true]=3 := by decide
  have twoValue : value [false,true]=2 := by decide
  have four : (lessEqual [false,false,true] bits).1=true ↔ 4 ≤ n := by
    rw [(BinaryArithmetic.lessEqual_spec ..).1,fourValue,nat_value]
  have three : (lessEqual [true,true] bits).1=true ↔ 3 ≤ n := by
    rw [(BinaryArithmetic.lessEqual_spec ..).1,threeValue,nat_value]
  have two : (lessEqual [false,true] bits).1=true ↔ 2 ≤ n := by
    rw [(BinaryArithmetic.lessEqual_spec ..).1,twoValue,nat_value]
  have unit : (BinaryRational.le BinaryRational.one mass).1=true ↔ 1 ≤ total := by
    rw [le_value,one_value,mass_value]
  have above : (! (BinaryRational.le mass BinaryRational.one).1)=true ↔ 1 < total := by
    rw [← not_le,← one_value,← mass_value,← le_value]
    cases (BinaryRational.le mass BinaryRational.one).1 <;> decide
  have halves : (BinaryRational.le threeHalves mass).1=true ↔ (3/2 : ℚ≥0) ≤ total := by
    rw [le_value,threeHalves_value,mass_value]
  change (classify bits mass).2.1 =
    (if 4 ≤ n ∧ 1 < total then 2 else if 3 ≤ n ∧ (3/2 : ℚ≥0) ≤ total then 2
      else if 2 ≤ n ∧ 1 ≤ total then 1 else 0)
  simp only [classify,Bool.and_eq_true,four,above,three,halves,two,unit]

def budget (n width : Nat) : Nat :=
  let massWidth := n*n*(width+1)+1
  16*(width+1)^2+BinaryFractionalRows.sumBound (n*n) width+
    3*(17*(width+4))+3*(2048*(massWidth+2)^2)+20*n*n+12*n+16

theorem build_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (build A w).work ≤ budget n width := by
  let bits := (DirectNaturalView.encode n).1
  let stored := MeasuredUnitBudgetPreparation.arcMass A w
  let W := n*n*(width+1)+2
  have bitsFit : bits.length ≤ width := by
    simpa only [bits,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using size
  have encoded : (DirectNaturalView.encode n).2 ≤ 16*(width+1)^2 := by
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid n).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) 2))
  obtain ⟨massFit,sumPaid⟩ := MeasuredUnitBudgetPreparation.arcMass_bounds A w one fit
  have mass : StoredBounded stored.1 W :=
    BinaryFractionalWalkBounds.stored_mono massFit (Nat.le_succ _)
  have unit : StoredBounded BinaryRational.one W := by
    constructor <;> simp only [BinaryRational.one,List.length_cons,List.length_nil,Nat.zero_add,W] <;> omega
  have halves : StoredBounded threeHalves W := by
    constructor <;> simp only [threeHalves,List.length_cons,List.length_nil,Nat.zero_add,W] <;> omega
  have check (test : Bits) (size : test.length ≤ 3) : (lessEqual test bits).2 ≤ 17*(width+4) :=
    (BinaryArithmetic.lessEqual_spec ..).2.trans
      (Nat.mul_le_mul_left 17 (Nat.add_le_add_right (max_le
        (size.trans (Nat.le_add_left 3 width)) (bitsFit.trans (Nat.le_add_right width 3))) 1))
  have fourFee := check [false,false,true] (by decide)
  have threeFee := check [true,true] (by decide)
  have twoFee := check [false,true] (by decide)
  have unitLow := BinaryRational.le_charge unit mass
  have unitHigh := BinaryRational.le_charge mass unit
  have halfFee := BinaryRational.le_charge halves mass
  change stored.2 ≤ BinaryFractionalRows.sumBound (n*n) width at sumPaid
  change (DirectNaturalView.encode n).2+stored.2+(classify bits stored.1).2.2+20*n*n+12*n+4 ≤ _
  unfold budget
  simp only [classify] at *
  dsimp only [W] at *
  rw [show n*n*(width+1)+2+1=n*n*(width+1)+1+2 by omega] at unitLow unitHigh halfFee
  omega

theorem budget_mono {n m width wider : Nat} (vertices : n ≤ m) (fit : width ≤ wider) :
    budget n width ≤ budget m wider := by
  dsimp only [budget,BinaryFractionalRows.sumBound]
  gcongr

end DirectedFlowCutGap.MeasuredFallbackResidualMass
