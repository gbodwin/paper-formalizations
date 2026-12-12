import DirectedFlowCutGap.MeasuredAutomaticMass
import DirectedFlowCutGap.BinaryRationalBudget

/-! Compute the unit-mass guard and the sufficient multiplier from the
measured totals. All rational arithmetic uses the binary operators. -/
namespace DirectedFlowCutGap.MeasuredAutomaticMultiplier

open scoped NNRat
open RawNonnegativeRational (Code)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open BinaryRational (StoredBounded subtractNat subtractNat_value subtractNat_stored subtractNat_paid)
open BinaryRawRational (encode decode encode_value decode_value encode_paid decode_paid encode_width)
open MeasuredAutomaticMass (compute mass_value count_value width)
open TotalMassClipping (multiplier numerator)

def minusOne (q : Code) : Code × ℕ :=
  let a := encode q
  let b := subtractNat a.1 [true]
  let c := decode b.1
  (c.1,a.2+b.2+c.2+3)

theorem minusOne_value (q : Code) : (minusOne q).1.value = q.value-1 := by
  simp only [minusOne,decode_value,subtractNat_value,encode_value,
    show BinaryArithmetic.value [true] = 1 from rfl,Nat.cast_one]

def subBudget {R : Type*} [Semiring R] (B : R) : R :=
  40*(B+2)^2 + (512*(B+1+1)^2+64*(4*(B+1)+2)+5) + 40*(B+1+1)^2 + 3

theorem minusOne_paid {q : Code} {B : ℕ} (fit : q.Bounded B) :
    (minusOne q).1.Bounded (B+1) ∧ (minusOne q).2 ≤ subBudget B := by
  have f := encode_width fit
  have s := subtractNat_stored _ [true] f
  have p := subtractNat_paid _ [true] f (by simp)
  constructor
  · simp only [minusOne,decode_value]
    exact BinaryFractionalRows.stored_raw_bound s
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (encode_paid fit) p)
      (decode_paid s)) 3

def choose (W C : Code) : (Bool × ℕ) × ℕ :=
  let gate := BinaryRawRational.le Code.one W
  let twice := BinaryRawRational.mul (Code.ofNat 2) W
  let top := BinaryRawRational.mul twice.1 C
  let base := minusOne twice.1
  let square := BinaryRawRational.mul base.1 base.1
  let ratio := BinaryRawRational.div top.1 square.1
  let rounded := BinaryRawRational.ceil ratio.1
  ((gate.1,max 1 rounded.1),gate.2+twice.2+top.2+base.2+square.2+ratio.2+rounded.2+9)

def run {n : ℕ} (A : Adjacency n) (w : Weights n) : (Bool × ℕ) × ℕ :=
  let data := compute A w
  let out := choose data.1.1 data.1.2
  (out.1,data.2+out.2+2)

theorem run_gate {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (run A w).1.1 = true ↔ 1 ≤ originalTotal A w := by
  simp only [run,choose,BinaryRawRational.le_value,Code.le_eq_true,Code.value_one,mass_value]

theorem run_multiplier {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (run A w).1.2 = multiplier A w := by
  simp only [run,choose,BinaryRawRational.ceil_value,Code.ceil_eq,BinaryRawRational.div_value,
    Code.value_div,BinaryRawRational.mul_value,Code.value_mul,minusOne_value,Code.value_ofNat,
    Nat.cast_ofNat,mass_value,count_value,multiplier,numerator,Nat.cast_one,mul_one,pow_two]

def span {R : Type*} [Semiring R] (B : R) : R := (1+B+B)+(1+B+1+(1+B+1))

def budget {R : Type*} [Semiring R] (B : R) : R :=
  let p := BinaryRawRational.budget (span B)
  p+p+p+subBudget (1+B)+p+p+p+9

theorem choose_paid {W C : Code} {B : ℕ} (mass : W.Bounded B) (count : C.Bounded B) :
    (choose W C).2 ≤ budget B := by
  have two : (Code.ofNat 2).Bounded 1 := ⟨by decide,by decide⟩
  have twice : (BinaryRawRational.mul (Code.ofNat 2) W).1.Bounded (1+B) := by
    rw [BinaryRawRational.mul_value]
    exact Code.bounded_mul two mass
  have top := Code.bounded_mul twice count
  obtain ⟨base,sub⟩ := minusOne_paid twice
  have square := Code.bounded_mul base base
  have bound := Code.bounded_div top square
  have w := Code.bounded_mono mass (show B ≤ span B by unfold span; omega)
  have c := Code.bounded_mono count (show B ≤ span B by unfold span; omega)
  have g := BinaryRawRational.le_paid (Code.bounded_mono Code.bounded_one (Nat.zero_le _)) w
  have d := BinaryRawRational.mul_paid (Code.bounded_mono two (by unfold span; omega)) w
  have t := BinaryRawRational.mul_paid (Code.bounded_mono twice (by unfold span; omega)) c
  have b := Code.bounded_mono base (show 1+B+1 ≤ span B by unfold span; omega)
  have s := BinaryRawRational.mul_paid b b
  have q := BinaryRawRational.div_paid
    (Code.bounded_mono top (show 1+B+B ≤ span B by unfold span; omega))
    (Code.bounded_mono square (by unfold span; omega))
  have r := BinaryRawRational.ceil_paid bound
  simp only [choose,BinaryRawRational.mul_value,BinaryRawRational.div_value] at *
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add g d) t) sub) s) q) r) 9

def total {R : Type*} [Semiring R] (n B : R) : R :=
  MeasuredAutomaticMass.budget n B + budget (width n B) + 2

theorem run_paid {n B : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] B) :
    (run A w).2 ≤ total n B := by
  obtain ⟨mass,count,paid⟩ := MeasuredAutomaticMass.compute_paid A w fit
  exact Nat.add_le_add_right (Nat.add_le_add paid (choose_paid mass count)) 2

end DirectedFlowCutGap.MeasuredAutomaticMultiplier
