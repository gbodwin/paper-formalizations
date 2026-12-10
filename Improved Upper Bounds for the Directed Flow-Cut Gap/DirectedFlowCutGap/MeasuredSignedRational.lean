import DirectedFlowCutGap.BinarySigned
import DirectedFlowCutGap.BinaryRationalNormalize

/-! Signed rational operations on retained binary lists. Signs are carried
separately from nonnegative fractions. The operations use the measured
binary arithmetic and reduction routines. -/
namespace DirectedFlowCutGap.MeasuredSignedRational

open scoped NNRat
open BinaryArithmetic
open BinaryRational (Fraction StoredBounded)

structure SignedFraction where
  negative : Bool
  fields : Fraction

def decode (q : SignedFraction) : ℚ :=
  (BinarySigned.decode ⟨q.negative,q.fields.num⟩ : ℚ)/(value q.fields.den : ℚ)

private theorem decode_sign (q : SignedFraction) :
    decode q = if q.negative then -((BinaryRational.decode q.fields).value : ℚ) else
      ((BinaryRational.decode q.fields).value : ℚ) := by
  cases sign : q.negative <;>
    simp [decode,BinarySigned.decode,sign,RawNonnegativeRational.Code.value,NNRat.cast_div,
      BinaryRational.decode,neg_div]

def zero : SignedFraction := ⟨false,BinaryRational.zero⟩

theorem zero_value : decode zero=0 := by simp [zero,decode_sign]

private def ratMagnitude (q : ℚ) : RawNonnegativeRational.Code :=
  ⟨q.num.natAbs,q.den,Nat.pos_of_ne_zero q.den_nz⟩

def encode (q : ℚ) : SignedFraction × Nat :=
  let out := BinaryRawRational.encode (ratMagnitude q)
  (⟨decide (q.num < 0),out.1⟩,out.2+1)

theorem encode_value (q : ℚ) : decode (encode q).1 = q := by
  simp only [encode,decode_sign,BinaryRawRational.encode_value,RawNonnegativeRational.Code.value,
    ratMagnitude,NNRat.cast_div,NNRat.cast_natCast,decide_eq_true_eq]
  have quotient : ((q.num : ℚ)/(q.den : ℚ)) = q := by rw [← Rat.mkRat_eq_div,Rat.mkRat_self]
  by_cases sign : q.num < 0
  · rw [ite_eq_left sign,← neg_div,← Int.cast_natCast,← Int.cast_neg,← Int.eq_neg_natAbs_of_nonpos sign.le]
    exact quotient
  · rw [ite_eq_right sign,← Int.cast_natCast,Int.natAbs_of_nonneg (le_of_not_gt sign)]
    exact quotient

theorem encode_bounds {q : ℚ} {B : Nat} (num : q.num.natAbs.size ≤ B) (den : q.den.size ≤ B) :
    StoredBounded (encode q).1.fields B ∧ (encode q).2 ≤ 32*(B+1)^2+9 := by
  have lhs := BinaryNaturalView.encode_paid q.num.natAbs
  have rhs := BinaryNaturalView.encode_paid q.den
  have a := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right num 1) 2)
  have b := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right den 1) 2)
  dsimp only [encode,BinaryRawRational.encode,ratMagnitude,StoredBounded]
  simp only [BinaryNaturalView.encode_bits]
  exact ⟨⟨by simpa only [Nat.size_eq_bits_len] using num,
      by simpa only [Nat.size_eq_bits_len] using den⟩,by omega⟩

/-- Reduction keeps the signed value and charges the binary GCD and exact
divisions on the two stored fields. -/
def reduce (q : SignedFraction) : SignedFraction × Nat :=
  let out := BinaryRationalNormalize.reduce q.fields
  (⟨q.negative,out.1⟩,out.2)

theorem reduce_value (q : SignedFraction) : decode (reduce q).1 = decode q := by
  simp only [decode_sign,reduce,BinaryRationalNormalize.reduce_value,RawNonnegativeRational.Code.value_ofNNRat]

theorem reduce_paid {q : SignedFraction} {B : Nat} (fit : StoredBounded q.fields B) :
    (reduce q).2 ≤ BinaryRationalNormalize.budgetBits B :=
  BinaryRationalNormalize.reduce_paid fit

private def addRaw (a b : SignedFraction) : SignedFraction × Nat :=
  let left := mulCanonical a.fields.num b.fields.den
  let right := mulCanonical b.fields.num a.fields.den
  let num := BinarySigned.add ⟨a.negative,left.1⟩ ⟨b.negative,right.1⟩
  let den := mulCanonical a.fields.den b.fields.den
  let fraction : Fraction := ⟨num.1.magnitude,den.1,by
    rw [(canonical_values _ _).2.1]
    exact Nat.mul_pos a.fields.den_pos b.fields.den_pos⟩
  (⟨num.1.negative,fraction⟩,left.2+right.2+num.2+den.2+12)

private theorem signedCross (a : BinarySigned.Signed) (b : Bits) :
    BinarySigned.decode ⟨a.negative,(mulCanonical a.magnitude b).1⟩ =
      BinarySigned.decode a * (value b : Int) := by
  cases sign : a.negative <;>
    simp [BinarySigned.decode,sign,(canonical_values _ _).2.1]

private theorem addRaw_value (a b : SignedFraction) : decode (addRaw a b).1 = decode a+decode b := by
  let left : BinarySigned.Signed := ⟨a.negative,(mulCanonical a.fields.num b.fields.den).1⟩
  let right : BinarySigned.Signed := ⟨b.negative,(mulCanonical b.fields.num a.fields.den).1⟩
  change (BinarySigned.decode (BinarySigned.add left right).1 : ℚ)/
      (value (mulCanonical a.fields.den b.fields.den).1 : ℚ) = decode a+decode b
  rw [BinarySigned.add_decode,(canonical_values _ _).2.1]
  have lhs : BinarySigned.decode left = BinarySigned.decode ⟨a.negative,a.fields.num⟩ * (value b.fields.den : Int) :=
    signedCross ⟨a.negative,a.fields.num⟩ b.fields.den
  have rhs : BinarySigned.decode right = BinarySigned.decode ⟨b.negative,b.fields.num⟩ * (value a.fields.den : Int) :=
    signedCross ⟨b.negative,b.fields.num⟩ a.fields.den
  rw [lhs,rhs]
  push_cast
  have aPos : (0 : ℚ) < value a.fields.den := by exact_mod_cast a.fields.den_pos
  have bPos : (0 : ℚ) < value b.fields.den := by exact_mod_cast b.fields.den_pos
  unfold decode
  field_simp [aPos.ne',bPos.ne']

private def finish (raw : SignedFraction × Nat) : SignedFraction × Nat :=
  let done := reduce raw.1
  (done.1,raw.2+done.2)

def add (a b : SignedFraction) : SignedFraction × Nat := finish (addRaw a b)

theorem add_value (a b : SignedFraction) : decode (add a b).1=decode a+decode b :=
  (reduce_value _).trans (addRaw_value a b)

def negate (q : SignedFraction) : SignedFraction := ⟨!q.negative,q.fields⟩

theorem negate_value (q : SignedFraction) : decode (negate q) = -decode q := by
  cases sign : q.negative <;> simp [negate,decode_sign,sign]

def sub (a b : SignedFraction) : SignedFraction × Nat :=
  let out := add a (negate b)
  (out.1,out.2+1)

theorem sub_value (a b : SignedFraction) : decode (sub a b).1 = decode a-decode b := by
  simp only [sub,add_value,negate_value,sub_eq_add_neg]

private def product (kernel : Fraction → Fraction → Fraction × Nat) (a b : SignedFraction) :
    SignedFraction × Nat :=
  let raw := kernel a.fields b.fields
  finish (⟨a.negative != b.negative,raw.1⟩,raw.2+2)

def mul (a b : SignedFraction) : SignedFraction × Nat := product BinaryRational.mul a b

def div (a b : SignedFraction) : SignedFraction × Nat := product BinaryRational.div a b

theorem mul_value (a b : SignedFraction) : decode (mul a b).1 = decode a*decode b := by
  change decode (reduce _).1 = _
  rw [reduce_value]
  cases x : a.negative <;> cases y : b.negative <;>
    simp [decode_sign,x,y,RawNonnegativeRational.Code.value_mul,NNRat.cast_mul]

theorem div_value (a b : SignedFraction) : decode (div a b).1 = decode a/decode b := by
  change decode (reduce _).1 = _
  rw [reduce_value]
  cases x : a.negative <;> cases y : b.negative <;>
    simp [decode_sign,x,y,RawNonnegativeRational.Code.value_div,NNRat.cast_div,div_neg,neg_div]

private theorem product_length {xs ys : Bits} {B : Nat}
    (hx : xs.length ≤ B) (hy : ys.length ≤ B) : (mulCanonical xs ys).1.length ≤ 3*B+1 := by
  have ht := (trim_spec (BinaryArithmetic.mul xs ys).1).2.2.1
  have hm := (mul_spec xs ys).2.1
  change (trim (BinaryArithmetic.mul xs ys).1).1.length ≤ _
  omega

private theorem addRaw_bounds {a b : SignedFraction} {B : Nat}
    (ha : StoredBounded a.fields B) (hb : StoredBounded b.fields B) :
    StoredBounded (addRaw a b).1.fields (3*B+2) ∧ (addRaw a b).2 ≤ 4096*(B+1)^2+12 := by
  have left := (canonical_charges ha.1 hb.2).2
  have right := (canonical_charges hb.1 ha.2).2
  have den := (canonical_charges ha.2 hb.2).2
  have numerator := BinarySigned.add_bounds
    (a := ⟨a.negative,(mulCanonical a.fields.num b.fields.den).1⟩)
    (b := ⟨b.negative,(mulCanonical b.fields.num a.fields.den).1⟩)
    (product_length ha.1 hb.2) (product_length hb.1 ha.2)
  constructor
  · exact ⟨numerator.1,(product_length ha.2 hb.2).trans (Nat.le_succ _)⟩
  · simp only [addRaw]
    have linear : 256*(3*B+1+2) ≤ 2560*(B+1)^2 := by nlinarith
    omega

/-- A uniform bound for one normalized binary arithmetic or comparison
operation with two operand fields of at most `B` bits each. -/
def stepBudget (B : Nat) : Nat := 4096*(B+1)^2+BinaryRationalNormalize.budgetBits (3*B+2)+16

theorem stepBudget_mono {B C : Nat} (width : B ≤ C) : stepBudget B ≤ stepBudget C := by
  unfold stepBudget BinaryRationalNormalize.budgetBits BinaryEuclidean.stepBudget
  gcongr

private theorem finish_bounds {raw : SignedFraction × Nat} {B : Nat}
    (fits : StoredBounded raw.1.fields (3*B+2)) (work : raw.2 ≤ 4096*(B+1)^2+16) :
    StoredBounded (finish raw).1.fields (3*B+2) ∧ (finish raw).2 ≤ stepBudget B := by
  have paid := reduce_paid fits
  refine ⟨BinaryRationalNormalize.reduce_width fits,?_⟩
  dsimp only [finish,stepBudget]
  omega

theorem add_bounds {a b : SignedFraction} {B : Nat}
    (ha : StoredBounded a.fields B) (hb : StoredBounded b.fields B) :
    StoredBounded (add a b).1.fields (3*B+2) ∧ (add a b).2 ≤ stepBudget B := by
  obtain ⟨fits,paid⟩ := addRaw_bounds ha hb
  exact finish_bounds fits (by omega)

theorem sub_bounds {a b : SignedFraction} {B : Nat}
    (ha : StoredBounded a.fields B) (hb : StoredBounded b.fields B) :
    StoredBounded (sub a b).1.fields (3*B+2) ∧ (sub a b).2 ≤ stepBudget B := by
  obtain ⟨fits,paid⟩ := addRaw_bounds (b := negate b) ha hb
  refine ⟨BinaryRationalNormalize.reduce_width fits,?_⟩
  have normalized := reduce_paid fits
  dsimp only [sub,add,finish,stepBudget]
  omega

theorem mul_bounds {a b : SignedFraction} {B : Nat}
    (ha : StoredBounded a.fields B) (hb : StoredBounded b.fields B) :
    StoredBounded (mul a b).1.fields (3*B+2) ∧ (mul a b).2 ≤ stepBudget B := by
  have bound : StoredBounded (BinaryRational.mul a.fields b.fields).1 (3*B+2) :=
    ⟨(product_length ha.1 hb.1).trans (Nat.le_succ _),(product_length ha.2 hb.2).trans (Nat.le_succ _)⟩
  have paid := BinaryRational.mul_charge ha hb
  exact finish_bounds bound (show (BinaryRational.mul a.fields b.fields).2+2 ≤ 4096*(B+1)^2+16 by omega)

theorem div_bounds {a b : SignedFraction} {B : Nat}
    (ha : StoredBounded a.fields B) (hb : StoredBounded b.fields B) :
    StoredBounded (div a b).1.fields (3*B+2) ∧ (div a b).2 ≤ stepBudget B := by
  have bound : StoredBounded (BinaryRational.div a.fields b.fields).1 (3*B+2) := by
    unfold BinaryRational.div
    dsimp only
    split
    · exact ⟨by simp [BinaryRational.zero],by simp [BinaryRational.zero]⟩
    · exact ⟨(product_length ha.1 hb.2).trans (Nat.le_succ _),(product_length ha.2 hb.1).trans (Nat.le_succ _)⟩
  have paid := BinaryRational.div_charge ha hb
  exact finish_bounds bound (show (BinaryRational.div a.fields b.fields).2+2 ≤ 4096*(B+1)^2+16 by omega)

/-- Compare by signed cross-products and keep their binary execution fee. -/
def less (a b : SignedFraction) : Bool × Nat :=
  let left := mulCanonical a.fields.num b.fields.den
  let right := mulCanonical b.fields.num a.fields.den
  let ord := BinarySigned.less ⟨a.negative,left.1⟩ ⟨b.negative,right.1⟩
  (ord.1,left.2+right.2+ord.2+4)

theorem less_value (a b : SignedFraction) : (less a b).1 = true ↔ decode a < decode b := by
  unfold less
  dsimp only
  rw [BinarySigned.less_decode,signedCross ⟨a.negative,a.fields.num⟩ b.fields.den,
    signedCross ⟨b.negative,b.fields.num⟩ a.fields.den]
  have aPos : (0 : ℚ) < value a.fields.den := by exact_mod_cast a.fields.den_pos
  have bPos : (0 : ℚ) < value b.fields.den := by exact_mod_cast b.fields.den_pos
  simp only [decode,div_lt_div_iff₀ aPos bPos]
  norm_cast

theorem less_paid {a b : SignedFraction} {B : Nat}
    (ha : StoredBounded a.fields B) (hb : StoredBounded b.fields B) : (less a b).2 ≤ stepBudget B := by
  have left := (canonical_charges ha.1 hb.2).2
  have right := (canonical_charges hb.1 ha.2).2
  have order := BinarySigned.less_charge
    (a := ⟨a.negative,(mulCanonical a.fields.num b.fields.den).1⟩)
    (b := ⟨b.negative,(mulCanonical b.fields.num a.fields.den).1⟩)
    (product_length ha.1 hb.2) (product_length hb.1 ha.2)
  have linear : 1024*(3*B+1+2) ≤ 3072*(B+1)^2 := by nlinarith
  simp only [less,stepBudget]
  omega

end DirectedFlowCutGap.MeasuredSignedRational
