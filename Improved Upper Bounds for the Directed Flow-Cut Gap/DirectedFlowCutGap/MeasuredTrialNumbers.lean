import DirectedFlowCutGap.MeasuredClippedWeights

/-! Compute the clipping precision, learning parameter, price factor and
stored field bound for an actual trial by measured integer operations. -/
namespace DirectedFlowCutGap.MeasuredTrialNumbers

open RawNonnegativeRational (Code)
open MeasuredFactorRounds (nat_bound)

def product (a b : ℕ) : ℕ × ℕ :=
  let r := BinaryRawRational.mul (Code.ofNat a) (Code.ofNat b)
  (r.1.num,r.2)

def plus (a b : ℕ) : ℕ × ℕ :=
  let r := BinaryRawRational.add (Code.ofNat a) (Code.ofNat b)
  (r.1.num,r.2)

theorem product_eq (a b : ℕ) : (product a b).1 = a*b := by
  simp only [product,BinaryRawRational.mul_value,Code.mul,Code.ofNat]

theorem plus_eq (a b : ℕ) : (plus a b).1 = a+b := by
  simp only [plus,BinaryRawRational.add_value,Code.add,Code.ofNat,Nat.mul_one]

private theorem fit {a x : ℕ} (le : a ≤ x) : (Code.ofNat a).Bounded x :=
  Code.bounded_mono (nat_bound a) ((Nat.size_le.mpr a.lt_two_pow_self).trans le)

theorem product_paid {a b x : ℕ} (aa : a ≤ x) (bb : b ≤ x) :
    (product a b).2 ≤ BinaryRawRational.budget x :=
  BinaryRawRational.mul_paid (fit aa) (fit bb)

theorem plus_paid {a b x : ℕ} (aa : a ≤ x) (bb : b ≤ x) :
    (plus a b).2 ≤ BinaryRawRational.budget x :=
  BinaryRawRational.add_paid (fit aa) (fit bb)

structure Controls where
  precision : ℕ
  learning : ℕ
  factor : ℕ
  width : ℕ

def run (n m input a : ℕ) : Controls × ℕ :=
  let k := product a m
  let N := product n k.1
  let b := product 5 a
  let bits := BinaryNaturalView.encode k.1
  let twice := product 2 bits.1.length
  let stored := plus twice.1 input
  let width := plus stored.1 2
  (⟨k.1,N.1,b.1,width.1⟩,k.2+N.2+b.2+bits.2+twice.2+stored.2+width.2+bits.1.length+9)

theorem run_eq (n m input a : ℕ) : (run n m input a).1 =
    ⟨a*m,n*(a*m),5*a,MeasuredPrunedTrial.width a m input⟩ := by
  simp only [run,product_eq,plus_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len,
    MeasuredPrunedTrial.width,RationalClippedInputWidths.width]
  congr 1
  omega

def span {R : Type*} [Semiring R] (x : R) := x+2*x+2*(x*(2*x))+5

def budget {R : Type*} [Semiring R] (x : R) :=
  6*BinaryRawRational.budget (span x)+16*(span x+1)^2+span x+9

theorem run_paid {n m x a : ℕ} (dim : n ≤ x) (inside : a ≤ n) (scale : m ≤ 2*x) :
    (run n m x a).2 ≤ budget x := by
  let k := product a m
  let bits := BinaryNaturalView.encode k.1
  let twice := product 2 bits.1.length
  let stored := plus twice.1 x
  let W := span x
  have xw : x ≤ W := by unfold W span; omega
  have aw := inside.trans (dim.trans xw)
  have kw : k.1 ≤ x*(2*x) := by
    unfold k
    rw [product_eq]
    exact Nat.mul_le_mul (inside.trans dim) scale
  have len : bits.1.length ≤ x*(2*x) := by
    rw [show bits.1 = k.1.bits from BinaryNaturalView.encode_bits _,Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr k.1.lt_two_pow_self).trans kw
  have tw : twice.1 = 2*bits.1.length := product_eq ..
  have sw : stored.1 = twice.1+x := plus_eq ..
  have a1 : k.2 ≤ BinaryRawRational.budget W := product_paid aw (by unfold W span; omega)
  have a2 := product_paid (dim.trans xw) (show k.1 ≤ W by unfold W span; omega)
  have a3 := product_paid (show 5 ≤ W by unfold W span; omega) aw
  have a4 : bits.2 ≤ 16*(W+1)^2 := (BinaryNaturalView.encode_paid k.1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      have small := Nat.size_le.mpr k.1.lt_two_pow_self
      unfold W span
      omega) 2))
  have a5 : twice.2 ≤ BinaryRawRational.budget W :=
    product_paid (by unfold W span; omega) (by unfold W span; omega)
  have a6 : stored.2 ≤ BinaryRawRational.budget W :=
    plus_paid (by unfold W span; omega) xw
  have a7 := plus_paid (show stored.1 ≤ W by unfold W span; omega) (show 2 ≤ W by unfold W span; omega)
  have lw : bits.1.length ≤ W := by unfold W span; omega
  change k.2+(product n k.1).2+(product 5 a).2+bits.2+twice.2+stored.2+(plus stored.1 2).2+
    bits.1.length+9 ≤ 6*BinaryRawRational.budget W+16*(W+1)^2+W+9
  omega

end DirectedFlowCutGap.MeasuredTrialNumbers
