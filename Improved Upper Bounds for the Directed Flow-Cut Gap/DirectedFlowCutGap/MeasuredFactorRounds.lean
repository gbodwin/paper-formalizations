import DirectedFlowCutGap.RowPreparedDraw
import DirectedFlowCutGap.BinaryEdgeFamilyControls

/-! Compute the factor-sensitive round count using measured binary
multiplication, addition, division, ceiling and a binary length.
At zero denominator the specification and code both use zero. -/
namespace DirectedFlowCutGap.MeasuredFactorRounds

open scoped NNRat
open RawNonnegativeRational (Code)
open RationalWeakFamily (factorRounds edgeMagnitude)

def compute (N b : ℕ) (mass : Code) : ℕ × ℕ :=
  let twice := BinaryRawRational.mul (Code.ofNat 2) mass
  let shifted := BinaryRawRational.add twice.1 (Code.ofNat N)
  let mag := BinaryRawRational.mul (Code.ofNat N) shifted.1
  let depth := BinaryRawRational.ceil mag.1
  let word := BinaryNaturalView.encode depth.1
  let ratio := BinaryRawRational.div (Code.ofNat N) (Code.ofNat b)
  let block := BinaryRawRational.ceil ratio.1
  let scale := BinaryRawRational.mul (Code.ofNat 2) (Code.ofNat block.1)
  let steps := BinaryRawRational.mul scale.1 (Code.ofNat word.1.length)
  let result := BinaryRawRational.add steps.1 Code.one
  (result.1.num,twice.2+shifted.2+mag.2+depth.2+word.2+ratio.2+block.2+scale.2+
    steps.2+result.2+16*(word.1.length+1)^2+12)

theorem compute_eq (N b : ℕ) (mass : Code) :
    (compute N b mass).1 = factorRounds N mass.value b := by
  simp only [compute,BinaryRawRational.mul_value,BinaryRawRational.add_value,
    BinaryRawRational.div_value,BinaryRawRational.ceil_value,BinaryNaturalView.encode_bits,
    Code.ceil_eq,Code.value_div,Code.value_mul,Code.value_add,Code.value_ofNat,Nat.cast_ofNat,
    Nat.size_eq_bits_len,factorRounds,edgeMagnitude]
  simp only [Code.add,Code.mul,Code.ofNat,Code.one,Nat.mul_one]

def span {R : Type*} [Semiring R] (B : R) : R := 5*B+8

def budget {R : Type*} [Semiring R] (B : R) : R :=
  9*BinaryRawRational.budget (span B)+32*(span B+1)^2+12

private theorem ceil_width {q : Code} {B : ℕ} (fit : q.Bounded B) :
    (BinaryRawRational.ceil q).1.size ≤ B+2 := by
  rw [BinaryRawRational.ceil_value]
  exact (Nat.size_le_size (((Nat.div_le_self ..).trans (Nat.sub_le ..)).trans
    (Code.ceiling_intermediate fit))).trans_eq Nat.size_pow

theorem nat_bound (x : ℕ) : (Code.ofNat x).Bounded x.size :=
  ⟨(Nat.lt_size_self x).le,Nat.one_le_two_pow⟩

set_option maxHeartbeats 1000000 in
theorem compute_paid {N b B : ℕ} {mass : Code} (nFit : N.size ≤ B) (bFit : b.size ≤ B)
    (fit : mass.Bounded B) : (compute N b mass).2 ≤ budget B := by
  let W := span B
  let twice := BinaryRawRational.mul (Code.ofNat 2) mass
  let shifted := BinaryRawRational.add twice.1 (Code.ofNat N)
  let mag := BinaryRawRational.mul (Code.ofNat N) shifted.1
  let depth := BinaryRawRational.ceil mag.1
  let word := BinaryNaturalView.encode depth.1
  let ratio := BinaryRawRational.div (Code.ofNat N) (Code.ofNat b)
  let block := BinaryRawRational.ceil ratio.1
  let scale := BinaryRawRational.mul (Code.ofNat 2) (Code.ofNat block.1)
  let steps := BinaryRawRational.mul scale.1 (Code.ofNat word.1.length)
  let result := BinaryRawRational.add steps.1 Code.one
  have n := Code.bounded_mono (nat_bound N) nFit
  have d := Code.bounded_mono (nat_bound b) bFit
  have two : (Code.ofNat 2).Bounded 1 := ⟨by decide,by decide⟩
  have t : twice.1.Bounded (1+B) := by
    simp only [twice,BinaryRawRational.mul_value]
    exact Code.bounded_mul two fit
  have s : shifted.1.Bounded (1+B+B+1) := by
    simp only [shifted,BinaryRawRational.add_value]
    exact Code.bounded_add t n
  have z : mag.1.Bounded (B+(1+B+B+1)) := by
    simp only [mag,BinaryRawRational.mul_value]
    exact Code.bounded_mul n s
  have q : ratio.1.Bounded (B+B) := by
    simp only [ratio,BinaryRawRational.div_value]
    exact Code.bounded_div n d
  have h : depth.1.size ≤ B+(1+B+B+1)+2 := ceil_width z
  have len : word.1.length ≤ B+(1+B+B+1)+2 := by
    rw [show word.1=depth.1.bits from BinaryNaturalView.encode_bits _,Nat.size_eq_bits_len]
    exact h
  have u : block.1.size ≤ B+B+2 := ceil_width q
  have k := Code.bounded_mono (nat_bound block.1) u
  have p : scale.1.Bounded (1+(B+B+2)) := by
    simp only [scale,BinaryRawRational.mul_value]
    exact Code.bounded_mul two k
  have l := Code.bounded_mono (nat_bound word.1.length)
    ((Nat.size_le.mpr word.1.length.lt_two_pow_self).trans len)
  have r : steps.1.Bounded (1+(B+B+2)+(B+(1+B+B+1)+2)) := by
    simp only [steps,BinaryRawRational.mul_value]
    exact Code.bounded_mul p l
  have lift {x : Code} {v : ℕ} (f : x.Bounded v) (le : v ≤ W) := Code.bounded_mono f le
  have twoW := lift two (by unfold W span; omega)
  have nW := lift n (by unfold W span; omega)
  have a1 : twice.2 ≤ BinaryRawRational.budget W :=
    BinaryRawRational.mul_paid twoW (lift fit (by unfold W span; omega))
  have a2 : shifted.2 ≤ BinaryRawRational.budget W :=
    BinaryRawRational.add_paid (lift t (by unfold W span; omega)) nW
  have a3 : mag.2 ≤ BinaryRawRational.budget W :=
    BinaryRawRational.mul_paid nW (lift s (by unfold W span; omega))
  have a4 : depth.2 ≤ BinaryRawRational.budget W :=
    BinaryRawRational.ceil_paid (lift z (by unfold W span; omega))
  have a5 : ratio.2 ≤ BinaryRawRational.budget W :=
    BinaryRawRational.div_paid nW (lift d (by unfold W span; omega))
  have a6 : block.2 ≤ BinaryRawRational.budget W :=
    BinaryRawRational.ceil_paid (lift q (by unfold W span; omega))
  have a7 : scale.2 ≤ BinaryRawRational.budget W :=
    BinaryRawRational.mul_paid twoW (lift k (by unfold W span; omega))
  have a8 : steps.2 ≤ BinaryRawRational.budget W :=
    BinaryRawRational.mul_paid (lift p (by unfold W span; omega)) (lift l (by unfold W span; omega))
  have a9 : result.2 ≤ BinaryRawRational.budget W :=
    BinaryRawRational.add_paid (lift r (by unfold W span; omega)) (lift Code.bounded_one (Nat.zero_le _))
  have encoded : word.2 ≤ 16*(W+1)^2 := (BinaryNaturalView.encode_paid depth.1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold W span; omega) 2))
  have copied : 16*(word.1.length+1)^2 ≤ 16*(W+1)^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold W span; omega) 2)
  change twice.2+shifted.2+mag.2+depth.2+word.2+ratio.2+block.2+scale.2+
    steps.2+result.2+16*(word.1.length+1)^2+12 ≤ 9*BinaryRawRational.budget W+32*(W+1)^2+12
  omega

end DirectedFlowCutGap.MeasuredFactorRounds
