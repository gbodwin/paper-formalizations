import DirectedFlowCutGap.EncodedPortPreparation
import DirectedFlowCutGap.BinaryDivision
import DirectedFlowCutGap.DirectNaturalView

/-! Compare the literal label against retained binary bounds before
subtracting the selected block offset. -/
namespace DirectedFlowCutGap.BinaryPortLabel

open BinaryArithmetic Polynomial
open EncodedPortPreparation (Port decodePort)

structure Bounds (n : ℕ) where
  first : Bits
  second : Bits
  first_value : value first=n
  second_value : value second=2*n

private theorem encode_value (n : ℕ) : value (DirectNaturalView.encode n).1=n := by
  rw [DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]

private theorem encode_length (n : ℕ) : (DirectNaturalView.encode n).1.length=n.size := by
  rw [DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]

private theorem decode_value (word : Bits) : (DirectNaturalView.decode word).1=value word := by
  rw [DirectNaturalView.decode_eq,BinaryNaturalView.decode_value]

def prepare (n : ℕ) : Bounds n × ℕ :=
  let word := DirectNaturalView.encode n
  let twice := addCanonical word.1 word.1
  (⟨word.1,twice.1,encode_value n,by
    rw [(canonical_values ..).1,encode_value]
    omega⟩,word.2+twice.2+4)

def prepareBudget {R : Type*} [Semiring R] (n : R) : R :=
  16*(n+1)^2+32*(n+2)+4

theorem prepare_paid (n : ℕ) : (prepare n).2 ≤ prepareBudget n := by
  let word := DirectNaturalView.encode n
  have length : word.1.length ≤ n := (encode_length n).trans_le (Nat.size_le.mpr Nat.lt_two_pow_self)
  have add := (canonical_charges length length).1
  have enc : word.2 ≤ 16*(n+1)^2 := by
    unfold word
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid n).trans (by gcongr; exact Nat.size_le.mpr Nat.lt_two_pow_self)
  exact Nat.add_le_add_right (Nat.add_le_add enc add) 4

private theorem compare_value (i : ℕ) (bound : Bits) :
    (BinaryArithmetic.compare (DirectNaturalView.encode i).1 bound).less=true ↔ i<value bound := by
  rw [(compare_spec ..).1,encode_value]

private def offset (index bound : Bits) : ℕ × ℕ :=
  let rel := BinaryDivision.sub index bound
  let decoded := DirectNaturalView.decode rel.1
  (decoded.1,rel.2+decoded.2+4)

private theorem offset_value (index bound : Bits) : (offset index bound).1=value index-value bound := by
  simp only [offset,decode_value,(BinaryDivision.sub_spec ..).1]

def decode {n : ℕ} (P : Bounds n) (i : Fin (3*n)) : Port n × ℕ :=
  let index := DirectNaturalView.encode i.val
  let first := BinaryArithmetic.compare index.1 P.first
  if core : first.less=true then
    (.inl ⟨i.val,by simpa only [P.first_value] using (compare_value i.val P.first).mp core⟩,index.2+first.steps+4)
  else
    let second := BinaryArithmetic.compare index.1 P.second
    if source : second.less=true then
      let base := offset index.1 P.first
      have hi : i.val<2*n := by simpa only [P.second_value] using (compare_value i.val P.second).mp source
      (.inr (.inl ⟨base.1,by
        change (offset (DirectNaturalView.encode i.val).1 P.first).1<n
        rw [offset_value,encode_value,P.first_value]
        omega⟩),index.2+first.steps+second.steps+base.2+8)
    else
      let base := offset index.1 P.second
      (.inr (.inr ⟨base.1,by
        change (offset (DirectNaturalView.encode i.val).1 P.second).1<n
        rw [offset_value,encode_value,P.second_value]
        have inside := i.isLt
        omega⟩),index.2+first.steps+second.steps+base.2+8)

theorem decode_value_eq {n : ℕ} (P : Bounds n) (i : Fin (3*n)) :
    (decode P i).1=decodePort i := by
  have first : (BinaryArithmetic.compare (DirectNaturalView.encode i.val).1 P.first).less=true ↔ i.val<n := by
    rw [compare_value,P.first_value]
  have second : (BinaryArithmetic.compare (DirectNaturalView.encode i.val).1 P.second).less=true ↔ i.val<2*n := by
    rw [compare_value,P.second_value]
  by_cases core : i.val<n
  · simp only [decode,decodePort,dite_eq_left (first.mpr core),dite_eq_left core]
  · have no := fun h => core (first.mp h)
    by_cases source : i.val<2*n
    · simp only [decode,decodePort,dite_eq_right no,dite_eq_right core,dite_eq_left (second.mpr source),
        dite_eq_left source,offset_value,encode_value,P.first_value]
    · have late := fun h => source (second.mp h)
      simp only [decode,decodePort,dite_eq_right no,dite_eq_right core,dite_eq_right late,dite_eq_right source,
        offset_value,encode_value,P.second_value]

private theorem offset_paid {index bound : Bits} {B : ℕ} (hi : index.length ≤ B) (hb : bound.length ≤ B)
    (small : value index ≤ B) : (offset index bound).2 ≤ 64*(2*B+1)+16*(B+1)^2+4 := by
  have sub := (BinaryDivision.sub_spec index bound).2.2.trans (by gcongr; omega :
    64*(index.length+bound.length+1) ≤ 64*(2*B+1))
  have size : (BinaryDivision.sub index bound).1.length ≤ B := by
    rw [(BinaryDivision.sub_spec ..).2.1]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((Nat.sub_le _ _).trans small)
  have dec : (DirectNaturalView.decode (BinaryDivision.sub index bound).1).2 ≤ 16*(B+1)^2 := by
    rw [DirectNaturalView.decode_eq]
    exact (BinaryNaturalView.decode_paid _).trans (by gcongr)
  exact Nat.add_le_add_right (Nat.add_le_add sub dec) 4

def decodeBudget {R : Type*} [Semiring R] (n : R) : R :=
  let B := 3*n
  32*(B+1)^2+32*(B+1)+64*(2*B+1)+12

theorem decode_paid {n : ℕ} (P : Bounds n) (i : Fin (3*n))
    (firstFits : P.first.length ≤ 3*n) (secondFits : P.second.length ≤ 3*n) :
    (decode P i).2 ≤ decodeBudget n := by
  let index := DirectNaturalView.encode i.val
  let B := 3*n
  have bound : i.val ≤ B := i.isLt.le
  have length : index.1.length ≤ B :=
    (encode_length _).trans_le ((Nat.size_le.mpr Nat.lt_two_pow_self).trans bound)
  have fee : index.2 ≤ 16*(B+1)^2 := by
    unfold index
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid _).trans (by
      have f := (Nat.size_le.mpr Nat.lt_two_pow_self : i.val.size ≤ i.val).trans bound
      gcongr)
  have compareFee (word : Bits) (fits : word.length ≤ B) : (BinaryArithmetic.compare index.1 word).steps ≤ 16*(B+1) :=
    ((compare_spec ..).2.2).trans (by gcongr; exact max_le length fits)
  have first := compareFee P.first firstFits
  have second := compareFee P.second secondFits
  have value_index : value index.1 ≤ B := (encode_value _).trans_le bound
  have front := offset_paid length firstFits value_index
  have back := offset_paid length secondFits value_index
  unfold decode
  dsimp only
  unfold decodeBudget
  dsimp only
  dsimp only [index,B] at fee first second front back
  split
  · omega
  · split <;> dsimp only <;> omega

theorem prepare_fits (n : ℕ) :
    (prepare n).1.first.length ≤ 3*n ∧ (prepare n).1.second.length ≤ 3*n := by
  have a := encode_length n
  have b := (canonical_values (DirectNaturalView.encode n).1 (DirectNaturalView.encode n).1).2.2.1
  rw [encode_value] at b
  simp only [prepare, a,b]
  have size1 : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have size2 : (n+n).size ≤ n+n := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

end DirectedFlowCutGap.BinaryPortLabel
