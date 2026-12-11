import DirectedFlowCutGap.MachineCanonicalWordArithmetic
import DirectedFlowCutGap.MachineNaturalDifference
import DirectedFlowCutGap.MachineNaturalCompare
import DirectedFlowCutGap.BinarySigned

/-! Signed addition with addressed comparison, sum, subtraction and
trimming. The output uses the reference canonical zero convention. -/
namespace DirectedFlowCutGap.MachineSignedWordArithmetic

open BinaryArithmetic (Bits value)
open BinarySigned (Signed)

private def zero (word : Bits) := MachineNaturalCompare.runWords word []

private theorem zero_flag (word : Bits) : (zero word).1 = (BinaryArithmetic.isZero word).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [zero,(MachineNaturalCompare.runWords_spec _ _).1,(BinaryArithmetic.lessEqual_spec _ _).1,
    (BinaryArithmetic.isZero_spec _).1]
  change value word ≤ 0 ↔ value word = 0
  omega

private def normalize (negative : Bool) (word : Bits) : Signed × ℕ :=
  let clean := MachineNaturalTrim.runWord word
  let empty := zero clean.1
  (⟨negative && !empty.1,clean.1⟩,clean.2+empty.2+8)

private def normalizeBudget (width : ℕ) : ℕ :=
  MachineNaturalTrim.budget width+MachineNaturalCompare.wordBudget width+8

private theorem normalize_words (sign : Bool) (word : Bits) :
    (normalize sign word).1 = (BinarySigned.normalize sign word).1 := by
  simp only [normalize,BinarySigned.normalize,(MachineNaturalTrim.runWord_spec _).1,zero_flag]

private theorem normalize_paid {word : Bits} (sign : Bool) {width : ℕ} (fits : word.length ≤ width) :
    (normalize sign word).2 ≤ normalizeBudget width := by
  let clean := MachineNaturalTrim.runWord word
  have trimmed := (MachineNaturalTrim.runWord_spec word).2.trans (MachineNaturalTrim.budget_mono fits)
  have cleanFit : clean.1.length ≤ width := by
    change (MachineNaturalTrim.runWord word).1.length ≤ _
    rw [(MachineNaturalTrim.runWord_spec word).1]
    exact (BinaryArithmetic.trim_spec word).2.2.1.trans fits
  have tested : (zero clean.1).2 ≤ MachineNaturalCompare.wordBudget width :=
    (MachineNaturalCompare.runWords_spec clean.1 []).2.trans
      (MachineNaturalCompare.wordBudget_mono (by simpa only [List.length_nil,add_zero] using cleanFit))
  exact Nat.add_le_add_right (Nat.add_le_add trimmed tested) 8

private def difference (left right : Bits) : Bits × ℕ :=
  let raw := MachineNaturalDifference.runWords left right
  let clean := MachineNaturalTrim.runWord raw.1
  (clean.1,raw.2+clean.2+4)

private theorem difference_words {left right : Bits} (ordered : value right ≤ value left) :
    (difference left right).1 = (BinaryDivision.sub left right).1 := by
  have notLess : ¬ (BinaryArithmetic.compare left right).less = true :=
    fun flag => (not_lt_of_ge ordered) ((BinaryArithmetic.compare_spec left right).1.mp flag)
  unfold difference BinaryDivision.sub
  dsimp only
  rw [ite_eq_right notLess,(MachineNaturalTrim.runWord_spec _).1,(MachineNaturalDifference.runWords_spec _ _).1]

private theorem difference_bounds (left right : Bits) :
    (difference left right).1.length ≤ left.length ∧
      (difference left right).2 ≤ MachineNaturalDifference.wordBudget (left.length+right.length)+
        MachineNaturalTrim.budget (left.length+right.length)+4 := by
  let raw := MachineNaturalDifference.runWords left right
  have len : raw.1.length = left.length := by
    change (MachineNaturalDifference.runWords left right).1.length = _
    rw [(MachineNaturalDifference.runWords_spec left right).1]
    exact (BinaryDivision.subtractCore_bounds false left right).1
  have rawFee := (MachineNaturalDifference.runWords_spec left right).2
  have trimFee := (MachineNaturalTrim.runWord_spec raw.1).2.trans
    (MachineNaturalTrim.budget_mono (by omega : raw.1.length ≤ left.length+right.length))
  unfold difference
  constructor
  · dsimp only
    rw [(MachineNaturalTrim.runWord_spec _).1]
    exact (BinaryArithmetic.trim_spec raw.1).2.2.1.trans len.le
  · exact Nat.add_le_add_right (Nat.add_le_add rawFee trimFee) 4

private theorem compare_flag (left right : Bits) :
    (!(MachineNaturalCompare.runWords right left).1) = (BinaryArithmetic.compare left right).less := by
  obtain ⟨seen,_⟩ := MachineNaturalCompare.runWords_spec right left
  have positive : (MachineNaturalCompare.runWords right left).1 = true ↔ value right ≤ value left := by
    rw [seen,(BinaryArithmetic.lessEqual_spec _ _).1]
  have invert : (!(MachineNaturalCompare.runWords right left).1) = true ↔
      ¬ (MachineNaturalCompare.runWords right left).1 = true := by
    cases (MachineNaturalCompare.runWords right left).1 <;> simp
  apply Bool.eq_iff_iff.mpr
  rw [invert,positive,not_le,(BinaryArithmetic.compare_spec _ _).1]

def add (a b : Signed) : Signed × ℕ :=
  if a.negative == b.negative then
    let combined := MachineCanonicalWordArithmetic.sum a.magnitude b.magnitude
    let result := normalize a.negative combined.1
    (result.1,combined.2+result.2+8)
  else
    let compared := MachineNaturalCompare.runWords b.magnitude a.magnitude
    if !compared.1 then
      let remaining := difference b.magnitude a.magnitude
      let result := normalize b.negative remaining.1
      (result.1,compared.2+remaining.2+result.2+12)
    else
      let remaining := difference a.magnitude b.magnitude
      let result := normalize a.negative remaining.1
      (result.1,compared.2+remaining.2+result.2+12)

theorem add_words (a b : Signed) : (add a b).1 = (BinarySigned.add a b).1 := by
  unfold add BinarySigned.add
  split
  · simp only [(MachineCanonicalWordArithmetic.sum_spec _ _).1,normalize_words]
  · dsimp only
    rw [compare_flag]
    split
    next before =>
      have enough : value a.magnitude ≤ value b.magnitude := ((BinaryArithmetic.compare_spec _ _).1.mp before).le
      rw [difference_words enough,normalize_words]
    next after =>
      have enough : value b.magnitude ≤ value a.magnitude :=
        le_of_not_gt (fun h => after ((BinaryArithmetic.compare_spec _ _).1.mpr h))
      rw [difference_words enough,normalize_words]

theorem add_value (a b : Signed) : BinarySigned.decode (add a b).1 = BinarySigned.decode a+BinarySigned.decode b := by
  rw [add_words,BinarySigned.add_decode]

def addBudget (width : ℕ) : ℕ :=
  MachineCanonicalWordArithmetic.sumBudget width+MachineNaturalCompare.wordBudget width+
    MachineNaturalDifference.wordBudget width+MachineNaturalTrim.budget width+normalizeBudget (width+1)+16

private theorem difference_paid {left right : Bits} {width : ℕ} (fits : left.length+right.length ≤ width) :
    (difference left right).2 ≤ MachineNaturalDifference.wordBudget width+MachineNaturalTrim.budget width+4 :=
  (difference_bounds left right).2.trans
    (Nat.add_le_add_right (Nat.add_le_add (MachineNaturalDifference.wordBudget_mono fits)
      (MachineNaturalTrim.budget_mono fits)) 4)

theorem add_paid (a b : Signed) {width : ℕ} (fits : a.magnitude.length+b.magnitude.length ≤ width) :
    (add a b).2 ≤ addBudget width := by
  unfold add
  split
  · let combined := MachineCanonicalWordArithmetic.sum a.magnitude b.magnitude
    have fee : combined.2 ≤ MachineCanonicalWordArithmetic.sumBudget width :=
      (MachineCanonicalWordArithmetic.sum_spec a.magnitude b.magnitude).2.trans
        (MachineCanonicalWordArithmetic.sumBudget_mono fits)
    have length : combined.1.length ≤ width+1 := by
      change (MachineCanonicalWordArithmetic.sum a.magnitude b.magnitude).1.length ≤ _
      rw [(MachineCanonicalWordArithmetic.sum_spec _ _).1]
      exact (BinaryArithmetic.trim_spec _).2.2.1.trans ((MachineNaturalSum.output_length _ _).trans (by omega))
    have clean := normalize_paid a.negative length
    change combined.2+(normalize a.negative combined.1).2+8 ≤ _
    unfold addBudget
    omega
  · let compared := MachineNaturalCompare.runWords b.magnitude a.magnitude
    have comparison : compared.2 ≤ MachineNaturalCompare.wordBudget width :=
      (MachineNaturalCompare.runWords_spec b.magnitude a.magnitude).2.trans (MachineNaturalCompare.wordBudget_mono (by omega))
    dsimp only
    split
    · let rem := difference b.magnitude a.magnitude
      have fee := difference_paid (left:=b.magnitude) (right:=a.magnitude) (by omega : b.magnitude.length+a.magnitude.length ≤ width)
      have length : rem.1.length ≤ width+1 := (difference_bounds _ _).1.trans (by omega)
      have clean := normalize_paid b.negative length
      change compared.2+rem.2+(normalize b.negative rem.1).2+12 ≤ _
      change rem.2 ≤ _ at fee
      unfold addBudget
      omega
    · let rem := difference a.magnitude b.magnitude
      have fee := difference_paid fits
      have length : rem.1.length ≤ width+1 := (difference_bounds _ _).1.trans (by omega)
      have clean := normalize_paid a.negative length
      change compared.2+rem.2+(normalize a.negative rem.1).2+12 ≤ _
      change rem.2 ≤ _ at fee
      unfold addBudget
      omega

end DirectedFlowCutGap.MachineSignedWordArithmetic
