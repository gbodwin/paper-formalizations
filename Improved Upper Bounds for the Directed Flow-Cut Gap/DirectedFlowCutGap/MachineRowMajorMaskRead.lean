import DirectedFlowCutGap.MachineCanonicalWordArithmetic
import DirectedFlowCutGap.StoredCorridorCutMask
import DirectedFlowCutGap.CachedBinaryIndex
import DirectedFlowCutGap.CandidateEnumeration

/-! Compute and check the packed mask position using the address word
produced by the machine multiplication and addition tables. -/
namespace DirectedFlowCutGap.MachineRowMajorMaskRead

open BinaryArithmetic (Bits value canonical_values)
open BinaryNaturalView (encode encode_bits encode_value encode_paid)
open MachineCanonicalWordArithmetic (sum product sum_spec product_spec sumBudget productBudget
  sumBudget_mono productBudget_mono)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)

set_option maxRecDepth 4096

private def address {n : ℕ} (e : Edge n) : Bits × ℕ :=
  let dimension := encode n
  let source := encode e.1.val
  let target := encode e.2.val
  let base := product dimension.1 source.1
  let offset := sum target.1 base.1
  (offset.1,dimension.2+source.2+target.2+base.2+offset.2+4)

private theorem address_value {n : ℕ} (e : Edge n) :
    value (address e).1 = (finProdFinEquiv e).val := by
  simp only [address,(sum_spec _ _).1,(product_spec _ _).1,canonical_values,encode_value,
    finProdFinEquiv_apply_val]

private theorem address_width {n : ℕ} (e : Edge n) :
    (address e).1.length = (finProdFinEquiv e).val.size := by
  let column := (encode e.2.val).1
  let base := (product (encode n).1 (encode e.1.val).1).1
  let reference := (BinaryArithmetic.addCanonical column base).1
  have same : (address e).1 = reference := (sum_spec column base).1
  have canonical := canonical_values column base
  have words : reference.length = (value reference).size :=
    canonical.2.2.1.trans (congrArg Nat.size canonical.1.symm)
  have number : value reference = (finProdFinEquiv e).val :=
    (congrArg value same).symm.trans (address_value e)
  exact (congrArg List.length same).trans (words.trans (congrArg Nat.size number))

private def position {n : ℕ} (e : Edge n) (offset : Bits)
    (correct : value offset = (finProdFinEquiv e).val) : Fin (n*n) × ℕ :=
  let checked := CachedBinaryIndex.compute (n*n) offset
  have same : checked.address = (finProdFinEquiv e).val :=
    (CachedBinaryIndex.values (n*n) offset).1.trans correct
  (⟨checked.address,same.symm ▸ (finProdFinEquiv e).isLt⟩,checked.work)

private theorem position_value {n : ℕ} (e : Edge n) (offset : Bits)
    (correct : value offset = (finProdFinEquiv e).val) :
    (position e offset correct).1 = finProdFinEquiv e :=
  Fin.ext ((CachedBinaryIndex.values (n*n) offset).1.trans correct)

def locate {n : ℕ} (e : Edge n) : Fin (n*n) × ℕ :=
  let offset := address e
  let checked := position e offset.1 (address_value e)
  (checked.1,offset.2+checked.2+2)

theorem locate_value {n : ℕ} (e : Edge n) : (locate e).1 = finProdFinEquiv e := by
  simp only [locate,position_value]

def read {n : ℕ} (mask : Mask n) (e : Edge n) : Bool × ℕ :=
  let checked := locate e
  (mask.get checked.1,checked.2)

theorem read_value {n : ℕ} (mask : Mask n) (e : Edge n) :
    (read mask e).1 = (StoredCorridorCutMask.read mask e).1 := by
  simp only [read,locate_value]
  rfl

def budget (width : ℕ) : ℕ :=
  48*(width+1)^2+productBudget (2*width)+sumBudget (3*width)+128*(2*width+2)^2+6

theorem budget_mono {a b : ℕ} (fits : a ≤ b) : budget a ≤ budget b := by
  have productWork := productBudget_mono (Nat.mul_le_mul_left 2 fits)
  have sumWork := sumBudget_mono (Nat.mul_le_mul_left 3 fits)
  unfold budget
  gcongr

theorem read_paid {n width : ℕ} (mask : Mask n) (e : Edge n) (fits : n.size ≤ width) :
    (read mask e).2 ≤ budget width := by
  let dimension := encode n
  let source := encode e.1.val
  let target := encode e.2.val
  let base := product dimension.1 source.1
  let offset := sum target.1 base.1
  have sourceFits := (Nat.size_le_size e.1.isLt.le).trans fits
  have targetFits := (Nat.size_le_size e.2.isLt.le).trans fits
  have dimWidth : dimension.1.length ≤ width := by simpa only [dimension,encode_bits,Nat.size_eq_bits_len] using fits
  have srcWidth : source.1.length ≤ width := by simpa only [source,encode_bits,Nat.size_eq_bits_len] using sourceFits
  have dstWidth : target.1.length ≤ width := by simpa only [target,encode_bits,Nat.size_eq_bits_len] using targetFits
  have baseWidth : base.1.length ≤ 2*width := by
    simp only [base,dimension,source,(product_spec _ _).1,canonical_values,encode_value]
    exact (CandidateEnumeration.size_mul_le n e.1.val).trans (by omega)
  have dimensions : (n*n).size ≤ 2*width := (CandidateEnumeration.size_mul_le n n).trans (by omega)
  have offsetWidth : (address e).1.length ≤ 2*width := by
    rw [address_width]
    exact (Nat.size_le_size (finProdFinEquiv e).isLt.le).trans dimensions
  have enc (k : ℕ) (bound : k.size ≤ width) : (encode k).2 ≤ 16*(width+1)^2 :=
    (encode_paid k).trans (by gcongr)
  have mul := (product_spec dimension.1 source.1).2.trans
    (productBudget_mono (show dimension.1.length+source.1.length ≤ 2*width by omega))
  have add := (sum_spec target.1 base.1).2.trans
    (sumBudget_mono (show target.1.length+base.1.length ≤ 3*width by omega))
  have checked := CachedBinaryIndex.paid (address e).1 offsetWidth dimensions
  change dimension.2+source.2+target.2+base.2+offset.2+4+
    (CachedBinaryIndex.compute (n*n) (address e).1).work+2 ≤ _
  have dimFee : dimension.2 ≤ _ := enc n fits
  have srcFee : source.2 ≤ _ := enc e.1.val sourceFits
  have dstFee : target.2 ≤ _ := enc e.2.val targetFits
  change base.2 ≤ _ at mul
  change offset.2 ≤ _ at add
  unfold budget
  omega

theorem locate_paid {n width : ℕ} (e : Edge n) (fits : n.size ≤ width) :
    (locate e).2 ≤ budget width :=
  read_paid (StoredCorridorCutMask.empty n) e fits

def writeAt {n : ℕ} (mask : Mask n) (index : Fin (n*n)) (bit : Bool) : Mask n :=
  mask.set index.val bit index.isLt

/-- Reserve a full stored vector copy even when the runtime updates a
unique buffer in place. -/
def patchBudget (n : ℕ) : ℕ := EncodedRoundingInput.arrayBound (n*n)+1

def write {n : ℕ} (mask : Mask n) (e : Edge n) (bit : Bool) : Mask n × ℕ :=
  let checked := locate e
  (writeAt mask checked.1 bit,checked.2+patchBudget n)

theorem write_value {n : ℕ} (mask : Mask n) (e : Edge n) (bit : Bool) :
    (write mask e bit).1 = mask.set (finProdFinEquiv e).val bit (finProdFinEquiv e).isLt := by
  simp only [write,writeAt,locate_value]

theorem write_member {n : ℕ} (mask : Mask n) (e query : Edge n) (bit : Bool) :
    query ∈ StoredCorridorCutMask.toCut (write mask e bit).1 ↔
      if e = query then bit = true else query ∈ StoredCorridorCutMask.toCut mask := by
  by_cases same : e = query
  · subst query
    simp only [write_value,ite_true,StoredCorridorCutMask.mem_toCut,StoredCorridorCutMask.read,
      EncodedArrayStorage.readCallback,Vector.getElem_set_self]
  · have different : (finProdFinEquiv e).val ≠ (finProdFinEquiv query).val :=
      fun eq => same (finProdFinEquiv.injective (Fin.ext eq))
    simp only [write_value,ite_eq_right same,StoredCorridorCutMask.mem_toCut,StoredCorridorCutMask.read,
      EncodedArrayStorage.readCallback,Vector.getElem_set_ne _ _ different]

def writeBudget (n width : ℕ) : ℕ := budget width+patchBudget n

theorem write_paid {n width : ℕ} (mask : Mask n) (e : Edge n) (bit : Bool) (fits : n.size ≤ width) :
    (write mask e bit).2 ≤ writeBudget n width := by
  exact Nat.add_le_add_right (locate_paid e fits) _

end DirectedFlowCutGap.MachineRowMajorMaskRead
