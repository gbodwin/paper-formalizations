import DirectedFlowCutGap.PhysicalCertificateMaskReads
import DirectedFlowCutGap.BinaryFractionalRows

/-! Store the original binary price fields once. A query checks the row-major
edge index, reads both stored words from the retained heaps, and validates
the denominator before returning the unreduced fraction. -/
namespace DirectedFlowCutGap.AddressedRefutationPrices

open BinaryArithmetic (Bits value)
open BinaryRational (Fraction StoredBounded)
open RationalExactEdgeOracle (Edge)
open PhysicalCertificateMaskReads (CachedMask prepareWordCache lookupWordCache
  wordCachePrepBudget wordCacheLookupBudget)

structure Prepared where
  numerators : CachedMask
  denominators : CachedMask
  operations : Nat

def prepare {n : Nat} (prices : Vector Fraction (n*n)) (source : Bits) : Prepared :=
  let nums := prepareWordCache (prices.map Fraction.num) source
  let dens := prepareWordCache (prices.map Fraction.den) source
  ⟨nums,dens,nums.operations+dens.operations+4*(n*n)+4⟩

def prepBudget {R : Type*} [Semiring R] (n width : R) : R :=
  2*wordCachePrepBudget (n*n) width+4*(n*n)+4

theorem prepare_paid {n width : Nat} (prices : Vector Fraction (n*n)) (source : Bits)
    (fits : ∀ i : Fin (n*n), StoredBounded prices[i.val] width) :
    (prepare prices source).operations ≤ prepBudget n width := by
  have numFits (i : Fin (n*n)) : (prices.map Fraction.num)[i.val].length ≤ width := by
    rw [Vector.getElem_map]
    exact (fits i).1
  have denFits (i : Fin (n*n)) : (prices.map Fraction.den)[i.val].length ≤ width := by
    rw [Vector.getElem_map]
    exact (fits i).2
  have paid := Nat.add_le_add
    (PhysicalCertificateMaskReads.prepareWordCache_paid _ source numFits)
    (PhysicalCertificateMaskReads.prepareWordCache_paid _ source denFits)
  exact (Nat.add_le_add_right (Nat.add_le_add_right paid _) _).trans_eq
    (by unfold prepBudget; rw [Nat.two_mul])

def lookup {n : Nat} (ready : Prepared) (e : Edge n) : Option (Fraction × Nat) := do
  let address := MachineRowMajorMaskRead.locate e
  let ([num],numFee) ← lookupWordCache ready.numerators [address.1] | none
  let ([den],denFee) ← lookupWordCache ready.denominators [address.1] | none
  let checked := BinaryRational.fromBits num den
  let price ← checked.1
  return (price,address.2+numFee+denFee+checked.2+4)

def lookupBudget {R : Type*} [Semiring R] (n width : R) : R :=
  PhysicalCertificateMaskReads.checkedEdgeIndexCost n+2*wordCacheLookupBudget (n*n) 1 width+12*(width+1)+4

theorem lookup_spec {n width : Nat} (prices : Vector Fraction (n*n)) (source : Bits)
    (e : Edge n) (fits : ∀ i : Fin (n*n), StoredBounded prices[i.val] width) :
    ∃ fee ≤ lookupBudget n width,
      lookup (prepare prices source) e = some (prices[(finProdFinEquiv e).val],fee) := by
  let index := (MachineRowMajorMaskRead.locate e).1
  let price := prices[index.val]
  have numFits (i : Fin (n*n)) : (prices.map Fraction.num)[i.val].length ≤ width := by
    rw [Vector.getElem_map]
    exact (fits i).1
  have denFits (i : Fin (n*n)) : (prices.map Fraction.den)[i.val].length ≤ width := by
    rw [Vector.getElem_map]
    exact (fits i).2
  obtain ⟨numFee,numPaid,numResult⟩ := PhysicalCertificateMaskReads.lookupWordCache_spec
    (prices.map Fraction.num) source [index] numFits
  obtain ⟨denFee,denPaid,denResult⟩ := PhysicalCertificateMaskReads.lookupWordCache_spec
    (prices.map Fraction.den) source [index] denFits
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at numPaid denPaid
  simp only [List.map_cons,List.map_nil,Vector.getElem_map] at numResult denResult
  have valid : (BinaryRational.fromBits price.num price.den).1 = some price := by
    have nonzero : (BinaryArithmetic.isZero price.den).1 ≠ true := by
      intro empty
      exact (Nat.ne_of_gt price.den_pos) ((BinaryArithmetic.isZero_spec price.den).1.mp empty)
    simp only [BinaryRational.fromBits, dite_eq_right nonzero]
  have fromPaid := (BinaryRational.fromBits_charge price.num price.den).trans
    (Nat.mul_le_mul_left 12 (Nat.add_le_add_right (fits index).2 1))
  have indexPaid := MachineRowMajorMaskRead.locate_paid e (Nat.size_le.mpr Nat.lt_two_pow_self)
  let decodeFee := (BinaryRational.fromBits price.num price.den).2
  refine ⟨(MachineRowMajorMaskRead.locate e).2+numFee+denFee+decodeFee+4,?_,?_⟩
  · unfold lookupBudget
    rw [PhysicalCertificateMaskReads.checkedEdgeIndexCost_nat]
    change decodeFee ≤ 12*(width+1) at fromPaid
    omega
  · have indexValue : price = prices[(finProdFinEquiv e).val] := by
      simp only [price,index,MachineRowMajorMaskRead.locate_value]
    rw [← indexValue]
    simp only [lookup,prepare,Bind.bind]
    rw [numResult,denResult]
    simp only [Option.bind_some]
    change (BinaryRational.fromBits price.num price.den).1.bind _ = _
    rw [valid]
    rfl


/-- The fallback branch is unreachable for a prepared typed price vector. -/
def observe {n : Nat} (ready : Prepared) (e : Edge n) : Fraction × Nat :=
  (lookup ready e).getD (BinaryRational.zero,0)

theorem observe_spec {n width : Nat} (prices : Vector Fraction (n*n)) (source : Bits)
    (e : Edge n) (fits : ∀ i : Fin (n*n), StoredBounded prices[i.val] width) :
    (observe (prepare prices source) e).1 = prices[(finProdFinEquiv e).val] ∧
      (observe (prepare prices source) e).2 ≤ lookupBudget n width := by
  obtain ⟨_,paid,ran⟩ := lookup_spec prices source e fits
  rw [observe,ran]
  exact ⟨rfl,paid⟩

def lowerBudget {R : Type*} [Semiring R] (n nodes width : R) : R :=
  prepBudget n width+(nodes+1)*(n*n*(lookupBudget n width+3)+2)+4

theorem lowerBudget_eval (n nodes width : Polynomial Nat) (span : Nat) :
    (lowerBudget n nodes width).eval span = lowerBudget (n.eval span) (nodes.eval span) (width.eval span) := by
  simp [lowerBudget,prepBudget,lookupBudget,wordCachePrepBudget,wordCacheLookupBudget,
    PhysicalCertificateMaskReads.checkedEdgeIndexCost_eval,PhysicalCertificateMaskReads.cacheCost,
    AddressedVectorSetup.heapBudget,AddressedVectorSetup.packBudget,AddressedVectorRead.keyBudget,
    AddressedVectorRead.budget_eval]

theorem lowerBudget_mono {n nn nodes nnodes width wwidth : Nat}
    (dims : n ≤ nn) (size : nodes ≤ nnodes) (bits : width ≤ wwidth) :
    lowerBudget n nodes width ≤ lowerBudget nn nnodes wwidth := by
  have indices := PhysicalCertificateMaskReads.checkedEdgeIndexCost_mono dims
  unfold lowerBudget prepBudget lookupBudget wordCachePrepBudget wordCacheLookupBudget
    PhysicalCertificateMaskReads.cacheCost AddressedVectorSetup.heapBudget AddressedVectorSetup.packBudget
    AddressedVectorRead.keyBudget AddressedVectorRead.budget
  dsimp only [AddressedVectorSetup.heapBudget,AddressedVectorRead.keyBudget]
  gcongr

end DirectedFlowCutGap.AddressedRefutationPrices
