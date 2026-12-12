import DirectedFlowCutGap.PhysicalCertificateMaskReads
import DirectedFlowCutGap.BinaryRational

/-! Install and read unreduced binary fractions at typed vector indices.
The cached fields retain the exact numerator and denominator bit lists. -/
namespace DirectedFlowCutGap.AddressedFractionFieldCache

open BinaryArithmetic (Bits)
open BinaryRational (Fraction StoredBounded)
open PhysicalCertificateMaskReads (CachedMask prepareWordCache lookupWordCache
  wordCachePrepBudget wordCacheLookupBudget)

structure Prepared where
  numerators : CachedMask
  denominators : CachedMask
  operations : Nat

def prepare {size : Nat} (entries : Vector Fraction size) (source : Bits) : Prepared :=
  let nums := prepareWordCache (entries.map Fraction.num) source
  let dens := prepareWordCache (entries.map Fraction.den) source
  ⟨nums,dens,nums.operations+dens.operations+4*size+4⟩

def prepBudget {R : Type*} [Semiring R] (size width : R) : R :=
  2*wordCachePrepBudget size width+4*size+4

theorem prepare_paid {size width : Nat} (entries : Vector Fraction size) (source : Bits)
    (fits : ∀ i : Fin size, StoredBounded entries[i.val] width) :
    (prepare entries source).operations ≤ prepBudget size width := by
  have numFits (i : Fin size) : (entries.map Fraction.num)[i.val].length ≤ width := by
    simpa only [Vector.getElem_map] using (fits i).1
  have denFits (i : Fin size) : (entries.map Fraction.den)[i.val].length ≤ width := by
    simpa only [Vector.getElem_map] using (fits i).2
  have paid := Nat.add_le_add
    (PhysicalCertificateMaskReads.prepareWordCache_paid _ source numFits)
    (PhysicalCertificateMaskReads.prepareWordCache_paid _ source denFits)
  exact (Nat.add_le_add_right (Nat.add_le_add_right paid _) _).trans_eq
    (by unfold prepBudget; rw [Nat.two_mul])

def lookup {size : Nat} (ready : Prepared) (index : Fin size) : Option (Fraction × Nat) := do
  let ([num],numFee) ← lookupWordCache ready.numerators [index] | none
  let ([den],denFee) ← lookupWordCache ready.denominators [index] | none
  let checked := BinaryRational.fromBits num den
  let fraction ← checked.1
  return (fraction,numFee+denFee+checked.2+4)

def lookupBudget {R : Type*} [Semiring R] (size width : R) : R :=
  2*wordCacheLookupBudget size 1 width+12*(width+1)+4

theorem lookup_spec {size width : Nat} (entries : Vector Fraction size) (source : Bits)
    (index : Fin size) (fits : ∀ i : Fin size, StoredBounded entries[i.val] width) :
    ∃ fee ≤ lookupBudget size width, lookup (prepare entries source) index = some (entries[index.val],fee) := by
  let fraction := entries[index.val]
  have numFits (i : Fin size) : (entries.map Fraction.num)[i.val].length ≤ width := by
    simpa only [Vector.getElem_map] using (fits i).1
  have denFits (i : Fin size) : (entries.map Fraction.den)[i.val].length ≤ width := by
    simpa only [Vector.getElem_map] using (fits i).2
  obtain ⟨numFee,numPaid,numResult⟩ := PhysicalCertificateMaskReads.lookupWordCache_spec
    (entries.map Fraction.num) source [index] numFits
  obtain ⟨denFee,denPaid,denResult⟩ := PhysicalCertificateMaskReads.lookupWordCache_spec
    (entries.map Fraction.den) source [index] denFits
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at numPaid denPaid
  simp only [List.map_cons,List.map_nil,Vector.getElem_map] at numResult denResult
  have valid : (BinaryRational.fromBits fraction.num fraction.den).1 = some fraction := by
    have nonzero : (BinaryArithmetic.isZero fraction.den).1 ≠ true := by
      intro empty
      exact Nat.ne_of_gt fraction.den_pos ((BinaryArithmetic.isZero_spec fraction.den).1.mp empty)
    simp only [BinaryRational.fromBits,dite_eq_right nonzero]
  let decodeFee := (BinaryRational.fromBits fraction.num fraction.den).2
  have fromPaid : decodeFee ≤ 12*(width+1) :=
    (BinaryRational.fromBits_charge fraction.num fraction.den).trans
      (Nat.mul_le_mul_left 12 (Nat.add_le_add_right (fits index).2 1))
  refine ⟨numFee+denFee+decodeFee+4,?_,?_⟩
  · unfold lookupBudget
    omega
  · simp only [lookup,prepare,Bind.bind]
    rw [numResult,denResult]
    simp only [Option.bind_some]
    change (BinaryRational.fromBits fraction.num fraction.den).1.bind _ = _
    rw [valid]
    rfl

/-- The fallback branch is unreachable for a prepared typed fraction vector. -/
def observe {size : Nat} (ready : Prepared) (index : Fin size) : Fraction × Nat :=
  (lookup ready index).getD (BinaryRational.zero,0)

theorem observe_spec {size width : Nat} (entries : Vector Fraction size) (source : Bits)
    (index : Fin size) (fits : ∀ i : Fin size, StoredBounded entries[i.val] width) :
    (observe (prepare entries source) index).1 = entries[index.val] ∧
      (observe (prepare entries source) index).2 ≤ lookupBudget size width := by
  obtain ⟨_,fee,ran⟩ := lookup_spec entries source index fits
  rw [observe,ran]
  exact ⟨rfl,fee⟩

end DirectedFlowCutGap.AddressedFractionFieldCache
