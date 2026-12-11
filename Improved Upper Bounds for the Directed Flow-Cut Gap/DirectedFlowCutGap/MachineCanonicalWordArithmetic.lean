import DirectedFlowCutGap.MachineNaturalSum
import DirectedFlowCutGap.MachineNaturalProduct
import DirectedFlowCutGap.MachineNaturalTrim

/-! Canonical sum and product words from the addressed arithmetic and
trimming tables, with the framing and readback fees retained. -/
namespace DirectedFlowCutGap.MachineCanonicalWordArithmetic

open BinaryArithmetic (Bits addCanonical mulCanonical)
open PhysicalCoverAccess (Read)

private def pack (source : Bits) (seen : Read (Bits × Bits)) : Bits × ℕ :=
  (seen.1.elim [] Prod.fst,seen.2+8*(source.length+1))

private def finish (raw : Bits × ℕ) : Bits × ℕ :=
  let clean := MachineNaturalTrim.runWord raw.1
  (clean.1,raw.2+clean.2+4)

private theorem finish_spec (raw : Bits × ℕ) {word : Bits} {width fee : ℕ}
    (exactWord : raw.1 = word) (fits : word.length ≤ width) (paid : raw.2 ≤ fee) :
    (finish raw).1 = (BinaryArithmetic.trim word).1 ∧
      (finish raw).2 ≤ fee+MachineNaturalTrim.budget width+4 := by
  obtain ⟨same,charge⟩ := MachineNaturalTrim.runWord_spec word
  have bounded := charge.trans (MachineNaturalTrim.budget_mono fits)
  unfold finish
  dsimp only
  rw [exactWord,same]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add paid bounded) 4⟩

private def rawSum (left right : Bits) : Bits × ℕ :=
  let source := MachineNaturalSum.input left right
  pack source (MachineNaturalSum.observe (source++[]) (MachineNaturalSum.fuel (left.length+right.length)))

private theorem rawSum_spec (left right : Bits) :
    (rawSum left right).1 = (BinaryArithmetic.add false left right).1 ∧
    (rawSum left right).2 ≤ MachineNaturalSum.budget (left.length+right.length)+8*(2*(left.length+right.length)+3) := by
  obtain ⟨seen,paid⟩ := MachineNaturalSum.observe_spec left right []
  simp only [rawSum,pack,seen,Option.elim_some,true_and]
  refine Nat.add_le_add paid (Nat.mul_le_mul_left 8 ?_)
  simp only [MachineNaturalSum.input,List.length_append,SelfDelimitedWordProgram.encode_length]
  omega

private def rawProduct (left right : Bits) : Bits × ℕ :=
  let source := MachineNaturalProduct.input left right
  pack source (MachineNaturalProduct.observe (source++[]) (MachineNaturalProduct.fuel (left.length+right.length)))

private theorem rawProduct_spec (left right : Bits) :
    (rawProduct left right).1 = (BinaryArithmetic.mul left right).1 ∧
    (rawProduct left right).2 ≤ MachineNaturalProduct.budget (left.length+right.length)+8*(2*(left.length+right.length)+3) := by
  obtain ⟨seen,paid⟩ := MachineNaturalProduct.observe_spec left right []
  simp only [rawProduct,pack,seen,Option.elim_some,true_and]
  refine Nat.add_le_add paid (Nat.mul_le_mul_left 8 ?_)
  simp only [MachineNaturalProduct.input,List.length_append,SelfDelimitedWordProgram.encode_length]
  omega

def sum (left right : Bits) : Bits × ℕ := finish (rawSum left right)

def product (left right : Bits) : Bits × ℕ := finish (rawProduct left right)

def sumBudget (width : ℕ) : ℕ :=
  MachineNaturalSum.budget width+8*(2*width+3)+MachineNaturalTrim.budget (width+1)+4

def productBudget (width : ℕ) : ℕ :=
  MachineNaturalProduct.budget width+8*(2*width+3)+MachineNaturalTrim.budget (2*width+1)+4

theorem sum_spec (left right : Bits) :
    (sum left right).1 = (addCanonical left right).1 ∧
      (sum left right).2 ≤ sumBudget (left.length+right.length) := by
  obtain ⟨word,paid⟩ := rawSum_spec left right
  exact finish_spec (rawSum left right) word (MachineNaturalSum.output_length left right) paid

theorem product_spec (left right : Bits) :
    (product left right).1 = (mulCanonical left right).1 ∧
      (product left right).2 ≤ productBudget (left.length+right.length) := by
  obtain ⟨word,paid⟩ := rawProduct_spec left right
  exact finish_spec (rawProduct left right) word (MachineNaturalProduct.output_length left right) paid

theorem sumBudget_mono {a b : ℕ} (order : a ≤ b) : sumBudget a ≤ sumBudget b := by
  have trim := MachineNaturalTrim.budget_mono (Nat.add_le_add_right order 1)
  unfold sumBudget MachineNaturalSum.budget MachineNaturalSum.fuel AddressedWordOutput.budget
  gcongr

theorem productBudget_mono {a b : ℕ} (order : a ≤ b) : productBudget a ≤ productBudget b := by
  have trim := MachineNaturalTrim.budget_mono (show 2*a+1 ≤ 2*b+1 by omega)
  unfold productBudget MachineNaturalProduct.budget MachineNaturalProduct.fuel AddressedWordOutput.budget
  gcongr

theorem productBudget_polynomial (width : ℕ) : productBudget width ≤ 10^13*(width+1)^6 := by
  have trimmed := MachineNaturalTrim.budget_polynomial (2*width+1)
  unfold productBudget
  calc
    _ ≤ MachineNaturalProduct.budget width+8*(2*width+3)+10^8*(2*width+1+1)^3+4 := by omega
    _ ≤ _ := by
      unfold MachineNaturalProduct.budget MachineNaturalProduct.fuel AddressedWordOutput.budget
      ring_nf
      omega

end DirectedFlowCutGap.MachineCanonicalWordArithmetic
