import DirectedFlowCutGap.MachineSignedWordArithmetic
import DirectedFlowCutGap.MachineCanonicalRationalArithmetic

open DirectedFlowCutGap
open BinaryArithmetic (Bits value)
open BinaryRational (Fraction)
open BinarySigned (Signed)

private def padded (n extra : ℕ) : Bits := n.bits ++ List.replicate extra false

def main : IO Unit := do
  let a := padded 37 3
  let b := padded 5 2
  let sum := MachineCanonicalWordArithmetic.sum a b
  let product := MachineCanonicalWordArithmetic.product a b
  unless sum.1 == (42 : ℕ).bits && product.1 == (185 : ℕ).bits &&
      sum.2 ≤ MachineCanonicalWordArithmetic.sumBudget (a.length+b.length) &&
      product.2 ≤ MachineCanonicalWordArithmetic.productBudget (a.length+b.length) do
    throw (IO.userError "the addressed canonical sum or product was incorrect")
  IO.println s!"PASS addressed padded sum and product return 42 and 185, recorded {sum.2}/{product.2}"

  for (a,b,total) in [((⟨true,padded 9 2⟩ : Signed),⟨false,padded 4 1⟩,-5),
      (⟨true,padded 4 2⟩,⟨false,padded 9 1⟩,5),(⟨true,padded 7 3⟩,⟨false,padded 7 1⟩,0),
      (⟨false,padded 2 1⟩,⟨false,padded 9 2⟩,11)] do
    let reached := MachineSignedWordArithmetic.add a b
    let prior := (BinarySigned.add a b).1
    unless BinarySigned.decode reached.1 == total && reached.1.negative == prior.negative &&
        reached.1.magnitude == prior.magnitude &&
        reached.2 ≤ MachineSignedWordArithmetic.addBudget (a.magnitude.length+b.magnitude.length) do
      throw (IO.userError "addressed signed addition changed the reference words")
    IO.println s!"PASS addressed signed addition returns {total}, recorded {reached.2}"

  let left : Fraction := ⟨padded 3 2,padded 4 1,by decide⟩
  let right : Fraction := ⟨padded 5 1,padded 7 2,by decide⟩
  let none : Fraction := ⟨padded 0 5,padded 7 1,by decide⟩
  let reached := MachineCanonicalRationalArithmetic.div left right
  let empty := MachineCanonicalRationalArithmetic.div left none
  unless reached.1.num == (21 : ℕ).bits && reached.1.den == (20 : ℕ).bits &&
      empty.1.num == [] && empty.1.den == [true] do
    throw (IO.userError "addressed rational division changed reciprocal cross-products or zero handling")
  IO.println s!"PASS addressed rational division returns 21/20 and canonical zero for a zero divisor, recorded {reached.2}/{empty.2}"
