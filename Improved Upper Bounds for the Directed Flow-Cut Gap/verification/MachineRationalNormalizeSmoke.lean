import DirectedFlowCutGap.MachineSignedRationalNormalize

open DirectedFlowCutGap
open BinaryArithmetic (Bits value)
open BinaryRational (Fraction)

private def padded (n zeros : ℕ) : Bits := n.bits ++ List.replicate zeros false

def main : IO Unit := do
  for (a,b,g) in [(padded 48 2,padded 18 3,6),(padded 0 2,padded 6 1,6),(padded 0 3,padded 0 4,0)] do
    let found := MachineNaturalGcd.gcd a b
    unless found.1 == (BinaryEuclidean.gcd a b).1 && value found.1 == g &&
        found.2 ≤ MachineNaturalGcd.budget (max a.length b.length) do
      throw (IO.userError "addressed GCD changed the exact quotient word")
    IO.println s!"PASS addressed padded GCD for {value a} and {value b} returns {g} at charge {found.2}"
  let q : Fraction := ⟨padded 84 2,padded 126 3,by decide⟩
  let reduced := MachineRationalNormalize.reduce q
  let reference := (BinaryRationalNormalize.reduce q).1
  unless reduced.1.num == reference.num && reduced.1.den == reference.den &&
      value reduced.1.num == 2 && value reduced.1.den == 3 &&
      reduced.2 ≤ MachineRationalNormalize.budget (max q.num.length q.den.length) do
    throw (IO.userError "addressed rational reduction changed the normalized fields")
  IO.println s!"PASS addressed reduction of padded 84/126 returns 2/3 at charge {reduced.2}"

  let signed : MeasuredSignedRational.SignedFraction := ⟨true,⟨padded 0 3,padded 17 2,by decide⟩⟩
  let zero := MachineSignedRationalNormalize.reduce signed
  unless zero.1.negative && value zero.1.fields.num == 0 && value zero.1.fields.den == 1 do
    throw (IO.userError "addressed reduction failed to retain the signed zero convention")
  IO.println s!"PASS addressed signed reduction retains the negative sign on normalized zero at charge {zero.2}"
