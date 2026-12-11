import DirectedFlowCutGap.SequentialMaskedPrice

open DirectedFlowCutGap
open BinaryRational (Fraction zero)

private def fraction (num den : Nat) (nonzero : 0 < den) : Fraction :=
  (BinaryRawRational.encode ⟨num, den, nonzero⟩).1

def main : IO Unit := do
  let prices : Vector Fraction 3 := #v[fraction 2 4 (by decide), fraction 1 3 (by decide),
    fraction 12 9 (by decide)]
  let masks : List (Vector Bool 3) := [#v[true, false, true], #v[false, false, false],
    #v[true, true, true]]
  for mask in masks do
    let selected := SequentialMaskedPrice.score mask prices
    let expected := BinaryCutPriceSelection.maskScore prices mask
    unless selected.1.num == expected.1.num && selected.1.den == expected.1.den &&
        expected.2 < selected.2 do
      throw (IO.userError "the sequential and indexed raw score fields must match exactly")
  let empty := SequentialMaskedPrice.score (#v[] : Vector Bool 0) (#v[] : Vector Fraction 0)
  unless empty.1.num == zero.num && empty.1.den == zero.den do
    throw (IO.userError "an empty mask must produce the same zero fraction")
  IO.eprintln "PASS mixed, empty, and full masks preserve raw numerator and denominator fields"
