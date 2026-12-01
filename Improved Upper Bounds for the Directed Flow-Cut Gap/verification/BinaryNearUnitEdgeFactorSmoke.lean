import DirectedFlowCutGap.BinaryNearUnitEdgeFactor
import DirectedFlowCutGap.RationalUniversalEdgeFactor

open DirectedFlowCutGap BinaryArithmetic BinaryRational
open scoped NNRat

private def pad (xs : Bits) : Bits := xs ++ [false,false,false]

private theorem value_pad (xs : Bits) : value (pad xs) = value xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.toNat + 2 * value (pad xs) = x.toNat + 2 * value xs
    rw [ih]

private def fraction (num den : ℕ) (positive : 0 < den) : Fraction :=
  ⟨pad num.bits,pad den.bits,by rw [value_pad,value_bits]; exact positive⟩

def main : IO Unit := do
  let n : ℕ := 2^90
  let den := 2 * (n - 1)
  let boundary := fraction (den + 1) den (by decide)
  let above := fraction (den + 2) den (by decide)
  let vertices := pad n.bits
  let accepted := BinaryNearUnitEdgeFactor.evaluate vertices boundary
  let rejected := BinaryNearUnitEdgeFactor.evaluate vertices above
  let width := max vertices.length (max boundary.num.length boundary.den.length)
  unless accepted.1 == some 2 && rejected.1 == none &&
      accepted.2 ≤ BinaryNearUnitEdgeFactor.budget width + 4 do
    throw (IO.userError "the binary exact-factor boundary changed")
  let weight : ℚ≥0 := 1 + 1 / (den : ℚ≥0)
  unless RationalUniversalEdgeFactor.compute n weight == 2 do
    throw (IO.userError "the large rational exact-factor shortcut did not return two")
  IO.println s!"PASS n=2^90 exact upper endpoint returns factor two in width {width} with {accepted.2} work; one extra numerator unit is rejected"
  unless RationalUniversalEdgeFactor.compute 4 (7/6) == 2 &&
      RationalUniversalEdgeFactor.compute 4 2 == 2 &&
      RationalUniversalEdgeFactor.compute 3 (5/4) == 1 &&
      RationalUniversalEdgeFactor.compute n 1 == 1 do
    throw (IO.userError "a small fallback or the unit-budget formula changed")
  IO.println "PASS four-vertex endpoint, out-of-band four-vertex formula, three-vertex formula and large unit-budget fallback"
