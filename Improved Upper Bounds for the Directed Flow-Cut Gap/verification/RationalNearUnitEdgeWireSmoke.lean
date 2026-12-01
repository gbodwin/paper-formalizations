import DirectedFlowCutGap.RationalNearUnitEdgeWire

open DirectedFlowCutGap BinaryArithmetic BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def cycle : Adjacency 4 :=
  #v[#v[false,true,false,false],#v[false,false,true,false],#v[true,false,false,false],#v[false,false,false,false]]

private def lengths (surplus : ℚ≥0) : RationalEdgeThresholds.Weights 4 :=
  #v[#v[zero,word (1/8),zero,zero],#v[zero,zero,word (7/8),zero],
     #v[word surplus,zero,zero,zero],#v[zero,zero,zero,zero]]

def main : IO Unit := do
  let rest : Bits := [true,false,true,false]
  let lengthsAtBoundary := lengths (1/8)
  let family := RationalNearUnitEdgeFamily.cuts cycle lengthsAtBoundary
  let singleton : Finset (Fin 4 × Fin 4) := {(1,2)}
  unless RationalEdgeDecomposition.originalTotal cycle lengthsAtBoundary == 9/8 &&
      decide ((0,2) ∈ RationalEdgeThresholds.demands cycle lengthsAtBoundary) &&
      decide (RationalNearUnitEdgeFamily.mandatory cycle lengthsAtBoundary = singleton) &&
      decide (family = List.replicate 14 singleton) do
    throw (IO.userError "the near-unit family changed its budget boundary, demand, or eligible arcs")
  let given := MeasuredRescaleWire.encode cycle lengthsAtBoundary
  let some ⟨4,some ((some chosen,_),(suffix,used))⟩ :=
      RationalNearUnitEdgeWire.draw given 1 (List.replicate 4 false++rest) |
    throw (IO.userError "the near-unit boundary did not select its singleton cut")
  unless decide (chosen = singleton) && used == 4 && suffix == rest do
    throw (IO.userError "the near-unit boundary changed its cut or exact tape suffix")
  IO.println "PASS total 9/8 at the exact boundary selects the mandatory arc, omits both surplus-weight arcs, and draws from fourteen ordered cuts with four reads"
  let dense : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v => decide (u ≠ v)
  let denseWeights : RationalEdgeThresholds.Weights 4 :=
    Vector.ofFn fun u => Vector.ofFn fun v => if u=v then zero else word (3/32)
  let some ⟨4,some ((some empty,_),(denseRest,denseRead))⟩ :=
      RationalNearUnitEdgeWire.draw (MeasuredRescaleWire.encode dense denseWeights) 1 (false::rest) |
    throw (IO.userError "the dense near-unit graph did not select its empty cut")
  unless decide (empty = ∅) && denseRest == rest && denseRead == 1 do
    throw (IO.userError "the dense near-unit graph changed the empty cut or tape")
  IO.println "PASS dense total 9/8 with no reachable threshold demand selects the empty cut and preserves its suffix"
  let excessive := MeasuredRescaleWire.encode cycle (lengths (1/4))
  unless (RationalNearUnitEdgeWire.draw excessive 1 rest).isNone &&
      (RationalNearUnitEdgeWire.draw [] 1 rest).isNone do
    throw (IO.userError "the near-unit wire accepted an excessive budget or malformed frame")
  IO.println "PASS an excessive original budget and malformed frame are rejected"
