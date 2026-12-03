import DirectedFlowCutGap.MeasuredComputedPotentialWire

open DirectedFlowCutGap BinaryArithmetic
open BinaryRational (Fraction zero one)

private def fraction (a b : Nat) (positive : 0 < b) : Fraction :=
  ⟨a.bits,b.bits,by rwa [value_bits]⟩

private def check (source tape : Bits) : IO (Option Bits × Nat) := do
  let measured := MeasuredComputedPotentialWire.draw source tape
  unless measured.1 == ComputedPotentialWire.draw source tape &&
      0 < measured.2 && measured.2 ≤ MeasuredComputedPotentialWire.preparationBudget source &&
      measured.2 ≤ MeasuredComputedPotentialWire.sourcePreparationBudget source.length do
    throw (IO.userError "measured preparation changed the optional frame or exceeded its charge")
  pure measured

private def reverseTriangle : Vector (Vector Bool 3) 3 :=
  #v[#v[false,false,false],#v[true,false,false],#v[true,true,false]]

private def mixed : RationalEdgeThresholds.Weights 3 :=
  #v[#v[zero,zero,zero],#v[fraction 2 3 (by decide),zero,zero],#v[one,fraction 1 3 (by decide),zero]]

private def checkTriangle : IO Unit := do
  let source := MeasuredRescaleWire.encode reverseTriangle mixed
  let tail := [true,false,true]
  let trials := DefaultFamilySampler.tapeBudget (RationalComputedPotential.period mixed)
  let accept := List.replicate (FairBitWords.width 9) false ++ tail
  let exhausted := List.replicate trials true ++ tail
  for tape in [accept,exhausted] do
    let result ← check source tape
    let some ⟨3,.cut mask,unread⟩ := result.1.bind MeasuredPairedOutputCodec.readEdge |
      throw (IO.userError "mixed reverse graph did not return its complete cut frame")
    let cut := EncodedEdgeRounding.selectedEdges mask
    unless unread == tail && (2,0) ∈ cut && ((2,1) ∈ cut || (1,0) ∈ cut) do
      throw (IO.userError "mixed reverse graph preserved an incorrect cut or tape")
  let short ← check source []
  unless short.1.isNone do
    throw (IO.userError "empty tape unexpectedly produced a cut")
  let inconsistent := mixed.set 2 (mixed[2].set 0 (fraction 2 3 (by decide)))
  let result ← check (MeasuredRescaleWire.encode reverseTriangle inconsistent) accept
  unless result.1.isNone do
    throw (IO.userError "inconsistent lengths should decline")
  IO.println "PASS measured mixed reverse graph preserved both accepted and exhausted cut frames, the exact unread tape, and both refusal paths"

private def checkDense : IO Unit := do
  let adjacency : Vector (Vector Bool 4) 4 :=
    #v[#v[false,true,true,true],#v[false,false,true,true],
      #v[false,false,false,true],#v[false,false,false,false]]
  let coordinates := fun i : Fin 4 => (#v[0,1,999999999,1000000001] : Vector Nat 4)[i.val]
  let lengths : RationalEdgeThresholds.Weights 4 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if adjacency[s.val][t.val] then fraction (coordinates t-coordinates s) 1000000000 (by decide) else zero
  let period := RationalComputedPotential.period lengths
  let tail := [false,true]
  let tape := List.replicate (FairBitWords.width period) false ++ tail
  let measured ← check (MeasuredRescaleWire.encode adjacency lengths) tape
  let some ⟨4,.cut _,unread⟩ := measured.1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "large period failed on the dense graph")
  unless unread == tail && period.size == 180 do
    throw (IO.userError "large-period fixture changed")
  IO.println s!"PASS dense 180-bit period preserved the exact cut frame and unread tape, preparation charge {measured.2}"

def main : IO Unit := do
  checkTriangle
  checkDense
  let malformed ← check [] [true,false]
  unless malformed.1.isNone do
    throw (IO.userError "empty source unexpectedly parsed")
  IO.println "PASS malformed source preserved the refusal and stayed inside its preparation budget"
