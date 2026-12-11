import DirectedFlowCutGap.MachineAddressedGraphFallback

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction one zero)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let triangle : Adjacency 3 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let half : Fraction := ⟨[true,false],[false,true,false],by decide⟩
  let lengths : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if triangle[s.val][t.val] then half else zero
  let source := MeasuredRescaleWire.encode triangle lengths
  let some result := MachineAddressedGraphFallback.evaluateSource source |
    throw (IO.userError "source entry refused the padded half-weight triangle")
  let prior := MachineGraphFactorSearch.run triangle lengths
  unless result.factor == 2 && result.calls == 2 && result.factor == prior.factor &&
      result.calls == prior.calls && result.trialWork > 1000000 do
    throw (IO.userError "addressed scalar literal graph factor did not preserve the reference decisions")
  IO.println s!"PASS the original frame derives a addressed scalar factor search returning 2 in two trials, recorded {result.trialWork}"

  let chain : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let units : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let frame := MeasuredRescaleWire.encode chain units
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget frame.length) false ++ [true,false]
  let observed := MachineAddressedGraphFallback.drawSource frame tape
  let some ⟨2,result⟩ := observed.1.1 | throw (IO.userError "the original framed chain was refused")
  let some cut := result.frame | throw (IO.userError "the cut frame was absent")
  let some ⟨2,some expected⟩ := GuardedAlignedDefaultDraw.drawBits frame tape |
    throw (IO.userError "the reference cut frame was absent")
  let invalid := MachineAddressedGraphFallback.drawSource [] tape
  unless cut.bits == expected.bits && cut.remaining == expected.remaining && observed.2 == 0 &&
      invalid.1.1.isNone && invalid.2 == 0 do
    throw (IO.userError "the addressed scalar fallback changed the chain result or malformed-input handling")
  IO.println "PASS the addressed scalar fallback entry preserves the reference frame and unread suffix on the short route"
