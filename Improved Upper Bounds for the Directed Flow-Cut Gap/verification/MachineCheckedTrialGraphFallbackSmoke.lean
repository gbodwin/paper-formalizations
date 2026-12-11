import DirectedFlowCutGap.MachineCheckedTrialGraphFallback
import DirectedFlowCutGap.MachineAddressedTrialGraphFallback

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction one zero)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)

def main : IO Unit := do
  let mask : StoredCorridorCutMask.Mask 2 := #v[false,false,true,true]
  let inside : Edge 2 := (1,0)
  let outside : Edge 2 := (0,1)
  let found := MachineRowMajorMaskRead.read mask inside
  let absent := MachineRowMajorMaskRead.read mask outside
  unless found.1 && !absent.1 && found.2 > 0 && absent.2 > 0 do
    throw (IO.userError "the addressed row-major mask changed either transposed cell")
  IO.println s!"PASS addressed row-major reads distinguish (1,0) from (0,1), recorded {found.2}/{absent.2}"

  let triangle : Adjacency 3 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let half : Fraction := ⟨[true,false],[false,true,false],by decide⟩
  let lengths : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if triangle[s.val][t.val] then half else zero
  let source := MeasuredRescaleWire.encode triangle lengths
  let some reached := MachineCheckedTrialGraphFallback.evaluateSource source |
    throw (IO.userError "the checked factor entry refused the padded graph")
  let earlier := MachineAddressedTrialGraphFallback.evaluate triangle lengths
  unless reached.factor == 2 && reached.calls == 2 && reached.factor == earlier.factor &&
      reached.calls == earlier.calls && reached.trialWork > earlier.trialWork do
    throw (IO.userError "checked graph factor changed the decisions or omitted field read work")
  IO.println s!"PASS the padded graph retains factor 2 and two trials, recorded {reached.trialWork} including checked reads"

  let chain : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let weights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let frame := MeasuredRescaleWire.encode chain weights
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget frame.length) false ++ [true,false]
  let observed := MachineCheckedTrialGraphFallback.drawSource frame tape
  let some ⟨2,result⟩ := observed.1.1 | throw (IO.userError "the short route refused the graph")
  let some cut := result.frame | throw (IO.userError "the short route omitted its cut")
  let some ⟨2,some expected⟩ := GuardedAlignedDefaultDraw.drawBits frame tape |
    throw (IO.userError "the reference short route omitted its cut")
  let invalid := MachineCheckedTrialGraphFallback.drawSource [] tape
  unless cut.bits == expected.bits && cut.remaining == expected.remaining && cut.defaulted == expected.defaulted &&
      observed.2 == 0 && invalid.1.1.isNone && invalid.2 == 0 do
    throw (IO.userError "the checked-entry short route changed the tape or malformed-source result")
  IO.println "PASS the checked-entry short route preserves the frame and unread suffix, and malformed input skips the fallback"
