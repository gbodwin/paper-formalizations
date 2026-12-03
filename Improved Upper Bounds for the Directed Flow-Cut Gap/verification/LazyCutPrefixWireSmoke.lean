import DirectedFlowCutGap.MeasuredChargedCompactWire

open DirectedFlowCutGap
open BinaryRational (Fraction one zero)

private def dense : BinaryFractionalWalkOracle.Adjacency 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def denseWeights : RationalEdgeThresholds.Weights 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if u == 0 && v == 1 then zero else one

private def triangleArc (u v : Fin 3) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 0)

private def triangle : BinaryFractionalWalkOracle.Adjacency 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => triangleArc u v

private def half : Fraction := ⟨(2^79 : Nat).bits,(2^80 : Nat).bits,by
  rw [BinaryArithmetic.value_bits]
  decide⟩

private def triangleWeights : RationalEdgeThresholds.Weights 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if triangleArc u v then half else zero

private def triangleFrame : List Bool := MeasuredRescaleWire.encode triangle triangleWeights
private def two : List Bool := (2 : Nat).bits

private def wideTrials : Nat := 2^90+5

private def check (label : String) (source bound tape : List Bool) (trials : Nat)
    (saves : Bool) : IO Unit := do
  let all := MeasuredChargedCompactWire.runWithStoredEntries source bound trials tape
  let linear := MeasuredChargedCompactWire.runLinearWithStoredEntries source bound trials tape
  let lazyAll := MeasuredChargedCompactWire.runWithLazySelection source bound trials tape
  let lazyLinear := MeasuredChargedCompactWire.runLinearWithLazySelection source bound trials tape
  unless lazyAll.1 == all.1 && lazyLinear.1 == linear.1 &&
      lazyAll.2 ≤ all.2 && lazyLinear.2 ≤ linear.2 do
    throw (IO.userError "deferring cut prefixes changed a frame or increased recorded work")
  unless (lazyAll.2 < all.2) == saves && (lazyLinear.2 < linear.2) == saves do
    throw (IO.userError "the actual cut-prefix preparation branch differed from its expected charge")
  IO.println s!"PASS {label} preserves both frames and saves {all.2-lazyAll.2} and {linear.2-lazyLinear.2} work"

def main : IO Unit := do
  check "early accepted draw" triangleFrame two [false,false,true,false] wideTrials false
  check "acceptance after one rejection" triangleFrame two [true,true,false,false,true,false] wideTrials false
  check "depleted tape" triangleFrame two [true,true] wideTrials true
  check "bounded rejection" triangleFrame two [true,true,false,true] 1 true
  check "zero trials" triangleFrame two [true,false] 0 true
  check "insufficient allowance" triangleFrame (1 : Nat).bits [false,false] wideTrials false
  check "malformed source" [] two [false,false] wideTrials false
  check "accepted dense draw" (MeasuredRescaleWire.encode dense denseWeights) (1 : Nat).bits [false,false,true] wideTrials false
