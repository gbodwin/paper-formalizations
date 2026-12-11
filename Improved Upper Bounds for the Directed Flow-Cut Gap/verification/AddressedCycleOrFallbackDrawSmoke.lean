import DirectedFlowCutGap.AddressedCycleOrFallbackDraw

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights demands)

private def decodeMask {n : ℕ} (mask : Adjacency n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => mask[e.1.val][e.2.val]

def main : IO Unit := do
  let A : Adjacency 18 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let q : Fraction := ⟨[true],(17 : Nat).bits,by decide⟩
  let w : Weights 18 := Vector.ofFn fun s => Vector.ofFn fun t => if A[s.val][t.val] then q else zero
  let source := MeasuredRescaleWire.encode A w
  let tape := List.replicate 256 false ++ [true,false]
  let reached := AddressedCycleOrFallbackDraw.draw source tape
  let some ⟨18,.cut mask,remaining⟩ := reached.1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "the cyclic frame did not produce a literal cut")
  let cut := decodeMask mask
  unless (StoredCorridorClosure.check A (demands A w) cut).1 &&
      remaining == tape.drop (tape.length-remaining.length) && remaining.length < tape.length &&
      remaining.getLast? == some false do
    throw (IO.userError "the cyclic dispatcher changed demand validity or the unread suffix")
  IO.println s!"PASS the 18-cycle literal draw emits a feasible cut and leaves {remaining.length} bits at {reached.2} units"

  let path : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let unit : Fraction := ⟨[true],[true],by decide⟩
  let weights : Weights 2 := #v[#v[zero,unit],#v[zero,zero]]
  let otherSource := MeasuredRescaleWire.encode path weights
  let dispatched := AddressedCycleOrFallbackDraw.draw otherSource tape
  let reference := MachineCheckedInventoryFallback.drawSource otherSource tape
  let expected := reference.1.1.bind fun ⟨_,selected⟩ => selected.frame.map (·.bits)
  unless dispatched.1.isSome && dispatched.1 == expected &&
      (AddressedCycleOrFallbackDraw.draw [] tape).1.isNone do
    throw (IO.userError "general or malformed input changed its reference output")
  IO.println s!"PASS a noncycle preserves the general literal frame at {dispatched.2} units, and malformed input is refused"
