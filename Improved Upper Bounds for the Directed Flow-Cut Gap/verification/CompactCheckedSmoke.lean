import DirectedFlowCutGap.CompactCheckedGuarantee

open DirectedFlowCutGap BinaryArithmetic BinaryRational CompactCheckedPrefix

private def nextBit : StateM Nat Bool := do
  let i ← get
  set (i+1)
  return i % 3 == 1

private def note (label : String) (trial : StateM Nat CompactFreshBits.Report)
    (expected : Option Bits) : IO Unit := do
  let (r,count) := trial.run 0
  unless count == 0 && r.tape.isEmpty && r.frame == expected && r.work > 0 do
    throw (IO.userError s!"unexpected frame, randomness or work on {label}")
  IO.println s!"PASS {label}, no draws, recorded work {r.work}"
  (← IO.getStdout).flush

def main : IO Unit := do
  for s in [[],[true]] do
    note s!"malformed vertex source of length {s.length}" (vertex nextBit s [true,true]) none
    note s!"malformed edge source of length {s.length}" (edge nextBit s [true,true]) none
  let V : BinaryFractionalGuesses.Input 0 := ⟨#v[],[],#v[]⟩
  let E : EncodedEdgeInput.Input 0 := ⟨#v[],[],#v[]⟩
  note "empty vertex cut" (vertex nextBit (PhysicalSourceDispatch.input V) [])
    (some (MeasuredPairedOutputCodec.vertex ⟨0,.cut #v[],[]⟩).1)
  note "empty edge cut" (edge nextBit (EncodedEdgeInput.encode E) [])
    (some (MeasuredPairedOutputCodec.edge ⟨0,.cut #v[],[]⟩).1)
  let arc : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[zero,zero,zero,zero]⟩
  note "zero-price demanded arc" (edge nextBit (EncodedEdgeInput.encode arc) [])
    (some (MeasuredPairedOutputCodec.edge ⟨2,.cut #v[#v[false,true],#v[false,false]],[]⟩).1)
