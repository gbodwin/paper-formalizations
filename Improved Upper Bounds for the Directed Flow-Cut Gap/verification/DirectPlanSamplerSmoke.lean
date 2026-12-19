import DirectedFlowCutGap.DirectPlanGuarantee

open DirectedFlowCutGap BinaryArithmetic BinaryRational DirectPlanSampler

private def bit : StateM Nat Bool := do
  let i ← get
  set (i+1)
  return i % 3 == 1

private def initial (x : StateM Nat Answer) : Answer × Nat := x.run 0

def main : IO Unit := do
  for cap in List.range 9 do
    for stop in List.range 10 do
      let probe := fun (t : Bits) => if stop ≤ t.length then some (true::t) else none
      let ((word,frame),count) := (drive bit probe (cap.bits++[false]) []).run 0
      let used := min cap stop
      let expected := (List.range used).map (fun i => i%3 == 1)
      unless word == expected && count == used && frame == probe expected do
        throw (IO.userError "mock prefix mismatch")
  IO.println "PASS 90 mock probes with padded counters, including exhaustion"
  for s in [[],[true]] do
    unless initial (vertex bit s [true]) == (([],none),0) &&
        initial (edge bit s [true]) == (([],none),0) do
      throw (IO.userError "malformed source consumed bits or returned an answer")
  IO.println "PASS four malformed source rejections before drawing"
  let chain : BinaryFractionalGuesses.Input 3 :=
    ⟨#v[#v[false,true,false],#v[false,false,true],#v[false,false,false]],[(0,2)],#v[one,one,one]⟩
  let key := PhysicalSourceDispatch.input chain
  let want := (MeasuredPairedOutputCodec.vertex ⟨3,.cut #v[false,true,false],[]⟩).1
  unless initial (vertex bit key [true]) == (([],some want),0) do
    throw (IO.userError "chain prefix mismatch")
  IO.println "PASS unit-price chain, middle vertex, empty first prefix"
  let arc : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[zero,zero,zero,zero]⟩
  let edges := (MeasuredPairedOutputCodec.edge ⟨2,.cut #v[#v[false,true],#v[false,false]],[]⟩).1
  unless initial (edge bit (EncodedEdgeInput.encode arc) []) == (([],some edges),0) do
    throw (IO.userError "arc prefix mismatch")
  IO.println "PASS zero-price demanded arc, empty first prefix"
