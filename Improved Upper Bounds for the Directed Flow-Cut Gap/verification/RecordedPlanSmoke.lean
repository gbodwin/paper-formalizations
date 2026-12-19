import DirectedFlowCutGap.RecordedPlanSampler

open DirectedFlowCutGap BinaryArithmetic

private def bit : StateM Nat Bool := do
  let n ← get
  set (n+1)
  return true

private def check (name : String) (payload : Option Bits) (tape : Bits)
    (finish : Option Bits → Option Bits) (expected : Bits)
    (sample : StateM Nat DirectPlanSampler.Answer) (first : Bits) : IO Unit := do
  let some bytes := payload | throw (IO.userError "missing record")
  unless bytes.length > tape.length && finish payload == some expected do
    throw (IO.userError "recorded frame mismatch")
  let ((seen,out),calls) := sample.run 0
  unless seen.isEmpty && out == some first && calls == 0 do
    throw (IO.userError "sampler mismatch")
  IO.println s!"PASS {name}, {bytes.length-tape.length} record bits, {tape.length} suffix bits, no draws"
  (← IO.getStdout).flush

private def initial (x : StateM Nat DirectPlanSampler.Answer) : DirectPlanSampler.Answer × Nat := x.run 0

def main : IO Unit := do
  let tape := [true,false,true,false,false]
  let k := [false,false]
  for s in [[],[true]] do
    unless (SourcePlanTrace.vertex s tape).isNone && (SourcePlanTrace.edge s tape).isNone &&
        initial (RecordedPlanSampler.vertex bit s k) == (([],none),0) &&
        initial (RecordedPlanSampler.edge bit s k) == (([],none),0) do
      throw (IO.userError "malformed graph")
  IO.println "PASS four malformed graph rejections before drawing"
  (← IO.getStdout).flush
  let V : BinaryFractionalGuesses.Input 0 := ⟨#v[],[],#v[]⟩
  let E : EncodedEdgeInput.Input 0 := ⟨#v[],[],#v[]⟩
  let v := PhysicalSourceDispatch.input V
  let e := EncodedEdgeInput.encode E
  check "empty vertex graph" (SourcePlanTrace.vertex v tape) tape
    (RecordedPlanFrames.vertex v k) (MeasuredPairedOutputCodec.vertex ⟨0,.cut #v[],tape⟩).1
    (RecordedPlanSampler.vertex bit v k) (MeasuredPairedOutputCodec.vertex ⟨0,.cut #v[],[]⟩).1
  check "empty edge graph" (SourcePlanTrace.edge e tape) tape
    (RecordedPlanFrames.edge e k) (MeasuredPairedOutputCodec.edge ⟨0,.cut #v[],tape⟩).1
    (RecordedPlanSampler.edge bit e k) (MeasuredPairedOutputCodec.edge ⟨0,.cut #v[],[]⟩).1
  let U : BinaryFractionalGuesses.Input 1 :=
    ⟨#v[#v[false]],[],#v[BinaryRational.one]⟩
  let u := PhysicalSourceDispatch.input U
  check "one vertex, unit price, no demands" (SourcePlanTrace.vertex u tape) tape
    (RecordedPlanFrames.vertex u k) (MeasuredPairedOutputCodec.vertex ⟨1,.cut #v[false],tape⟩).1
    (RecordedPlanSampler.vertex bit u k) (MeasuredPairedOutputCodec.vertex ⟨1,.cut #v[false],[]⟩).1
