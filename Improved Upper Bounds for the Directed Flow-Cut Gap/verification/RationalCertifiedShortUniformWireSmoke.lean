import DirectedFlowCutGap.RationalCertifiedShortUniformWire

open DirectedFlowCutGap
open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def dense : Adjacency 5 := Vector.ofFn fun s => Vector.ofFn fun t => s != t

private def denseWeights : Weights 5 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if s = t then zero else word 1

private def chain : Adjacency 3 :=
  #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]

private def chainWeights : Weights 3 :=
  #v[#v[zero,word (1/4),zero],#v[zero,zero,word (3/4)],#v[zero,zero,zero]]

def main : IO Unit := do
  let source := MeasuredRescaleWire.encode dense denseWeights
  let suffix := [true,false,true]
  let noRead (tape : Bits) : Bool :=
    match RationalCertifiedShortUniformWire.draw source 0 tape with
    | some ⟨n,some ((some cut,fee),(rest,used))⟩ => n == 5 && cut.card == 20 &&
        fee == 0 && rest == tape && used == 0
    | _ => false
  unless noRead [] && noRead suffix do
    throw (IO.userError "the certified singleton must work with zero trials and without any tape reads")
  IO.println "PASS the dense 20-demand singleton works with zero trials and preserves empty or nonempty tape"
  let constrained := MeasuredRescaleWire.encode chain chainWeights
  match RationalCertifiedShortUniformWire.draw constrained 1 (false :: suffix) with
  | some ⟨n,some ((some cut,fee),(rest,used))⟩ =>
    let arcs := (RetainedTapeInput.allPairs n).filter (fun e => decide (e ∈ cut))
    unless n == 3 && arcs.map (fun e => (e.1.val,e.2.val)) == [(1,2)] && fee > 0 &&
        rest == suffix && used == 1 do
      throw (IO.userError "the constrained search must draw the paid chain arc from the accepted word")
    IO.println "PASS the constrained draw selects the chain cut and consumes one bit"
  | _ => throw (IO.userError "the constrained search did not produce its accepted output")
  match RationalCertifiedShortUniformWire.draw constrained 1 (true :: suffix) with
  | some ⟨n,some ((none,fee),(rest,used))⟩ =>
    unless n == 3 && fee > 0 && rest == suffix && used == 1 do
      throw (IO.userError "the rejected word must preserve the remaining bits")
    IO.println "PASS the constrained draw returns bounded rejection with the exact unread suffix"
  | _ => throw (IO.userError "the out-of-range word must reach bounded rejection")
  unless (RationalCertifiedShortUniformWire.draw [] 1 suffix).isNone do
    throw (IO.userError "malformed source must refuse")
  IO.println "PASS malformed source refuses before drawing"
