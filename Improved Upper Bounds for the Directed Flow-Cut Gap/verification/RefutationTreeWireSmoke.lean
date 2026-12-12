import DirectedFlowCutGap.RefutationTreeWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (one zero)
open RationalEdgeThresholds (Weights)
open EdgeFactorRefutation (Proof)

def main : IO Unit := do
  let tree : Proof 2 := .split (0,1) .expensive .impossible
  let literal := [true,false,true,true,false,false,false,false,true]
  let tail := [true,true,false]
  unless RefutationTreeWire.encode tree == literal &&
      (RefutationTreeWire.parse (n := 2) (literal.take 8)).isNone &&
      (RefutationTreeWire.parse (n := 1) literal).isNone &&
      (RefutationTreeWire.parse (n := 2) ([true,true,false,false] ++ literal.drop 2)).isNone do
    throw (IO.userError "tree encoding accepted truncation, an out-of-range label or noncanonical padding")
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let cuts (_ : Fin 1) : Finset (Fin 2 × Fin 2) := {(0,1)}
  let masses (_ : Fin 1) := one
  let prices (e : Fin 2 × Fin 2) := if e = (0,1) then one else zero
  let run := RefutationTreeWire.verify A w 1 cuts masses prices
  let some ((yes,fee),unread) := run (literal++tail)
    | throw (IO.userError "canonical literal tree was rejected by its parser")
  let wrong : Proof 2 := .split (1,0) .expensive .impossible
  let some ((no,_),afterWrong) := run (RefutationTreeWire.encode wrong ++ tail)
    | throw (IO.userError "the legal binary syntax did not reach semantic checking")
  unless yes && fee > 0 && unread == tail && !no && afterWrong == tail do
    throw (IO.userError "the encoded proof disagreed with the expected evidence or suffix")
  IO.println "PASS literal predecessor tree checks the least factor and retains the suffix on acceptance and semantic refusal"
  IO.println "PASS tree decoding rejects truncation, out-of-range labels and noncanonical label padding"
