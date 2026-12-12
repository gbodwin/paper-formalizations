import DirectedFlowCutGap.LeastFactorCertificateWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (zero one)
open RationalEdgeThresholds (Weights)
open LeastFactorCertificateWire

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let graph := MeasuredRescaleWire.encode A w
  let tail := [true,false,true]
  let some wire := generateSource graph | throw (IO.userError "no generated certificate")
  let some (p,_) := parse (n := 2) wire | throw (IO.userError "no parsed packet")
  let (checked,paid) := runAssemblyRecorded graph (wire++tail)
  let (withoutAssembly,prior) := runTreeRecorded graph (wire++tail)
  let some (factor,(yes,checkedFee),rest) := checked
    | throw (IO.userError "assembled certificate was not checked")
  let span := (wire++tail).length
  let envelope := framingSourceBudget 2 graph.length span+assemblySourceBudget 2 span+
    checkSourceBudget 2 p.upper.length (graph.length+span+1) span
  unless checked == withoutAssembly && factor == 1 && yes && rest == tail && paid > prior &&
      paid+checkedFee ≤ envelope do
    throw (IO.userError "packet assembly did not preserve the verified result or exceeded its fee")
  let masks := (p.factor.bits,[]) :: p.upper.map (fun entry => (entry.1.toList,[]))
  let malformed := PackingSourceInput.encode masks [([true],[])] (SourcePacking.capacityFields p.prices) ++
    RefutationTreeWire.encode p.tree
  let (refused,rejectionFee) := runAssemblyRecorded graph malformed
  let (before,preAssemblyFee) := runTreeRecorded graph malformed
  unless refused.isNone && before.isNone && rejectionFee > preAssemblyFee &&
      rejectionFee ≤ preAssemblyFee + assemblySourceBudget 2 malformed.length do
    throw (IO.userError "zero denominator did not account for the reached assembly work")
  IO.println "PASS recorded packet assembly preserves accepted factor and suffix and pays reached work on zero-denominator refusal"
