import DirectedFlowCutGap.AddressedHeapRationalResidual

open DirectedFlowCutGap EncodedUnitCostReplication
open RawNonnegativeRational (Code)

private def words (values : List Code) : List (ℕ × ℕ) :=
  values.map fun code => (code.num,code.den)

def main : IO Unit := do
  let D : Input 3 :=
    ⟨#v[#v[false,true,true],#v[false,false,true],#v[false,true,false]],
      #v[Code.zero,Code.one,⟨1,16,by decide⟩],#v[⟨4,9,by decide⟩,Code.ofNat 6,⟨1234,17,by decide⟩]⟩
  let reached := AddressedHeapRationalResidual.prepare D
  let reference := BinaryHeavyPreparation.prepare D
  let kept := reached.1.1.1
  unless kept.heavy.toList == [false,true,false] && kept.labels.toList.map Fin.val == [0,2] &&
      kept.data.adjacency.toList.map Vector.toList == [[false,true],[false,false]] &&
      words kept.data.weights.toList == [(0,1),(2,16)] && words kept.data.costs.toList == [(4,9),(1234,17)] &&
      kept.work == reference.1.1.work && reached.1.1.2 == reference.1.2 && reached.1.2 == reference.2 &&
      0 < reached.2 do
    throw (IO.userError "the addressed heavy rational residual changed retained fields or a reference fee")
  IO.println "PASS the addressed heavy rational residual retains labels 0 and 2, exact induced cells, doubled lengths, original prices and reference fees"
  let empty : Input 0 := ⟨#v[],#v[],#v[]⟩
  let cleared := AddressedHeapRationalResidual.prepare empty
  unless cleared.1.1.1.labels.toList.isEmpty && cleared.1.1.1.data.adjacency.toList.isEmpty &&
      cleared.1.2 == (BinaryHeavyPreparation.prepare empty).2 && 0 < cleared.2 do
    throw (IO.userError "the empty heavy residual lost the old arithmetic fee")
  IO.println "PASS the empty addressed heavy rational residual keeps its reference charge"
