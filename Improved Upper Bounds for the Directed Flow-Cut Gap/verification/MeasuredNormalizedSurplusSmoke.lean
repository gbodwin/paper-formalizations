import DirectedFlowCutGap.MeasuredNormalizedSurplusWire

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

private def charged (source tape : Bits) : IO (Option (Σ n, RationalGuardedLargeBudgetEdgeWire.Draw n)) := do
  let result := MeasuredNormalizedSurplusWire.draw source 1 tape
  let dimension := ((MeasuredRescaleWire.unpackPaid source).1.map Sigma.fst).getD 0
  let cap := MeasuredNormalizedSurplusWire.budget dimension source.length 1
  unless result.2 ≤ cap do
    throw (IO.userError s!"recorded charge {result.2} exceeded {cap}")
  IO.println s!"PASS measured original surplus frame of {source.length} bits, charge {result.2}"
  pure result.1

def main : IO Unit := do
  let boundary : Fraction := ⟨[true,false,true,false,false], [false,false,true,false], by decide⟩
  let outside : Fraction := ⟨(81 : Nat).bits, (64 : Nat).bits, by decide⟩
  unless (BinarySurplusGuard.run [true,false,true,false] [true,false] boundary).1 &&
      !(BinarySurplusGuard.run [true,false,true,false] [true,false] outside).1 do
    throw (IO.userError "padded binary guard lost its closed endpoint")
  IO.println "PASS padded binary surplus boundary and strict refusal above it"
  let adjacency : Adjacency 5 := Vector.ofFn fun i =>
    Vector.ofFn fun j => decide ((i = 0 ∧ j = 1) ∨ (i ≠ 0 ∧ i ≠ j))
  let small : Fraction := ⟨(1 : Nat).bits, (64 : Nat).bits, by decide⟩
  let weights : RationalEdgeThresholds.Weights 5 := Vector.ofFn fun i =>
    Vector.ofFn fun j => if i = 0 ∧ j = 1 then one else small
  let total := RationalEdgeDecomposition.originalTotal adjacency weights
  let support := RationalNearUnitEdgeFamily.mandatory adjacency weights
  let count := RationalPositiveArcEdgeFamily.count adjacency weights
  unless total == 5 / 4 && decide (support = {(0, 1)}) && count == 17 do
    throw (IO.userError "fixture missed the denser common-arc boundary")
  unless decide (NormalizedSurplusQuota.Band 5 total support.card) do
    throw (IO.userError "fixture missed the surplus guard")
  let cuts := NormalizedSurplusQuota.cuts adjacency weights
  unless cuts.length == 10 && cuts.all (fun cut => decide (cut = {(0, 1)})) do
    throw (IO.userError "normalized quota did not hit the demanded arc")
  let source := MeasuredRescaleWire.encode adjacency weights
  let suffix : Bits := [true, false, true, false]
  let tape := List.replicate 4 false ++ suffix
  match ← charged source tape with
  | some ⟨5, some ((some cut, _), (rest, used))⟩ =>
    unless decide (cut = {(0, 1)}) && rest == suffix && used == 4 do
      throw (IO.userError "normalized original draw changed the cut or unread tape")
  | _ => throw (IO.userError "normalized original frame draw refused")
  let noPaths : Adjacency 5 := Vector.ofFn fun i => Vector.ofFn fun j => decide (i = j)
  let quarters : RationalEdgeThresholds.Weights 5 := Vector.ofFn fun _ =>
    Vector.ofFn fun _ => ⟨(1 : Nat).bits, (4 : Nat).bits, by decide⟩
  let emptySource := MeasuredRescaleWire.encode noPaths quarters
  let emptyTotal := RationalEdgeDecomposition.originalTotal noPaths quarters
  unless emptyTotal == 5 / 4 &&
      (NormalizedSurplusQuota.cuts noPaths quarters).length == 1 &&
      decide (RationalNearUnitEdgeFamily.mandatory noPaths quarters = ∅) do
    throw (IO.userError "fixture missed the low mandatory weight")
  let excluded ← charged emptySource tape
  unless excluded.isNone do
    throw (IO.userError "out-of-band original frame accepted")
  let acyclic : Adjacency 5 := Vector.ofFn fun i =>
    Vector.ofFn fun j => decide (i < j)
  let light : Fraction := ⟨(9 : Nat).bits, (80 : Nat).bits, by decide⟩
  let lightWeights : RationalEdgeThresholds.Weights 5 := Vector.replicate 5 (Vector.replicate 5 light)
  let lightTotal := RationalEdgeDecomposition.originalTotal acyclic lightWeights
  let lightArcs := RationalNearUnitEdgeFamily.mandatory acyclic lightWeights
  unless lightTotal == 9 / 8 && decide (lightArcs = ∅) &&
      decide (NormalizedSurplusQuota.Band 5 lightTotal lightArcs.card) do
    throw (IO.userError "fixture missed the accepted low mandatory mass")
  match ← charged (MeasuredRescaleWire.encode acyclic lightWeights) (false :: suffix) with
  | some ⟨5, some ((some cut, _), (rest, used))⟩ =>
    unless decide (cut = ∅) && rest == suffix && used == 1 do
      throw (IO.userError "empty branch changed cut or unread tape")
  | _ => throw (IO.userError "low mandatory mass original frame refused")
  let dense : Adjacency 5 := Vector.ofFn fun i =>
    Vector.ofFn fun j => decide (i ≠ j)
  let crowded : Fraction := ⟨(21 : Nat).bits, (400 : Nat).bits, by decide⟩
  let crowdedWeights : RationalEdgeThresholds.Weights 5 :=
    Vector.replicate 5 (Vector.replicate 5 crowded)
  let crowdedTotal := RationalEdgeDecomposition.originalTotal dense crowdedWeights
  let crowdedSupport := RationalNearUnitEdgeFamily.mandatory dense crowdedWeights
  unless crowdedTotal == 21 / 20 && crowdedSupport.card == 20 &&
      decide (NormalizedSurplusQuota.Band 5 crowdedTotal crowdedSupport.card) do
    throw (IO.userError "fixture missed the certified oversize support")
  match ← charged (MeasuredRescaleWire.encode dense crowdedWeights) (false :: suffix) with
  | some ⟨5, some ((some cut, _), (rest, used))⟩ =>
    unless decide (cut = ∅) && rest == suffix && used == 1 do
      throw (IO.userError "oversize support changed cut or unread tape")
  | _ => throw (IO.userError "oversize support original frame refused")
  let malformed ← charged [] tape
  unless malformed.isNone do
    throw (IO.userError "malformed original frame accepted")
  IO.println "PASS 17 positive arcs on five vertices at total 5/4, ten demanded cuts, four consumed bits and exact unread tape"
  IO.println "PASS accepted empty cut with exact tape, outside-surplus and malformed refusal"
  IO.println "PASS oversize mandatory support returned the empty cut with exact unread tape"
