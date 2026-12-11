import DirectedFlowCutGap.MeasuredComputedPotentialWire

open DirectedFlowCutGap BinaryArithmetic
open BinaryRational (Fraction zero one)

private def fraction (a b : Nat) (positive : 0 < b) : Fraction :=
  ⟨a.bits,b.bits,by rwa [value_bits]⟩

private def reverseTriangle : Vector (Vector Bool 3) 3 :=
  #v[#v[false,false,false],#v[true,false,false],#v[true,true,false]]

private def mixed : RationalEdgeThresholds.Weights 3 :=
  #v[#v[zero,zero,zero],#v[fraction 2 3 (by decide),zero,zero],#v[one,fraction 1 3 (by decide),zero]]

private def check (source : Bits) (expected : Option Nat) : IO Nat := do
  let result := MeasuredComputedPotentialWire.factorSourceWithCachedPaths source
  let n := ((MeasuredRescaleWire.unpack source).map Sigma.fst).getD 0
  unless result.1 == expected && result.1 == ComputedPotentialWire.factor source &&
      0 < result.2 && result.2 ≤ MeasuredComputedPotentialWire.cachedPreparationBudget n source.length do
    throw (IO.userError "cached factor, parser or preparation charge mismatch")
  pure result.2

def main : IO Unit := do
  let reverseCharge ← check (MeasuredRescaleWire.encode reverseTriangle mixed) (some 1)
  let inconsistent := mixed.set 2 (mixed[2].set 0 (fraction 2 3 (by decide)))
  let refused ← check (MeasuredRescaleWire.encode reverseTriangle inconsistent) none
  IO.println s!"PASS cached exact-factor preparation checks a reverse graph and rejects inconsistent lengths, fees {reverseCharge}/{refused}"

  let adjacency : Vector (Vector Bool 4) 4 :=
    #v[#v[false,true,true,true],#v[false,false,true,true],
      #v[false,false,false,true],#v[false,false,false,false]]
  let coordinates := fun i : Fin 4 => (#v[0,1,999999999,1000000001] : Vector Nat 4)[i.val]
  let lengths : RationalEdgeThresholds.Weights 4 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if adjacency[s.val][t.val] then fraction (coordinates t-coordinates s) 1000000000 (by decide) else zero
  let denseCharge ← check (MeasuredRescaleWire.encode adjacency lengths) (some 1)
  unless (RationalComputedPotential.period lengths).size == 180 do
    throw (IO.userError "the common period fixture lost its large denominator")
  IO.println s!"PASS cached exact-factor preparation returns one on the dense 180-bit-period graph, fee {denseCharge}"

  let empty ← check (MeasuredRescaleWire.encode (#v[] : Vector (Vector Bool 0) 0) (#v[] : RationalEdgeThresholds.Weights 0)) (some 0)
  let malformed ← check [] none
  IO.println s!"PASS the empty graph certifies zero and malformed input refuses, fees {empty}/{malformed}"
