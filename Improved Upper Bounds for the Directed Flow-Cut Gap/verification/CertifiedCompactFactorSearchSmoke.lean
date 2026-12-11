import DirectedFlowCutGap.CertifiedCompactFactorSearch

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction one zero)
open RationalEdgeThresholds (Weights)
open CertifiedCompactFactorSearch (Route localFactor evaluate)

private def quarter : Fraction := ⟨(1 : Nat).bits,(4 : Nat).bits,by decide⟩
private def half : Fraction := ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩

private def wide : Adjacency 6 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val < 3 && 3 ≤ t.val)

private def units : Weights 6 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if wide[s.val][t.val] then one else zero

private def chain : Adjacency 5 :=
  Vector.ofFn fun s => Vector.ofFn fun t => s.val+1 == t.val

private def lengths : Weights 5 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if chain[s.val][t.val] then quarter else zero

private def mixed : Adjacency 8 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide ((s.val < 4 ∧ t.val = s.val+1) ∨
    (5 ≤ s.val ∧ t.val = 5+(s.val-5+1)%3))

private def mixedWeights : Weights 8 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if mixed[s.val][t.val] then
    if s.val < 5 then quarter else half
  else zero

def main : IO Unit := do
  let arc : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let arcWeights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let small := localFactor arc arcWeights
  let ranked := localFactor wide units
  unless small.factor == 1 && small.route == .endpoint && small.calls == 0 &&
      ranked.factor == 1 && ranked.route == .ranked && ranked.calls == 0 do
    throw (IO.userError "endpoint or rank certificate called the general oracle")
  IO.println "PASS endpoint and rank certificates return one without general trials"
  let conservative := localFactor chain lengths
  unless conservative.factor == 1 && conservative.route == .potential && conservative.calls == 0 &&
      !RationalRankedEdgeOracle.recognizes chain lengths do
    throw (IO.userError s!"conservative unranked chain evaluated through {repr conservative.route}")
  IO.println "PASS the ordered four-arc potential returns one through the conservative certificate"
  let cycle : Adjacency 3 := Vector.ofFn fun s => Vector.ofFn fun t => (s.val+1)%3 == t.val
  let cycles : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t => if cycle[s.val][t.val] then half else zero
  let expensive := localFactor cycle cycles
  unless expensive.factor == 2 && expensive.route == .general && expensive.calls == 2 &&
      evaluate mixed mixedWeights == 2 && evaluate (#v[] : Adjacency 0) (#v[] : Weights 0) == 0 do
    throw (IO.userError "mixed compact blocks or decision-only exact fallback disagreed")
  IO.println "PASS the compact maximum is two for a conservative component beside an odd cycle"
