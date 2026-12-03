import DirectedFlowCutGap.PotentialBandDraw

open DirectedFlowCutGap PotentialBandCut BinaryArithmetic
open RationalEdgeThresholds (Weights)

private def dense : Vector (Vector Bool 4) 4 :=
  #v[#v[false,true,true,true],#v[false,false,true,true],
    #v[false,false,false,true],#v[false,false,false,false]]

private def lengths (period : Nat) (positive : 0 < period) (potential : Fin 4 → Nat) : Weights 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    ⟨(potential v-potential u).bits,period.bits,by rwa [value_bits]⟩

private def separatesDemands (cut : Finset (Fin 4 × Fin 4)) : Bool :=
  (0,3) ∈ cut && ((0,1) ∈ cut || (1,3) ∈ cut) &&
    ((0,2) ∈ cut || (2,3) ∈ cut) && ((0,1) ∈ cut || (1,2) ∈ cut || (2,3) ∈ cut) &&
    (1,3) ∈ cut && ((1,2) ∈ cut || (2,3) ∈ cut)

private def verify (period : Nat) (positive : 0 < period) (potential : Fin 4 → Nat) : IO Unit := do
  let w := lengths period positive potential
  unless exactFactor dense w potential period = some 1 do
    throw (IO.userError "incorrect certified instance factor")
  let some family := checkedFamily dense w potential period
    | throw (IO.userError "certificate rejected")
  unless family = fastFamily dense potential period do
    throw (IO.userError "checked family differs from the compressed band family")
  unless 0 < family.length && family.length ≤ 10 do
    throw (IO.userError "invalid small uniform horizon")
  for cut in family do
    unless separatesDemands cut do
      throw (IO.userError "a path for 0-to-3 or 1-to-3 survives")
  for u in List.finRange 4 do
    for v in List.finRange 4 do
      let count := family.countP (fun cut => decide ((u,v) ∈ cut))
      unless period*count ≤ 2*family.length*(potential v-potential u) do
        throw (IO.userError "an arc exceeds the marginal cap")
  IO.println s!"PASS dense ordered graph, period {period}, cuts {family.length}, all six demand paths separated and all arc caps verified"

private def verifyWeightedDraw (period : Nat) (positive : 0 < period) (potential : Fin 4 → Nat) : IO Unit := do
  let w := lengths period positive potential
  let rows := weightedRows dense potential period
  unless rows.length ≤ 5 && (rows.map Prod.snd).sum = period do
    throw (IO.userError "wrong row count or denominator")
  for (cut, count) in rows do
    unless 0 < count && separatesDemands cut do
      throw (IO.userError "weight-zero row or missed demand path")
  for u in List.finRange 4 do
    for v in List.finRange 4 do
      let count := (rows.map (fun (cut,copies) => if (u,v) ∈ cut then copies else 0)).sum
      unless count ≤ potential v-potential u do
        throw (IO.userError "an arc exceeds the exact weighted marginal")
  let width := FairBitWords.width period
  let budget := DefaultFamilySampler.tapeBudget period
  let tail := [true,false,true]
  let zeroTape := List.replicate width false ++ tail
  let rejectTape := List.replicate budget true ++ tail
  let expected := cut dense potential period 0
  unless checkedDraw dense w potential period zeroTape = some ((expected,false),(tail,width)) do
    throw (IO.userError "accepted draw or literal suffix is wrong")
  unless checkedDraw dense w potential period rejectTape = some ((expected,true),(tail,budget)) do
    throw (IO.userError "exhausted draw or literal suffix is wrong")
  unless checkedDraw dense w potential period [] = none &&
      checkedDraw dense w (fun _ => 0) period zeroTape = none do
    throw (IO.userError "insufficient tape or invalid certificate accepted")
  IO.println s!"PASS exact weighted rows {rows.length} at period {period}, all six paths, draw success and exhaustion with exact tape suffix"

def main : IO Unit := do
  verify 10 (by decide) (fun v => (#v[0,2,7,12] : Vector Nat 4)[v.val])
  verify 1000000000 (by decide) (fun v => (#v[0,1,999999999,1000000001] : Vector Nat 4)[v.val])
  verifyWeightedDraw 10 (by decide) (fun v => (#v[0,2,7,12] : Vector Nat 4)[v.val])
  verifyWeightedDraw 1000000000 (by decide) (fun v => (#v[0,1,999999999,1000000001] : Vector Nat 4)[v.val])
  let potential := fun v : Fin 4 => v.val
  let low := lengths 10 (by decide) potential
  unless exactFactor dense low potential 10 = some 0 && checkedFamily dense low potential 10 = some [∅] do
    throw (IO.userError "zero-factor case failed")
  unless exactFactor dense low (fun _ => 0) 10 = none &&
      checkedFamily dense low (fun _ => 0) 10 = none && exactFactor dense low potential 0 = none do
    throw (IO.userError "invalid certificate accepted")
  IO.println "PASS zero factor and empty singleton, incompatible potential rejected, zero period rejected"
