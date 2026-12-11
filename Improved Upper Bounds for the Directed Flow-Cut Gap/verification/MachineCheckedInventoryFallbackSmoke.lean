import DirectedFlowCutGap.MachineCheckedInventoryFallback

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

def main : IO Unit := do
  let triangle : Adjacency 3 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let half : Fraction := ⟨[true,false],[false,true,false],by decide⟩
  let weights : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if triangle[s.val][t.val] then half else zero
  let engine := MachineCheckedTrialGraphFallback.engine 2
  let reached := MachineCheckedInventoryFactorSearch.runUsing engine triangle weights
  let old := MachineGraphFactorSearch.runWithEngine engine triangle weights
  unless reached.factor == 2 && reached.calls == 2 && reached.factor == old.factor &&
      reached.calls == old.calls && reached.trialWork == old.trialWork && reached.setup > old.setup && reached.setup < 326886556 do
    throw (IO.userError "the addressed inventory changed the padded triangle factor or ignored its work")
  IO.println s!"PASS addressed inventory retains factor 2 and two trials, setup {reached.setup}, trials {reached.trialWork}"
  let ordinary := MachineCheckedInventoryFallback.ordinaryUsing engine triangle weights
  let original := MachineGraphFactorFallback.ordinaryUsing engine triangle weights
  unless ordinary.cuts == original.cuts && ordinary.cuts.length == 43 &&
      ordinary.trialWork == original.trialWork && ordinary.historyWork == original.historyWork do
    throw (IO.userError "the ordinary fallback changed its cut order or trial and construction ledgers")
  IO.println s!"PASS ordinary fallback retains 43 ordered cuts, recorded {ordinary.recorded}"

  let graph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]
  let fifth := word (1/5)
  let lengths : Weights 3 := #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]
  let processed := MachineCheckedInventoryFallback.processedUsing engine graph lengths
  let oldProcessed := MachineGraphFactorFallback.processedUsing engine graph lengths
  unless processed.cuts == oldProcessed.cuts && processed.cuts.length == 31 &&
      processed.trialWork == oldProcessed.trialWork && processed.historyWork == oldProcessed.historyWork do
    throw (IO.userError "the processed fallback changed its cut order or trial and construction ledgers")
  IO.println s!"PASS processed fallback retains 31 ordered cuts, recorded {processed.recorded}"

  let frame := MeasuredRescaleWire.encode graph lengths
  let tape := List.replicate 64 false ++ [true,false]
  let actual := MachineCheckedInventoryFallback.drawSource frame tape
  let expected := MachineCheckedTrialGraphFallback.drawSource frame tape
  let some ⟨3,result⟩ := actual.1.1 | throw (IO.userError "the valid framed graph was refused")
  let some ⟨3,prior⟩ := expected.1.1 | throw (IO.userError "the reference framed graph was refused")
  let some cut := result.frame | throw (IO.userError "the checked graph omitted the selected cut")
  let some reference := prior.frame | throw (IO.userError "the reference omitted the selected cut")
  let invalid := MachineCheckedInventoryFallback.drawSource [] tape
  unless cut.bits == reference.bits && cut.remaining == reference.remaining &&
      cut.defaulted == reference.defaulted && actual.2 == 0 && expected.2 == 0 && invalid.1.1.isNone && invalid.2 == 0 do
    throw (IO.userError "the checked input changed the selected cut, remaining tape or malformed result")
  IO.println s!"PASS the literal graph preserves its cut and {cut.remaining.1.length} unread bits, fallback work {actual.2}"
