import DirectedFlowCutGap.PaidOriginalDemandFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (arcSet)
open PaidOriginalDemandFactor (evaluate unitResidual)

private def single : Adjacency 2 := #v[#v[false,true],#v[false,false]]
private def singleWeights : Weights 2 :=
  let z := BinaryRational.zero
  #v[#v[z,BinaryRational.one],#v[z,z]]
private def shortcut : Adjacency 3 := #v[#v[false,true,true],#v[false,false,true],#v[false,false,false]]
private def quarter : BinaryRational.Fraction := ⟨(1 : Nat).bits,(4 : Nat).bits,by decide⟩
private def half : BinaryRational.Fraction := ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
private def shortcutWeights : Weights 3 :=
  let z := BinaryRational.zero
  #v[#v[z,quarter,BinaryRational.one],#v[z,z,quarter],#v[z,z,z]]
private def halfShortcutWeights : Weights 3 :=
  let z := BinaryRational.zero
  #v[#v[z,half,half],#v[z,z,half],#v[z,z,z]]
private def cycleAndUnit : Adjacency 4 :=
  #v[#v[false,true,false,true],#v[false,false,true,false],#v[true,false,false,false],#v[false,false,false,false]]
private def cycleAndUnitWeights : Weights 4 :=
  let z := BinaryRational.zero
  #v[#v[z,half,z,BinaryRational.one],#v[z,z,half,z],#v[half,z,z,z],#v[z,z,z,z]]

def main : IO Unit := do
  unless decide ((arcSet (unitResidual single singleWeights)).card = 0 ∧
      RationalInstanceEdgeFactor.least (unitResidual single singleWeights) singleWeights = 0 ∧
      evaluate single singleWeights = 1) do
    throw (IO.userError "a direct unit demand must keep its factor-one floor after deletion")
  IO.println "PASS a paid unit arc leaves an empty residual and the exact factor stays one"
  unless decide ((arcSet (unitResidual shortcut shortcutWeights)).card = 2 ∧
      demands shortcut shortcutWeights = demands (unitResidual shortcut shortcutWeights) shortcutWeights ∧
      evaluate shortcut shortcutWeights = 0) do
    throw (IO.userError "a redundant unit arc must preserve the empty-cut test and threshold demands")
  IO.println "PASS a cheap detour around a unit shortcut keeps the exact factor zero"
  unless decide ((arcSet (unitResidual cycleAndUnit cycleAndUnitWeights)).card = 3 ∧
      evaluate cycleAndUnit cycleAndUnitWeights = RationalInstanceEdgeFactor.least cycleAndUnit cycleAndUnitWeights ∧
      evaluate cycleAndUnit cycleAndUnitWeights = 2) do
    throw (IO.userError "paying a separate unit arc must preserve the factor-two half cycle")
  IO.println "PASS paying a separate unit arc leaves the half-cycle exact factor two"
  let halfPaid := HeavyResidualSurplusQuota.remove shortcut {(0,2)}
  unless decide ((0,2) ∉ demands shortcut halfShortcutWeights ∧
      (0,2) ∈ demands halfPaid halfShortcutWeights) do
    throw (IO.userError "paying a subunit arc can change the recomputed demand relation")
  IO.println "PASS paying a half-length shortcut can create a new recomputed demand"
