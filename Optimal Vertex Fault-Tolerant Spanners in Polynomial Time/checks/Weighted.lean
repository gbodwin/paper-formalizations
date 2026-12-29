import Weighted.Result
import Empirical.Mean
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let names := env.allImportedModuleNames
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut num : Nat := 0
  for (n,ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if let some m := names[i.toNat]? then
        if (`Weighted).isPrefixOf m || (`Empirical).isPrefixOf m then
          if ci.isUnsafe || ci.isPartial then
            unless n.getString! == "_unsafe_rec" do throwError "unsafe {n}"
            continue
          if ci.isAxiom then throwError "rejected {n}"
          for a in ← Lean.collectAxioms n do
            unless allowed.contains a do throwError "unexpected {a} at {n}"
          num := num + 1
  if num == 0 then throwError "empty audit"
  logInfo m!"PASS recursive audit of {num} declarations"
open PolynomialVFT.Weighted
#check combine_ok
#check sort_ok
#check enough
#check absorb
#check budget
#print emit
#check emit_ok
#print algorithm
#check front
#check rounding
#check page4
#check sortedHop
#print axioms PolynomialVFT.Weighted.sortedHop
#print axioms PolynomialVFT.Weighted.front
open PolynomialVFT.Empirical
#print PolynomialVFT.Empirical.exponent
#check equation3
#check PolynomialVFT.Empirical.mean
#check batchSquares
#check frequent_whp
#print controlled
#check empirical
#check relative
#print axioms PolynomialVFT.Empirical.empirical
#print axioms PolynomialVFT.Empirical.relative
#print axioms PolynomialVFT.Empirical.equation3
