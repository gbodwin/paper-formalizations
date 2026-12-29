import Oracle
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let extra := #[`Oracle.Witness, `Oracle.Reduction, `Oracle.RowOracle, `Oracle.LocalLimits, `Oracle.CellLimit, `Oracle.LocalRates, `Oracle]
  for m in extra do
    unless modules.contains m do throwError "Missing {m}"
    let mut count : Nat := 0
    for (n, ci) in env.constants.toList do
      let some i := env.getModuleIdxFor? n | continue
      if modules[i.toNat]? != some m then continue
      count := count + 1
      if ci.type.hasSorry || (ci.value? true).any (·.hasSorry) then
        throwError "Placeholder found in {n}"
      if ci.isUnsafe then throwError "Unsafe declaration {n}"
      for ax in ← Lean.collectAxioms n do
        unless allowed.contains ax do
          throwError "Disallowed axiom {ax} in {n}"
    if count == 0 && m != `Oracle then throwError "No declarations found for {m}"
    logInfo m!"{m} passed ({count})"
    total := total + count
  if total == 0 then throwError "Empty audit"
  logInfo m!"{total} supplement declarations passed. Allowed axioms {allowed}"

#print axioms Oracle.proper_examples
#print axioms Oracle.lemma29
#print axioms Oracle.via_reduction
#print axioms Oracle.Generic.lemma23_generic
#print axioms Oracle.external_pair_lower
#print axioms Oracle.weak_star_lower
#print axioms Oracle.ranged26
#print axioms Oracle.large_parameter
#print axioms Oracle.local16
#print axioms Oracle.local29
#check Oracle.proper_examples
#check Oracle.lemma29
#check Oracle.Generic.lemma23_generic
#check Oracle.large_parameter
#check Oracle.local29
