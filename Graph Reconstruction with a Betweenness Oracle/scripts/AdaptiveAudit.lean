import Oracle.Adaptive
import Oracle
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  for m in modules do
    if !(Name.isPrefixOf `Oracle m) then continue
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
  logInfo m!"{total} project declarations passed. Allowed axioms {allowed}"

#print axioms Oracle.theorem9
#print axioms Oracle.lower
#print axioms Oracle.distance_lower
#print axioms Oracle.lemma15
#print axioms Oracle.lemma16
#print axioms Oracle.lemma33
#print axioms Oracle.bounded
#print axioms Oracle.unique_paths
#print axioms Oracle.counter30
#print axioms Oracle.lemma23
#check Oracle.bounded
#check Oracle.unique_paths
#print axioms Oracle.tree_cert
#print axioms Oracle.verify21
#print axioms Oracle.verify28
#print axioms Oracle.checked_attempt
#print axioms Oracle.schedule
#print axioms Oracle.adapt_degree
#print axioms Oracle.adaptive21
#print axioms Oracle.adaptive28
#check Oracle.Cert
#check Oracle.verify21
#check Oracle.verify28
#check Oracle.Attempt
#check Oracle.UnknownDegree
#check Oracle.adaptive21
#check Oracle.adaptive28
