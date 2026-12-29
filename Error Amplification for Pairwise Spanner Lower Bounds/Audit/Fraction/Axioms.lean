import Release.Fraction
import Lean.Util.CollectAxioms

/- Match by exact defining module, including generated and private declarations. -/
set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let roots : Array Name := #[`Release.Fraction]
  let mut total : Nat := 0
  let mut counts : Std.HashMap Name Nat := {}
  for key in roots do
    unless moduleNames.contains key do
      throwError "Module missing {key}"
    counts := counts.insert key 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if let some key := moduleNames[idx.toNat]? then
        if let some n := counts[key]? then
          counts := counts.insert key (n + 1)
          total := total + 1
          logInfo m!"CHECK {key} {name}"
          let axioms ← Lean.collectAxioms name
          for ax in axioms do
            unless allowed.contains ax do
              throwError "Disallowed axiom {ax} in {name}"
  for key in roots do
    let n := counts.getD key 0
    logInfo m!"MODULE {key} {n}"
  if total == 0 then
    throwError "No declarations checked"
  logInfo m!"Axiom audit passed: {total} declarations in {roots.size} modules. Allowed {allowed}"

#check Release.tolerance
#print axioms Release.tolerance
#check Release.assigned
#print axioms Release.assigned
#check Release.completeAt
#print axioms Release.completeAt
#check Release.kept
#print axioms Release.kept
#check Release.retained
#print axioms Release.retained
#check Release.relative
#print axioms Release.relative
#check Release.indexed
#print axioms Release.indexed
#check Release.set_bound
#print axioms Release.set_bound
#check Release.base_size
#print axioms Release.base_size
#check Release.uniform
#print axioms Release.uniform
