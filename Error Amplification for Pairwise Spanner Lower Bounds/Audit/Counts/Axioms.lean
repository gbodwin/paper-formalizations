import Gate.Counting
import Lean.Util.CollectAxioms

/- Match by exact defining module, including generated and private declarations. -/
set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let roots : Array Name := #[`Gate.Counting]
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

#check Gate.counts
#print axioms Gate.counts
#check Gate.short_count
#print axioms Gate.short_count
#check Gate.collision
#print axioms Gate.collision
#check Gate.aligned_exact
#print axioms Gate.aligned_exact
#check Gate.failure
#print axioms Gate.failure
