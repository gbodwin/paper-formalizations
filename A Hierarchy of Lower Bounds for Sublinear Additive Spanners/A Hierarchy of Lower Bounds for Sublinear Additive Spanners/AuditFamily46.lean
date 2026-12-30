import Full46
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let project : Array Name := #[ `Sequence41,`Unique41,`Digits,`Alphabet,`ModCounts,`ModLimit,`OriginalHop,`Full46]
  let mut count : Nat := 0
  let mut found : NameSet := {}
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some m := modules[idx.toNat]? | continue
    unless project.contains m do continue
    count := count + 1
    found := found.insert m
    for a in ← Lean.collectAxioms name do
      unless #[`propext,`Classical.choice,`Quot.sound].contains a do
        throwError "Unapproved {a} in {name}"
  for n in project do
    unless found.contains n do throwError "Missing module {n}"
  logInfo m!"Recursive audit passed for {count} declarations in {project.size} modules"
#print axioms Ports.uniqueShortest
#print axioms Radix.count
#print axioms Radix.family
#print axioms Radix.scales
#print axioms Radix.full46
