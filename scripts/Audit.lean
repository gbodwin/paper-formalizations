import OnlineReachabilityPreservers
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let permitted := #[`propext, `Quot.sound, `Classical.choice]
  let mut localNames : NameSet := {}
  let mut modules : Nat := 0
  for m in mods do
    unless (`OnlineReachabilityPreservers).isPrefixOf m do continue
    modules := modules + 1
    let path ← findOLean m
    let mut files := #[path]
    let server := OLeanLevel.server.adjustFileName path
    if ← server.pathExists then
      files := files.push server
      let priv := OLeanLevel.private.adjustFileName path
      if ← priv.pathExists then files := files.push priv
    let parts ← readModuleDataParts files
    let some part := parts.back? | throwError "Missing module data for {m}"
    for n in part.1.constNames do
      localNames := localNames.insert n
  let mut todo := []
  let mut generated : Nat := 0
  let mut proofs : Nat := 0
  let kernel := env.toKernelEnv
  for n in localNames do
    let some c := env.find? n | throwError "Missing {n}"
    let axioms ← Lean.collectAxioms n
    for a in axioms do
      unless permitted.contains a do throwError "Unapproved axiom {a} in {n}"
    if c.isUnsafe || c.isPartial then
      if c.isTheorem then throwError "Unsafe theorem {n}"
      generated := generated + 1
    else
      if c.isTheorem then proofs := proofs + 1
      todo := n :: todo
  unless modules > 1 && proofs > 0 do throwError "Empty audit"
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := kernel.find? n | throwError "Unknown proof dependency {n}"
    if c.isUnsafe || c.isPartial then throwError "Unsafe dependency {n}"
    if let .axiomInfo _ := c then
      unless permitted.contains n do throwError "Unapproved dependency {n}"
      used := used.insert n
    for dep in c.getUsedConstantsAsSet do
      if !seen.contains dep then todo := dep :: todo
  logInfo m!"Audited {localNames.toList.length} names in {modules} modules, {proofs} theorems and {generated} excluded compiler helpers."
  logInfo m!"Recursive proof dependencies including roots {seen.toList.length}. Axioms {used.toList}"
