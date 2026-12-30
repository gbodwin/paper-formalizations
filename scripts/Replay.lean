import Lean.Replay
import Lean.CoreM

/-! Group the local dependency closure into one fresh kernel replay.
Read the same final olean parts as LeanChecker.replayFromImports.
The initial environment has no paper modules, only upstream imports. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [closure] := args | throw (IO.userError "expected a module list")
  let mut batch : Std.HashMap Name ConstantInfo := {}
  let mut external : NameSet := {}
  let mut seen : NameSet := {}
  let mut skips := 0
  for line in (← IO.FS.lines closure) do
    let mod := line.toName
    unless (`OnlineReachabilityPreservers).isPrefixOf mod && !seen.contains mod do
      throw (IO.userError s!"unexpected module {mod}")
    let path ← findOLean mod
    let mut files := #[path]
    let server := OLeanLevel.server.adjustFileName path
    if ← server.pathExists then
      files := files.push server
      let priv := OLeanLevel.private.adjustFileName path
      if ← priv.pathExists then files := files.push priv
    let parts ← readModuleDataParts files
    let some first := parts[0]? | throw (IO.userError s!"no data for {mod}")
    for dep in first.1.imports do
      if (`OnlineReachabilityPreservers).isPrefixOf dep.module then
        unless seen.contains dep.module do throw (IO.userError s!"missing predecessor {dep.module}")
      else external := external.insert dep.module
    let some last := parts.back? | throw (IO.userError "empty data")
    let data := last.1
    unless data.constNames.size == data.constants.size do throw (IO.userError "bad constants")
    for name in data.constNames, ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        skips := skips+1
        IO.println s!"Unsafe or partial (outside theorem replay) {mod} {name}"
      batch := batch.insert name ci
    seen := seen.insert mod
    IO.println s!"loaded {mod} {data.constants.size}"
  let imports := external.toList.toArray.map fun module => ({module} : Import)
  let env ← importModules imports {}
  for mod in env.allImportedModuleNames do
    if (`OnlineReachabilityPreservers).isPrefixOf mod then
      throw (IO.userError s!"unexpected paper import {mod}")
  IO.println s!"Replaying {batch.size} paper names from {seen.toList.length} modules against {imports.size} direct upstream imports. Kernel skips {skips} unsafe or partial entries."
  let checked ← env.toKernelEnv.replay batch
  for (name,ci) in batch do
    unless ci.isUnsafe || ci.isPartial || (checked.find? name).isSome do
      throw (IO.userError s!"missing checked declaration {name}")
  IO.println "Fresh paper kernel replay passed"
