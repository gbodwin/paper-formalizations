import MLWAS
import Lean.Replay
import Lean.Util.FoldConsts

/- Rebuild all project declarations and the entire proof dependency closure
   in an empty kernel. No preloaded theorem is available to the new kernel. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let mut todo : List Name := []
  let mut found : Std.HashMap Name ConstantInfo := {}
  for (n, val) in env.constants.toList do
    if val.isUnsafe || val.isPartial then continue
    let some idx := env.getModuleIdxFor? n | continue
    let some m := mods[idx.toNat]? | continue
    if (`MLWAS).isPrefixOf m then todo := n :: todo
  let roots := todo
  if roots.isEmpty then throwError "Empty project"
  while !todo.isEmpty do
    let n :: more := todo | break
    todo := more
    if found.contains n then continue
    let some ci := env.find? n | throwError "Missing dependency {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsupported dependency {n}"
    found := found.insert n ci
    for k in ci.getUsedConstantsAsSet do
      if !found.contains k then todo := k :: todo
    if let .inductInfo i := ci then
      for k in i.all do
        if !found.contains k then todo := k :: todo
  let replayed ← (← mkEmptyEnvironment).toKernelEnv.replay found
  for n in roots do
    if (replayed.find? n).isNone then throwError "Missing replayed declaration {n}"
  logInfo m!"Empty-kernel replay verified {roots.length} project declarations with {found.size} total constants"
