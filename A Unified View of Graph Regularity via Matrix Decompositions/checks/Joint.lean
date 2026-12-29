import Lean.CoreM
import Lean.Replay
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project := ((← IO.FS.readFile "combined.txt").splitOn "\n").filter (· != "") |>.map String.toName
  unless project.length == 808 && project.eraseDups.length == project.length do
    throw <| IO.userError "Bad project list"
  let mut skipped := 0
  let mut external : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for name in project do
    let path ← findOLean name
    let mut files := #[path]
    for lev in [OLeanLevel.server,OLeanLevel.private] do
      let f := lev.adjustFileName path
      if ← f.pathExists then files := files.push f
    let parts ← readModuleDataParts files
    let some (obj,_) := parts.back? | throw <| IO.userError "Missing module"
    for imp in obj.imports do
      unless project.contains imp.module || external.any (fun e => e.module == imp.module) do
        external := external.push {module:=imp.module}
  let merged ← importModules (project.toArray.map fun m => {module:=m}) {} 0
  let localMods := merged.header.moduleNames.map (fun m => project.contains m)
  for (n,ci) in merged.constants.toList do
    if let some i := merged.getModuleIdxFor? n then
      if localMods[i.toNat]! then
        if ci.isUnsafe || ci.isPartial then
          unless ci.name.toString.contains "_unsafe_rec" do throw <| IO.userError s!"Unexpected nonkernel declaration {n}"
          skipped := skipped + 1
        else
          decls := decls.insert n ci
  unless decls.size + skipped == 22094 do throw <| IO.userError "Wrong declaration count"
  let base ← importModules external {} 0
  for m in base.header.moduleNames do
    if project.contains m then throw <| IO.userError s!"Project in baseline {m}"
  for (n,_) in decls do
    if base.contains n then throw <| IO.userError s!"Already present {n}"
  IO.println s!"External baseline {base.header.moduleNames.size} imports. No project declarations."
  IO.println s!"Compiler-generated partial recursors skipped by stock kernel replay {skipped}"
  IO.println s!"Replaying {decls.size} constants from {project.length} project modules"
  let checked ← base.toKernelEnv.replay decls
  for (n,_) in decls do
    if (checked.find? n).isNone then throw <| IO.userError s!"Missing after replay {n}"
  IO.println "JOINT_KERNEL_PASS"
