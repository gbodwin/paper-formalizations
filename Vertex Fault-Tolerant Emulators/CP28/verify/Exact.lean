import Lean.CoreM
import Lean.Replay
open Lean

/-- Start with every declaration from the paper project, including private and generated ones.
Compute the transitive closure of types, proof terms, opaque bodies and mutual inductives. -/
def exactReplay (env : Environment) : IO Unit := do
  let mods := env.allImportedModuleNames
  let ms := mods.filter fun n => (`VFTEmulators).isPrefixOf n
  IO.println s!"Imported {ms.size} project modules"
  unless ms.size == 401 do throw (IO.userError "incomplete import closure")
  let mut todo : Array Name := #[]
  for (n,c) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := mods[idx.toNat]!
      if (`VFTEmulators).isPrefixOf m then
        if c.isUnsafe || c.isPartial then
          unless #[
            `VFTEmulators.Gadget.ball._unsafe_rec,
            `VFTEmulators.Stream.tune._unsafe_rec,
            `VFTEmulators.Stream.attempt._unsafe_rec,
            `VFTEmulators.Stream.layer._unsafe_rec,
            `VFTEmulators.Stream.horner._unsafe_rec,
            `VFTEmulators.Stream.grid._unsafe_rec,
            `VFTEmulators.Stream.repeatScan._unsafe_rec,
            `VFTEmulators.Chrono.chosen._unsafe_rec,
            `VFTEmulators.Dual.sortCharge._unsafe_rec,
            `VFTEmulators.Dual.residual._unsafe_rec,
            `VFTEmulators.Dual.seek._unsafe_rec,
            `VFTEmulators.Dual.priced._unsafe_rec,
            `VFTEmulators.Dual.unrank._unsafe_rec,
            `VFTEmulators.Finder.best._unsafe_rec,
            `VFTEmulators.Fast.run._unsafe_rec,
            `VFTEmulators.Finder.loop._unsafe_rec,
            `VFTEmulators.Finder.hopCharge._unsafe_rec,
            `VFTEmulators.Finder.tableCharge._unsafe_rec,
            `VFTEmulators.Fast.scan._unsafe_rec,
            `VFTEmulators.Finder.layers._unsafe_rec,
            `VFTEmulators.Fast.setup._unsafe_rec,
            `VFTEmulators.Length.decode._unsafe_rec,
            `VFTEmulators.Dual.ascend._unsafe_rec,
            `VFTEmulators.Dual.execute._unsafe_rec,
            `VFTEmulators.Dual.layers._unsafe_rec,
            `VFTEmulators.Dual.loop._unsafe_rec,
            `VFTEmulators.Dual.row._unsafe_rec,
            `VFTEmulators.search._unsafe_rec,
            `VFTEmulators.visit._unsafe_rec].contains n do throw (IO.userError s!"unexpected generated root {n}")
          IO.println s!"non-kernel generated root {n}"
          continue
        todo := todo.push n
  let roots := todo
  if roots.isEmpty then throw (IO.userError "no project roots")
  let mut subset : Std.HashMap Name ConstantInfo := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if subset.contains n then continue
    let some ci := env.find? n | throw (IO.userError s!"missing {n}")
    if ci.isPartial || ci.isUnsafe then throw (IO.userError s!"not total or unsafe: {n}")
    subset := subset.insert n ci
    for u in ci.getUsedConstantsAsSet do todo := todo.push u
    match ci with
    | .inductInfo i => for u in i.all do todo := todo.push u
    | .quotInfo _ => todo := todo.push `Eq
    | .axiomInfo _ =>
      unless #[`propext,`Classical.choice,`Quot.sound].contains n do
        throw (IO.userError s!"forbidden axiom {n}")
      axioms := axioms.insert n
    | _ => pure ()
  IO.println s!"roots {roots.size}, closure {subset.size}, axioms {axioms.toList}"
  (← IO.getStdout).flush
  let fresh ← mkEmptyEnvironment
  let checked ← fresh.toKernelEnv.replay subset
  for (n,_) in subset.toList do
    if (checked.find? n).isNone then throw (IO.userError s!"missing after replay {n}")
  IO.println "Exact closure replay passed in fresh kernel environment."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `VFTEmulators.Paper}] {}
  exactReplay env
