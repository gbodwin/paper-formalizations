import Lean
import Lean.Replay

/- Seed from every declaration in the selected modules. Traverse constants in
   types and bodies, including all inductives and constructors in each block.
   Use the stock replay kernel with an initially empty environment. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let targets := args.toArray.map String.toName
  if targets.isEmpty then throw <| IO.userError "No modules requested"
  let env ← importModules (targets.map fun m => { module := m }) {}
  let mods := env.allImportedModuleNames
  let mut todo : Array Name := #[]
  let mut direct := 0
  for (n,ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some md := mods[idx.toNat]? | continue
    if targets.any (fun t => t.isPrefixOf md) then
      if ci.isUnsafe || ci.isPartial then
        if !#[`PublicGoods.Economy.loop._unsafe_rec,`PublicGoods.Economy.sweep._unsafe_rec, `PublicGoods.Economy.Code.run._unsafe_rec, `PublicGoods.Economy.initSteps._unsafe_rec, `PublicGoods.Economy.Transport.traffic._unsafe_rec, `PublicGoods.Economy.Transport.Program.run._unsafe_rec, `PublicGoods.Exact.budget._unsafe_rec, `PublicGoods.Exact.solve._unsafe_rec, `PublicGoods.Exact.scan._unsafe_rec, `PublicGoods.Exact.eliminate._unsafe_rec, `PublicGoods.Exact.iterate._unsafe_rec, `PublicGoods.Exact.Bits.loopLP._unsafe_rec].contains n then
          throw <| IO.userError s!"unexpected unsafe or partial declaration {n}"
        IO.println s!"Compiler shim {n} excluded from logical seeds"
      else
        todo := todo.push n
        direct := direct + 1
  if direct == 0 then throw <| IO.userError "Empty target"
  let mut selected : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if selected.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"nonlogical dependency {n}"
    if ci.isAxiom && !#[`propext,`Quot.sound,`Classical.choice].contains n then
      throw <| IO.userError s!"forbidden axiom {n}"
    selected := selected.insert n ci
    for c in ci.getUsedConstantsAsSet do todo := todo.push c
    match ci with
    | .inductInfo info =>
      todo := todo ++ info.all.toArray ++ info.ctors.toArray
    | .ctorInfo info => todo := todo.push info.induct
    | .recInfo info => todo := todo ++ info.all.toArray
    | .quotInfo _ => todo := todo.push `Eq
    | _ => pure ()
  IO.println s!"Replaying {direct} seed declarations, {selected.size} total including dependencies"
  (← IO.getStdout).flush
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay selected
  for (n, _) in selected do
    if (checked.find? n).isNone then throw <| IO.userError s!"missing after replay: {n}"
  IO.println "PASS empty-environment kernel replay of the complete dependency closure"
