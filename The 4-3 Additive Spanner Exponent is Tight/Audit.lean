import Complete
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
set_option maxHeartbeats 10000000
open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : NameSet := {}
  let targets : Array Name := #[`Additive, `Additive.Average, `Additive.Base, `Additive.Box, `Additive.Counts, `Additive.Deletion, `Additive.Density, `Additive.Designated, `Additive.Digits, `Additive.ExactGap, `Additive.Finite, `Additive.Gap, `Additive.Label, `Additive.Main, `Additive.Packing, `Additive.Product, `Additive.Routes, `Additive.Scale, `Additive.Size, `Additive.Turns, `Appendix, `Boundary, `Complete, `Details, `Emulator, `Encode, `ExactFamily, `Fidelity, `Independent, `Layered, `Main, `Obstacle, `Obstacle.Certificate, `Obstacle.Decode, `Obstacle.Enumerate, `Obstacle.Numbers, `Obstacle.Paths, `Projection, `Regime, `Review, `Segments, `Shorter, `Split, `Weighted]
  for m in targets do
    unless mods.contains m do throwError "Unloaded {m}"
  let mut todo : List Name := []
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let m := mods[idx.toNat]!
      if targets.contains m then
        count := count + 1
        todo := name :: todo
        for ax in ← Lean.collectAxioms name do
          unless allowed.contains ax do throwError "illegal {ax} in {name}"
  unless count > 0 do throwError "No project declarations"
  let mut roots : NameSet := {}
  repeat
    match todo with
    | [] => break
    | name :: rest =>
      todo := rest
      if seen.contains name then continue
      seen := seen.insert name
      let some ci := env.find? name | throwError "missing {name}"
      if ci.isAxiom then
        roots := roots.insert name
        unless allowed.contains name do throwError "illegal dependency {name}"
      for dep in ci.getUsedConstantsAsSet do
        unless seen.contains dep do todo := dep :: todo
  logInfo m!"Project declarations {count}, recursive closure {seen.toList.length}, axioms {roots.toList}"

#print axioms Independent.shorter
#print axioms AdditiveLB.Shorter.exact_mask
#print axioms Independent.dimensions
#print axioms Details.attains
#print axioms Independent.appendix
#print axioms Details.no_constant
#print axioms AdditiveLB.theorem_one
#print axioms AdditiveLB.theorem_two
#print axioms AdditiveLB.theorem_three
