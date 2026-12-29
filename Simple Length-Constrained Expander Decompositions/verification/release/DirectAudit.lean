import LengthExpander

/-! Independent check over the kernel environment. No cached axiom summaries
or user-selected declarations are used. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernel := env.checked.get
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut queue : Array Name := #[]
  for (name, _) in kernel.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if let some m := modules[idx.toNat]? then
        if (`LengthExpander).isPrefixOf m then
          queue := queue.push name
  let roots := queue.size
  unless roots > 0 do throwError "No project roots"
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut cursor := 0
  while cursor < queue.size do
    let name := queue[cursor]!
    cursor := cursor+1
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := kernel.find? name | throwError "Unresolved dependency {name}"
    queue := queue ++ ci.type.getUsedConstants
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains name do throwError "Forbidden axiom {name}"
      axioms := axioms.insert name
    | .defnInfo d => queue := queue ++ d.value.getUsedConstants
    | .thmInfo d => queue := queue ++ d.value.getUsedConstants
    | .opaqueInfo d => queue := queue ++ d.value.getUsedConstants
    | .inductInfo i => queue := queue ++ i.ctors.toArray
    | .recInfo _ | .ctorInfo _ | .quotInfo _ => pure ()
  logInfo m!"PASS direct traversal of {roots} roots and {seen.toArray.size} total reachable constants. Axioms {axioms.toArray}"
