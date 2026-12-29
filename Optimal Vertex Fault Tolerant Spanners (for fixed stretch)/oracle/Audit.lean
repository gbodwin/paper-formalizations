import Oracle
#print axioms FixedStretch.Oracle.reader
#print axioms FixedStretch.Oracle.fits
#print axioms FixedStretch.Oracle.six_bits
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let mut n : Nat := 0
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if mods[idx.toNat]? == some `Oracle then
        n := n+1
        for ax in ← collectAxioms name do
          unless permitted.contains ax do throwError "Unexpected axiom {ax} in {name}"
  unless n > 0 do throwError "No declarations audited"
  logInfo m!"Audited {n} declarations defined in Oracle."
  for root in #[``FixedStretch.Oracle.fits, ``FixedStretch.Oracle.six_bits] do
    let mut todo := #[root]
    let mut visited : NameSet := {}
    for _ in [:2000000] do
      if todo.isEmpty then break
      let name := todo.back!
      todo := todo.pop
      if visited.contains name then continue
      visited := visited.insert name
      let some info := env.checked.get.find? name | throwError "Missing {name}"
      todo := todo ++ info.type.getUsedConstants
      match info with
      | .axiomInfo _ => unless permitted.contains name do throwError "Unexpected axiom {name}"
      | .thmInfo d => todo := todo ++ d.value.getUsedConstants
      | .defnInfo d => todo := todo ++ d.value.getUsedConstants
      | .opaqueInfo d => todo := todo ++ d.value.getUsedConstants
      | .inductInfo d => todo := todo ++ d.ctors.toArray
      | _ => pure ()
    unless todo.isEmpty do throwError "Incomplete check"
    if root == ``FixedStretch.Oracle.fits then
      for req in #[``FixedStretch.theorem1,``FixedStretch.Oracle.reader,
        ``FixedStretch.Oracle.graph_code,``FixedStretch.Oracle.lower,``FixedStretch.span_distance] do
        unless visited.contains req do throwError "Missing dependency {req}"
    logInfo m!"Checked {visited.toArray.size} reachable constants for {root}"
