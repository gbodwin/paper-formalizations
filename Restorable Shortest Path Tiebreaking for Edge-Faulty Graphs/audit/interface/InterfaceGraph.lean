import Interface
open Lean Meta
open RestorableShortestPaths Distributed Truncated Additive Blocks
set_option maxHeartbeats 0 in
run_meta do
  let env := (← getEnv).setExporting false
  let kernel := env.toKernelEnv
  let some dest ← IO.getEnv "INTERFACE_GRAPH" | throwError "Set INTERFACE_GRAPH"
  let out ← IO.FS.Handle.mk dest .write
  let tests := #[`Interface]
  let mut roots : NameSet := .ofList [``StartupInterface.Ready.mk]
  for i in [:env.header.moduleNames.size] do
    if !tests.contains env.header.moduleNames[i]! then continue
    for n in env.header.moduleData[i]!.constNames do
      if let some c := kernel.find? n then
        match c with
        | .thmInfo _ | .defnInfo _ =>
          if (← findDeclarationRanges? n).isSome then roots := roots.insert n
        | _ => pure ()
  let mut pending := roots.toArray.qsort Name.lt
  let mut done : NameSet := {}
  repeat
    let some n := pending.back? | break
    pending := pending.pop
    if done.contains n then continue
    done := done.insert n
    let some c := kernel.find? n | throwError "Unresolved dependency {n}"
    let some idx := env.getModuleIdxFor? n | throwError "No source module for {n}"
    let deps := c.getUsedConstantsAsSet.toArray.qsort Name.lt
    pending := pending ++ deps
    let mod := env.header.moduleNames[idx.toNat]!
    let isAx := match c with | .axiomInfo _ => true | _ => false
    let mut fields := [("name",toJson n.toString),("module",toJson mod.toString),
      ("axiom",toJson isAx),("partial",toJson c.isPartial),("unsafe",toJson c.isUnsafe),
      ("deps",toJson (deps.map Name.toString))]
    if roots.contains n then
      let opts := fun o : Options => (o.set `pp.width (120 : Nat)).set `pp.fullNames true
      if let some rg ← findDeclarationRanges? n then
        fields := fields ++ [("range",toJson [rg.range.pos.line, rg.range.endPos.line])]
      match c with
      | .thmInfo _ => fields := fields ++ [("kind",toJson "theorem")]
      | .ctorInfo _ => fields := fields ++ [("kind",toJson "constructor")]
      | .defnInfo v =>
        let body ← withOptions opts (ppExpr v.value)
        fields := fields ++ [("kind",toJson "definition"),("body",toJson body.pretty)]
      | _ => throwError "Unexpected target {n}"
      let ax ← collectAxioms n
      let ty ← withOptions opts (ppExpr c.type)
      fields := fields ++ [("axioms",toJson (ax.map Name.toString)),("type",toJson ty.pretty)]
    out.putStrLn (Json.mkObj fields).compress
  out.flush
