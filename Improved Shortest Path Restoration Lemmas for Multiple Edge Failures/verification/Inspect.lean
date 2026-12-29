import Restoration
import Lean.DeclarationRange
import Lean.Util.FoldConsts

/-! Export actual elaborated types and exact declaration locations,
plus the internal dependency graph of this paper. The build script runs this in the new check directory. -/

open Lean
set_option pp.proofs false
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let mut decls : NameSet := {}
  let mut origin : NameMap Name := {}
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if let some m := modules[i.toNat]? then
        if (`Restoration).isPrefixOf m then
          decls := decls.insert n
          origin := origin.insert n m
  let mut json := #[]
  for name in decls.toList do
    let some c := env.find? name | throwError "Missing declaration {name}"
    let some m := origin.find? name | throwError "No source module for {name}"
    let deps := c.getUsedConstantsAsSet.toList.filter (decls.contains ·)
    let mut line := 0
    let mut last := 0
    let mut label := ""
    let mut kind := ""
    if (`Restoration).isPrefixOf name && !name.isInternal then
      if let some loc ← findDeclarationRanges? name then
        line := loc.selectionRange.pos.line
        last := loc.range.endPos.line
        kind := match c with
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "def"
          | .inductInfo _ => "inductive"
          | _ => "generated"
        if kind != "generated" then
          let fmt ← Elab.Command.liftTermElabM do Meta.ppExpr c.type
          label := fmt.pretty 100
    json := json.push <| Json.mkObj [
      ("name", toJson name.toString), ("module", toJson m.toString),
      ("line", toJson line), ("last", toJson last), ("kind", toJson kind),
      ("type", toJson label), ("deps", toJson (deps.map Name.toString))]
  IO.FS.writeFile "declarations.json" (Json.compress (.arr json))
  logInfo m!"Extracted {json.size} declarations"
