import RestorableShortestPaths
open Lean Meta

-- The first 208 roots are the uniquely named theorem declarations in the register.
-- The remaining nine entries are specifications, two of them structures.
set_option maxHeartbeats 0 in
run_meta do
  let env := (← getEnv).setExporting false
  let ns := (← IO.FS.readFile "roots").trimAscii.toString.splitOn "\n"
  unless ns.length == 217 do throwError "wrong root count"
  for raw in ns, i in [:ns.length] do
    let n := raw.toName
    let some ci := env.toKernelEnv.find? n | throwError "absent: {n}"
    if ci.isUnsafe || ci.isPartial then throwError "unsafe or partial: {n}"
    if i < 208 then
      let .thmInfo _ := ci | throwError "expected theorem: {n}"
    let mut checked := false
    let mut refs := ci.type.getUsedConstants
    if let some val := ci.value? true then
      let .ok inferred := Kernel.check env {} val | throwError "kernel rejected value of {n}"
      let .ok true := Kernel.isDefEq env {} inferred ci.type | throwError "different type: {n}"
      refs := refs ++ val.getUsedConstants
      checked := true
    else
      let .inductInfo info := ci | throwError "missing body: {n}"
      refs := refs ++ info.ctors.toArray
    let axs ← collectAxioms n
    let ty ← withOptions (fun o => (o.set `pp.width (120 : Nat)).set `pp.fullNames true) (ppExpr ci.type)
    let row := Json.mkObj [("name", toJson raw), ("type", toJson ty.pretty),
      ("checked_value", toJson checked), ("axioms", toJson (axs.map Name.toString)),
      ("refs", toJson (((refs.map Name.toString).toList.eraseDups).mergeSort))]
    IO.println row.compress
