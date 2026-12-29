import LightEFTApproved
import Lean.Replay

/-! Recheck every mathematical declaration and its recursive type and body dependencies
from an empty kernel environment. The input audit is regenerated from the same root.
Reject any unsupported constant before invoking kernel replay. -/

open Lean in
run_cmd do
  let some path ← IO.getEnv "CORRECTED_LIGHT_EFT_AUDIT_OUTPUT"
    | throwError "Missing audit directory"
  let f ← IO.FS.Handle.mk (System.FilePath.mk path / "recursive-dependencies.tsv") .read
  let _ ← f.getLine
  let mut wanted : Std.HashSet String := {}
  repeat
    let line ← f.getLine
    if line.isEmpty then break
    let name := (line.splitOn "\t").head!
    if wanted.contains name then throwError "Duplicate name {name}"
    wanted := wanted.insert name
  unless wanted.size > 0 do throwError "Empty dependency inventory"
  let env := (← getEnv).setExporting false
  let mut selected : Std.HashMap Name ConstantInfo := {}
  for (n,c) in env.constants.toList do
    if !wanted.contains n.toString then continue
    if c.isUnsafe || c.isPartial then throwError "Unsupported declaration {n}"
    if let .axiomInfo _ := c then
      unless #[`propext,`Classical.choice,`Quot.sound].contains n do
        throwError "Unsupported axiom {n}"
    selected := selected.insert n c
  unless selected.size == wanted.size do throwError "Name resolution mismatch"
  let kernel ← (← mkEmptyEnvironment).toKernelEnv.replay selected
  for (n,_) in selected.toList do
    unless (kernel.find? n).isSome do throwError "Declaration missing after replay {n}"
  IO.println s!"Empty-kernel replay checked {selected.size} declarations"
