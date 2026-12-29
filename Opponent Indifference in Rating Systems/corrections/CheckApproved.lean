import Approved
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let root := `Approved
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut proofs : Nat := 0
  let mut byMod : NameMap Nat := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some m := mods[idx.toNat]? | continue
    unless root.isPrefixOf m do continue
    count := count + 1
    byMod := byMod.insert m (byMod.find? m |>.getD 0 |>.add 1)
    if info.isUnsafe then throwError "Unsafe declaration {name}"
    if let .axiomInfo _ := info then throwError "Project axiom {name}"
    if let .thmInfo _ := info then proofs := proofs + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Disallowed axiom {ax} in {name}"
  let mut n : Nat := 0
  for m in mods do
    if root.isPrefixOf m then
      n := n + 1
      let num := (byMod.find? m).getD 0
      if m != root && num == 0 then throwError "Empty module {m}"
      logInfo m!"{m}  {num} declarations"
  unless n == 1 && count > 0 do throwError "Unexpected module coverage {n}"
  logInfo m!"PASS  {count} declarations, including {proofs} theorem declarations in {n} modules"
  logInfo m!"Allowed axioms {allowed}"

#print axioms Approved.whole_line
#print axioms Approved.realized_interval
#print axioms Approved.affine_bound
#print axioms Approved.linear_on_witness
#print axioms Approved.sharp_affine
