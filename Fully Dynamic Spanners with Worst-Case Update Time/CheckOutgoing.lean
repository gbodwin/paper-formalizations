import Lean.Util.FoldConsts
import DoubleStar
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut checked : Array Name := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some m := modules[idx.toNat]? | continue
    unless (m == `Outgoing || m == `DoubleStar) do continue
    if !checked.contains m then checked := checked.push m
    count := count + 1
    for ax in (← Lean.collectAxioms n) do
      unless allowed.contains ax do throwError "bad dependency {ax} in {n}"
  unless count > 0 && checked.size == 2 do throwError "no declarations"
  logInfo m!"Checked {count} declarations in {checked}, allowed {allowed}"

/- Direct dependency traversal, independent of the collectAxioms extension cache. -/
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending : List Name := []
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some m := modules[idx.toNat]? | continue
    if (m == `Outgoing || m == `DoubleStar) then
      if ci.isUnsafe || ci.isPartial then
        unless !ci.isUnsafe && ci.isPartial && name.toString.endsWith "._unsafe_rec" do
          throwError "unrecognized non-kernel declaration {name} {ci.isUnsafe} {ci.isPartial} {name.toString.endsWith "._unsafe_rec"}"
        logInfo m!"auxiliary {name}"
      else pending := name :: pending
  let roots := pending.length
  if roots == 0 then throwError "no roots"
  let mut checked : NameSet := {}
  let mut foundational : NameSet := {}
  let mut count : Nat := 0
  repeat
    let n :: rest := pending | break
    pending := rest
    if checked.contains n then continue
    checked := checked.insert n
    count := count + 1
    let some c := env.checked.get.find? n | throwError "missing constant {n}"
    if c.isUnsafe || c.isPartial then throwError "unreplayed dependency {n}"
    if let .axiomInfo _ := c then
      unless allowed.contains n do throwError "unexpected assumption {n}"
      foundational := foundational.insert n
    pending := c.getUsedConstantsAsSet.toList ++ pending
  logInfo m!"Direct closure: {roots} roots, {count} visited, foundations {foundational.toList}"

#print axioms DynamicSpanners.Outgoing.repaired
#check @DynamicSpanners.Outgoing.repaired
#print axioms DynamicSpanners.Outgoing.no_bridge
#check @DynamicSpanners.Outgoing.no_bridge
#print axioms DynamicSpanners.Outgoing.miss
#check @DynamicSpanners.Outgoing.miss
#print axioms DynamicSpanners.Outgoing.disconnected
#check @DynamicSpanners.Outgoing.disconnected
#print axioms DynamicSpanners.Outgoing.obstruction
#check @DynamicSpanners.Outgoing.obstruction
