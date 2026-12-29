import Dispatch
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count : Nat := 0
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if mods[i.toNat]? == some `Dispatch then
        count := count + 1
        for ax in ← Lean.collectAxioms n do
          unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
  if count < 2 then throwError "Missing declarations"
  logInfo m!"Audited {count} Dispatch declarations"
#print axioms AuthorReview.fallback
#print axioms AuthorReview.attained_price
#check @AuthorReview.fallback
#check @AuthorReview.attained_price
