import Approved
import LeanChecker
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut core : Nat := 0
  let mut witness : Nat := 0
  let mut comparison : Nat := 0
  for (decl, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? decl then
      let some mod := names[idx.toNat]? | continue
      if mod == `Local18 then witness := witness + 1
      else if mod == `Approved then comparison := comparison + 1
      else if (`SubsetFT).isPrefixOf mod then core := core + 1
      else continue
      for ax in ← Lean.collectAxioms decl do
        unless allowed.contains ax do throwError "Disallowed {ax} in {decl}"
  unless core == 3603 && witness == 46 && comparison ≥ 2 do
    throwError "Unexpected counts {core}, {witness}, {comparison}"
  logInfo m!"Allowed axiom audit PASS {core} core + {witness} Local18 + {comparison} Approved"

#print axioms SubsetFT.Check18.witness
#print axioms SubsetFT.Check18.badRule
#print axioms SubsetFT.Compare26.growing
#print axioms SubsetFT.Compare26.fixed
#print axioms SubsetFT.Compare26.printedThreshold
#print axioms SubsetFT.Compare26.printedComparison

#eval do
  for m in #[`Local18, `Approved] do
    replayFromImports m
    IO.println s!"Replay PASS {m}"
