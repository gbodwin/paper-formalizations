import Lean.Replay
import Lean
open Lean

/-- Replay the entire new subgraph at once, starting with only the
previously checked imports of the unchanged Greedy checkpoint and the Mathlib path graph import. -/
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `Greedy},{module := `Mathlib.Combinatorics.SimpleGraph.Hasse}] {} fun base => do
    Lean.withImportModules #[{module := `LongPath}] {} fun full => do
      let extra := full.allImportedModuleNames.filter fun m => !base.allImportedModuleNames.contains m
      IO.println s!"New modules ({extra.size}): {extra}"
      let expected : Array Name := #[`LongPath]
      unless extra.size == expected.size && expected.all extra.contains do throw <| IO.userError "Unexpected module set"
      let mut constants := {}
      let mut count := 0
      for (n,c) in full.constants.toList do
        if base.contains n then continue
        let some i := full.getModuleIdxFor? n | throw <| IO.userError s!"Missing module {n}"
        let some m := full.allImportedModuleNames[i.toNat]? | throw <| IO.userError "Bad index"
        unless extra.contains m do throw <| IO.userError s!"Unexpected {n} in {m}"
        constants := constants.insert n c
        count := count + 1
      IO.println s!"Replaying {count} new declarations together"
      unless count > 0 do throw <| IO.userError "Unexpected declaration set"
      discard <| base.toKernelEnv.replay constants
      IO.println "Joint kernel replay passed"
