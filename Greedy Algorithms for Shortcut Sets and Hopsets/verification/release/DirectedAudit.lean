import Dispatch
import Lean

open Lean
namespace InspectRoots

partial def inspect (env : Environment) (c : Name) : StateT NameSet IO Unit := do
  if (← get).contains c then return
  modify fun s => s.insert c
  let some info := env.find? c | throw <| IO.userError s!"Missing dependency {c}"
  let visit (e : Expr) := e.getUsedConstants.forM (inspect env)
  visit info.type
  match info with
  | .axiomInfo _ =>
    unless #[`propext,`Quot.sound,`Classical.choice].contains c do
      throw <| IO.userError s!"Unexpected axiom {c}"
    IO.println s!"AXIOM {c}"
  | .thmInfo d => visit d.value
  | .defnInfo d => visit d.value
  | .opaqueInfo d => visit d.value
  | .inductInfo d => d.ctors.forM (inspect env)
  | _ => pure ()

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let mut seen : NameSet := {}
  let mut count := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some m := mods[idx.toNat]? | continue
    unless m.getRoot == `GreedyShortcuts || m.getRoot == `LinearDistancePreservers ||
        m.getRoot == `MinCostFlow || m.getRoot == `WordRAM ||
        (m.getPrefix == .anonymous && m != `Init && m != `Lean && m != `Std &&
         m != `Mathlib && m != `Batteries && m != `Aesop && m != `Qq) do continue
    IO.println s!"ROOT {m} {name}"
    count := count + 1
    let (_,s) ← (inspect env name).run seen
    seen := s
  if count == 0 then throwError "No roots"
  IO.println s!"PASS {count} roots {seen.toList.length} recursive dependencies including roots"
end InspectRoots
#check ShortcutRAM.Components.lemma56
#print axioms ShortcutRAM.Components.adapter
#print axioms ShortcutRAM.Components.directed_almostLinear
#print axioms ShortcutRAM.Components.lemma56
