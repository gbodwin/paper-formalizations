import Lean
import Lean.Replay
open Lean

/-- Select every declaration by module of origin, then close recursively under
type, value, inductive block and quotient dependencies. -/
def replayExact (env : Environment) : IO Unit := do
  let names := env.allImportedModuleNames
  let origins : Array Name := #[`PolynomialVFT, `VFTSpanners, `Intervals, `Generate, `Ledger, `Weighted,
    `Universal, `Drop, `Mirror, `Transfer, `Freeze, `Empirical]
  let localModule := fun (m : Name) => origins.any (fun p => p.isPrefixOf m)
  let selected := names.filter localModule
  unless selected.size == 177 do throw <| IO.userError s!"unexpected module count {selected.size}"
  IO.println s!"selected {selected.size} modules"
  let mut todo : List Name := []
  let mut roots := 0
  for (n,info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if let some m := names[i.toNat]? then
        if localModule m then
          if info.isUnsafe || info.isPartial then
            unless n.getString! == "_unsafe_rec" do throw <| IO.userError s!"unexpected {n}"
            IO.println s!"compiler auxiliary outside kernel {n}"
            continue
          roots := roots + 1
          todo := n :: todo
  if roots == 0 then throw <| IO.userError "empty origin audit"
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  repeat
    let n::rest := todo | break
    todo := rest
    if cs.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unreplayable {n}"
    if ci.isAxiom then
      IO.println s!"axiom {n}"
      unless allowed.contains n do throw <| IO.userError s!"unexpected axiom {n}"
    cs := cs.insert n ci
    for d in ci.getUsedConstantsAsSet do todo := d :: todo
    match ci with
    | .inductInfo i => todo := i.all ++ todo
    | .quotInfo _ => todo := `Eq :: todo
    | _ => pure ()
  unless cs.contains `MediumPNT && cs.contains `PolynomialVFT.Weighted.sortedHop &&
    cs.contains `PolynomialVFT.Empirical.relative && cs.contains `PolynomialVFT.Universal.exact_family do throw <| IO.userError "required theorem missing"
  IO.println s!"roots {roots}, dependency closure {cs.size}"
  (← IO.getStdout).flush
  let fresh ← mkEmptyEnvironment
  let out ← fresh.toKernelEnv.replay cs
  for (n,ci) in cs.toList do
    let some ci' := out.find? n | throw <| IO.userError s!"missing replayed {n}"
    unless ci'.type == ci.type do throw <| IO.userError s!"changed type {n}"
  IO.println "PASS fresh exact kernel replay"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  withImportModules #[{module := `Release}] {} replayExact
