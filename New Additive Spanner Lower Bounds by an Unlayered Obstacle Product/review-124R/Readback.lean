import Unlayered
import Lean.Util.ForEachExpr

/- Supplementary check outside the candidate. Traverse the actual kernel terms without
   consulting the axiom cache or the project's dependency exporter. -/
open Lean
namespace Readback

def refs (d : ConstantInfo) : IO NameSet := do
  let deps ← IO.mkRef ({} : NameSet)
  let scan := fun (e : Expr) => e.forEach fun x => do
    match x with
    | .const n _ | .proj n .. => deps.modify fun s => s.insert n
    | _ => pure ()
  scan d.type
  match d.value? (allowOpaque := true) with
  | some v => scan v
  | none =>
    match d with
    | .inductInfo c => for n in c.ctors do deps.modify fun s => s.insert n
    | .recInfo c => for n in c.all do deps.modify fun s => s.insert n
    | .ctorInfo c => deps.modify fun s => s.insert c.name
    | _ => pure ()
  deps.get

run_cmd do
  let env ← getEnv
  let kernel := env.toKernelEnv
  let modules := env.allImportedModuleNames
  let origin := fun n => (env.getModuleIdxFor? n).map fun i => modules[i.toNat]!
  let project := fun n => ((origin n).map fun m => (`Unlayered).isPrefixOf m).getD false
  let blocked := fun n => (origin n == some `Unlayered.Forcing || origin n == some `Unlayered.Parameters)
  let mut queue := #[]
  for (n, _) in env.constants.toList do
    if project n then queue := queue.push n
  let count := queue.size
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut edges := #[]
  let mut outside := 0
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i+1
    if seen.contains n then continue
    seen := seen.insert n
    let some decl := kernel.find? n | throwError "Missing kernel constant {n}"
    if let .axiomInfo _ := decl then
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throwError "Additional axiom {n}"
      axioms := axioms.insert n
    let names ← refs decl
    let mut row := #[]
    for p in names do
      if !blocked n && blocked p then throwError "Unexpected dependency {n} → {p}"
      if project p then row := row.push p.toString
      if !seen.contains p then queue := queue.push p
    if project n then
      if !blocked n then outside := outside + 1
      let some mod := origin n | throwError "Unknown module {n}"
      edges := edges.push (String.intercalate "\t" (toString mod :: toString n :: (row.qsort (· < ·)).toList))
  unless count == 2328 && outside == 2240 do throwError "Project counts differ"
  let raw := String.intercalate "\n" (edges.qsort (· < ·)).toList ++ "\n"
  unless raw == (← IO.FS.readFile "evidence/dependencies.tsv") do throwError "Dependency table differs"
  IO.println s!"Project rows identical: {count}. Outside conditional modules: {outside}."
  IO.println s!"Reachable constants including imports: {seen.size}. No incoming edge to either conditional module from outside."
  IO.println s!"Axioms encountered: {axioms.toList}"
end Readback
