import FlowCut
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut seen : NameSet := {}
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut n : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some owner := mods[idx.toNat]? | continue
    unless owner == `Harmonic || owner == `Endpoint || owner == `Accepted || owner == `SparseCut || owner == `Threshold || (`Outer).isPrefixOf owner || (`Weighted).isPrefixOf owner || (`Source).isPrefixOf owner || (`Weak).isPrefixOf owner || (`Ram).isPrefixOf owner || (`Cost).isPrefixOf owner || owner == `Finite || owner == `Deadline || (`Directed).isPrefixOf owner || (`Repair).isPrefixOf owner do continue
    n := n+1
    counts := counts.insert owner (counts.getD owner 0 + 1)
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do throwError "Forbidden dependency {ax} via {name}"
      seen := seen.insert ax
  for m in mods do
    if m == `Harmonic || m == `Endpoint || m == `Accepted || m == `SparseCut || m == `Threshold || (`Outer).isPrefixOf m || (`Weighted).isPrefixOf m || (`Source).isPrefixOf m || ((`Weak).isPrefixOf m && m != `Weak) || (`Ram).isPrefixOf m || (`Cost).isPrefixOf m || m == `Finite || m == `Deadline || ((`Directed).isPrefixOf m && m != `Directed) || ((`Repair).isPrefixOf m && m != `Repair) then
      let some k := counts[m]? | throwError "Empty module {m}"
      logInfo m!"{m} {k}"
  unless counts.size == 369 do throwError "Unexpected module count {counts.size}"
  logInfo m!"Recursive dependency audit passed for {n} declarations. Axioms {seen.toList}"
#print axioms Directed.Accepted.restored
#print axioms Directed.Accepted.endpoints
#print axioms Directed.Accepted.lemma18
#print axioms Directed.Accepted.lemma17
#print axioms Directed.Accepted.zero_entry
#print axioms Directed.Accepted.no_hit
#print axioms Directed.Accepted.zero_epoch
#print axioms Directed.Accepted.zero_prefix
#print axioms Directed.Accepted.harmonic_le
#print axioms Directed.Accepted.integrate
#print axioms Directed.Accepted.threshold
#print axioms Directed.Accepted.sparse
#print axioms Directed.Accepted.harmonicThreshold
#print axioms Directed.Accepted.harmonic_subpoly
#print axioms Directed.Accepted.roundAt
#print axioms Directed.Accepted.corollary7
