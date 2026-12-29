import Unlayered
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean in
run_cmd do
  let env ← getEnv
  let moduleOf := fun n => (env.getModuleIdxFor? n).map fun idx => env.allImportedModuleNames[idx.toNat]!
  let mut lines := #[]
  let mut records := #[]
  for (n,d) in env.constants.toList do
    let some m := moduleOf n | continue
    unless (`Unlayered).isPrefixOf m do continue
    let a ← Lean.collectAxioms n
    for ax in a do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "Rejected {ax} in {n}"
    let localRefs := d.getUsedConstantsAsSet.toList.filter fun k =>
      match moduleOf k with
      | some s => (`Unlayered).isPrefixOf s
      | none => false
    let refs := (localRefs.map Name.toString).toArray.qsort (· < ·)
    lines := lines.push (String.intercalate "\t" (m.toString :: n.toString :: refs.toList))
    records := records.push (String.intercalate "\t" [m.toString,n.toString,toString d.isTheorem,String.intercalate "," ((a.map Name.toString).qsort (· < ·)).toList])
  IO.FS.writeFile "reader-deps.tsv" (String.intercalate "\n" (lines.qsort (· < ·)).toList ++ "\n")
  IO.FS.writeFile "reader-axioms.tsv" (String.intercalate "\n" (records.qsort (· < ·)).toList ++ "\n")
