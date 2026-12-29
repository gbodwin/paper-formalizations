import OpponentIndifference
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let root := `OpponentIndifference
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
  unless n == 17 && count > 0 do throwError "Unexpected module coverage {n}"
  logInfo m!"PASS  {count} declarations, including {proofs} theorem declarations in {n} modules"
  logInfo m!"Allowed axioms {allowed}"

#print axioms OpponentIndifference.Paper.theorem1
#print axioms OpponentIndifference.Paper.theorem2
#print axioms OpponentIndifference.Paper.corrected_theorem3
#print axioms OpponentIndifference.Paper.printed_theorem3_false
#print axioms OpponentIndifference.Paper.even_nontrivial_converse_false
#print axioms OpponentIndifference.Paper.printed_lemma14_false
#print axioms OpponentIndifference.System.theorem4
#print axioms OpponentIndifference.System.theorem5
#print axioms OpponentIndifference.System.theorem6
#print axioms OpponentIndifference.System.theorem7
#print axioms OpponentIndifference.System.theorem8
#print axioms OpponentIndifference.System.corollary1
#print axioms OpponentIndifference.System.corollary2
#print axioms OpponentIndifference.System.lemma14
#print axioms OpponentIndifference.lemma15
#print axioms OpponentIndifference.System.lemma16
#print axioms OpponentIndifference.System.lemma17
#print axioms OpponentIndifference.System.viable
#print axioms OpponentIndifference.System.elo_midpoint
#print axioms OpponentIndifference.System.clipped_midpoint
#print axioms OpponentIndifference.System.varying_stake
#print axioms OpponentIndifference.System.logistic_cap
#print axioms OpponentIndifference.System.global_calibration_impossible
#print axioms OpponentIndifference.System.spread_counterexample
#print axioms OpponentIndifference.System.spread_bound
#print axioms OpponentIndifference.System.affine_spread
#print axioms OpponentIndifference.System.flat_tail_band
#print axioms OpponentIndifference.System.arbitrary_flat
#print axioms OpponentIndifference.System.invalid_adjustment
#print axioms OpponentIndifference.System.shift_identity
#print axioms OpponentIndifference.System.shift_typo
#print axioms OpponentIndifference.System.pot_accounting
#print axioms OpponentIndifference.System.common_slope
#print axioms OpponentIndifference.System.overlap_step
#print axioms OpponentIndifference.System.positive_interval
#print axioms OpponentIndifference.System.diagonal_derivative
#print axioms OpponentIndifference.System.cauchy_scales
