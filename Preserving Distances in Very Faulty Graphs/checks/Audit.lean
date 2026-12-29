import Switch
import Lean.Util.CollectAxioms

/-! Audit all declarations by defining module, including private/generated
ones and declarations whose namespace differs from their defining module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`VeryFaulty, `Auxiliary, `Conclusions, `Detour, `Ledger, `Ties, `Obstacle, `Density, `Switch] do
    let mut count : Nat := 0
    for (name, _) in env.constants.toList do
      let fromProject := match env.getModuleIdxFor? name with
        | some idx => match moduleNames[idx.toNat]? with
          | some moduleName => root.isPrefixOf moduleName
          | none => false
        | none => false
      if fromProject then
        count := count + 1
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Disallowed axiom {ax} in {name}"
    if count == 0 then
      throwError "No declarations found for {root}; the audit did not run"
    logInfo m!"Axiom audit passed: {count} declarations defined in {root} modules; allowed axioms: {allowed}"

#print axioms VeryFaulty.Weighted.theorem41
#print axioms VeryFaulty.Weighted.pairwise
#print axioms VeryFaulty.theorem43
#print axioms VeryFaulty.theorem44_edges
#print axioms VeryFaulty.theorem44_bits
#print axioms VeryFaulty.Weighted.Directed.upper
#print axioms VeryFaulty.Weighted.Directed.lemma46
#print axioms VeryFaulty.Unit.theorem31
#print axioms VeryFaulty.Unit.theoremB9
#print axioms VeryFaulty.Unit.theorem34_transfer
#print axioms VeryFaulty.Unit.theorem35_transfer
#print axioms VeryFaulty.Unit.theorem36_transfer
#print axioms VeryFaulty.Source.theorem21
#print axioms VeryFaulty.Source.theorem28
#print axioms VeryFaulty.Source.randomized21
#print axioms VeryFaulty.Source.randomized28
#print axioms VeryFaulty.Weighted.Directed.directed_lower
#print axioms VeryFaulty.Unit.rate34
#print axioms VeryFaulty.Unit.rate35
#print axioms VeryFaulty.Unit.rate36
#print axioms VeryFaulty.Diagnostics.Zero.counterexample
#print axioms VeryFaulty.Diagnostics.Diamond.counterexample
#print axioms VeryFaulty.Diagnostics.Ownership.counterexample
#print axioms VeryFaulty.Source.lemma22_scans
#print axioms VeryFaulty.Source.full21
#print axioms VeryFaulty.Source.full28
#print axioms VeryFaulty.Unit.lemmaB1
#print axioms VeryFaulty.Unit.Comb.height_exact
#print axioms VeryFaulty.Weighted.lemma42_pos
#print axioms VeryFaulty.Diagnostics.Diamond.real_choices
#print axioms VeryFaulty.Diagnostics.Diamond.blocked
#print axioms VeryFaulty.Diagnostics.Diamond.repaired_branch
#print axioms VeryFaulty.Diagnostics.Zero.zero42
#print axioms VeryFaulty.Diagnostics.Zero.secondary
#print axioms VeryFaulty.Diagnostics.Ownership.interaction
#print axioms VeryFaulty.Unit.Ownership.iff_code
#print axioms VeryFaulty.Unit.Ownership.inner
#print axioms VeryFaulty.Unit.thin
#print axioms VeryFaulty.Unit.thin_code
#print axioms VeryFaulty.Unit.selection36
#print axioms VeryFaulty.Unit.selection_rate
#print axioms VeryFaulty.Unit.Subdivision.full_b8
#print axioms VeryFaulty.Unit.Subdivision.dimensions
#print axioms VeryFaulty.Unit.Subdivision.scope_b8
#print axioms VeryFaulty.Unit.family34
#print axioms VeryFaulty.Unit.family35
#print axioms VeryFaulty.Unit.unbounded35
#print axioms VeryFaulty.Unit.probes36
#print axioms VeryFaulty.probes44
#print axioms VeryFaulty.Unit.Corridor.extend
#print axioms VeryFaulty.Unit.Tracks.route
#print axioms VeryFaulty.Unit.Tracks.far
#print axioms VeryFaulty.Unit.Tracks.code
#print axioms VeryFaulty.Unit.Parabola.tracks
#print axioms VeryFaulty.Unit.Tracks.total
#print axioms VeryFaulty.Unit.OracleFamily.concrete
#print axioms VeryFaulty.Unit.OracleFamily.extend
#print axioms VeryFaulty.Unit.OracleFamily.theorem36
#check VeryFaulty.Unit.OracleFamily.theorem36
#print axioms VeryFaulty.Unit.Tangent.blocked
#print axioms VeryFaulty.Unit.Tangent.inner
#print axioms VeryFaulty.Unit.Matching.build
#print axioms VeryFaulty.Unit.Bundle.shield
#print axioms VeryFaulty.Unit.Tracks.rich
#print axioms VeryFaulty.Unit.theorem35
#print axioms VeryFaulty.Unit.theorem34
#check VeryFaulty.Unit.theorem35
#check VeryFaulty.Unit.theorem34
#print axioms VeryFaulty.Unit.Appendix.Core.hard_pad
#print axioms VeryFaulty.Unit.Appendix.Core.prune
#print axioms VeryFaulty.Unit.Appendix.lemmaB3
#print axioms VeryFaulty.Unit.Appendix.lemmaB6
#print axioms VeryFaulty.Unit.Appendix.sparse_failure
#print axioms VeryFaulty.Unit.Appendix.supply34
#print axioms VeryFaulty.Unit.Appendix.supply35
#check VeryFaulty.Unit.Appendix.lemmaB3
#check VeryFaulty.Unit.Appendix.lemmaB6
#print VeryFaulty.Unit.Appendix.Core.Conditions
#print VeryFaulty.Unit.Appendix.Core.Miss
#check VeryFaulty.Unit.Appendix.sparse_failure
#check VeryFaulty.Unit.Appendix.supply34
#check VeryFaulty.Unit.Appendix.supply35

#print axioms VeryFaulty.Unit.Tradeoff.linear_error
#check VeryFaulty.Unit.Tradeoff.linear_error

#print axioms VeryFaulty.Digits.directed_edges
#check VeryFaulty.Digits.directed_edges

#print axioms VeryFaulty.Digits.bound
#check VeryFaulty.Digits.bound

#print axioms VeryFaulty.Digits.read
#check VeryFaulty.Digits.read

#print axioms VeryFaulty.Digits.square_states
#check VeryFaulty.Digits.square_states

#print axioms VeryFaulty.Digits.linear_states
#check VeryFaulty.Digits.linear_states

#print axioms VeryFaulty.Digits.charge
#check VeryFaulty.Digits.charge

#print axioms VeryFaulty.Weighted.Records.one_fault
#check VeryFaulty.Weighted.Records.one_fault

#print axioms VeryFaulty.Detour.unique_step
#check VeryFaulty.Detour.unique_step

#print axioms VeryFaulty.Detour.trace_score
#check VeryFaulty.Detour.trace_score

#print axioms VeryFaulty.Detour.price
#check VeryFaulty.Detour.price

#print axioms VeryFaulty.Detour.pay
#check VeryFaulty.Detour.pay

#print axioms VeryFaulty.Detour.advance
#check VeryFaulty.Detour.advance

#print axioms VeryFaulty.Detour.barrier
#check VeryFaulty.Detour.barrier

#print axioms VeryFaulty.Detour.budget
#check VeryFaulty.Detour.budget

#print axioms VeryFaulty.Detour.available
#check VeryFaulty.Detour.available

#print axioms VeryFaulty.Detour.witness
#check VeryFaulty.Detour.witness

#print axioms VeryFaulty.Detour.force
#check VeryFaulty.Detour.force

#print axioms VeryFaulty.Detour.lower
#check VeryFaulty.Detour.lower

#print axioms VeryFaulty.Detour.family
#check VeryFaulty.Detour.family

#print axioms VeryFaulty.Detour.at_scale
#check VeryFaulty.Detour.at_scale

#print axioms VeryFaulty.Detour.no_linear
#check VeryFaulty.Detour.no_linear

#print VeryFaulty.Detour.Preserves
#print VeryFaulty.Detour.Arc

#print axioms VeryFaulty.Detour.repaired
#check VeryFaulty.Detour.repaired

#print axioms VeryFaulty.Unit.Identify.lemmaB4
#check VeryFaulty.Unit.Identify.lemmaB4

#print axioms VeryFaulty.Unit.Identify.lemmaB7
#check VeryFaulty.Unit.Identify.lemmaB7

#print axioms VeryFaulty.Unit.Identify.lemmaB7_all
#check VeryFaulty.Unit.Identify.lemmaB7_all

#print axioms VeryFaulty.Unit.Identify.count
#check VeryFaulty.Unit.Identify.count

#print axioms VeryFaulty.Unit.Identify.shield
#check VeryFaulty.Unit.Identify.shield

#print axioms VeryFaulty.Unit.Identify.transfer
#check VeryFaulty.Unit.Identify.transfer

#print axioms VeryFaulty.Unit.Identify.exact
#check VeryFaulty.Unit.Identify.exact

#print axioms VeryFaulty.Unit.Identify.build
#check VeryFaulty.Unit.Identify.build

#print axioms VeryFaulty.Unit.Identify.viaB3
#check VeryFaulty.Unit.Identify.viaB3

#print axioms VeryFaulty.Unit.Identify.viaB6
#check VeryFaulty.Unit.Identify.viaB6

#print axioms VeryFaulty.Unit.Identify.additive
#check VeryFaulty.Unit.Identify.additive

#print axioms VeryFaulty.Unit.Identify.Greedy.overwrite
#check VeryFaulty.Unit.Identify.Greedy.overwrite

#print axioms VeryFaulty.Unit.Identify.Greedy.finish
#check VeryFaulty.Unit.Identify.Greedy.finish

#print axioms VeryFaulty.Unit.Identify.Greedy.invariant
#check VeryFaulty.Unit.Identify.Greedy.invariant

#print axioms VeryFaulty.Unit.Identify.Greedy.complete
#check VeryFaulty.Unit.Identify.Greedy.complete

#print axioms VeryFaulty.Source.Tie.lex
#check VeryFaulty.Source.Tie.lex

#print axioms VeryFaulty.Source.Tie.ordered
#check VeryFaulty.Source.Tie.ordered

#print axioms VeryFaulty.Source.Tie.unchanged
#check VeryFaulty.Source.Tie.unchanged

#print axioms VeryFaulty.Source.Tie.same_suffix
#check VeryFaulty.Source.Tie.same_suffix

#print axioms VeryFaulty.Source.Tie.long
#check VeryFaulty.Source.Tie.long

#print axioms VeryFaulty.Source.Tie.with_sample
#check VeryFaulty.Source.Tie.with_sample

#print axioms VeryFaulty.Source.Tie.run_correct
#check VeryFaulty.Source.Tie.run_correct

#print axioms VeryFaulty.Source.Tie.randomized21
#check VeryFaulty.Source.Tie.randomized21

#print axioms VeryFaulty.Source.Tie.lemma24
#check VeryFaulty.Source.Tie.lemma24

#print axioms VeryFaulty.Source.Tie.last_mem
#check VeryFaulty.Source.Tie.last_mem

#print axioms VeryFaulty.Source.Tie.same_output
#check VeryFaulty.Source.Tie.same_output

#print axioms VeryFaulty.Unit.AB.unique
#check VeryFaulty.Unit.AB.unique

#print axioms VeryFaulty.Unit.AB.survives
#check VeryFaulty.Unit.AB.survives

#print axioms VeryFaulty.Unit.AB.missing
#check VeryFaulty.Unit.AB.missing

#print axioms VeryFaulty.Unit.AB.disjoint
#check VeryFaulty.Unit.AB.disjoint

#print axioms VeryFaulty.Unit.AB.exact_pruning
#check VeryFaulty.Unit.AB.exact_pruning

#print axioms VeryFaulty.Unit.AB.repaired
#check VeryFaulty.Unit.AB.repaired

#print axioms VeryFaulty.Unit.AB.distinct
#check VeryFaulty.Unit.AB.distinct

#print axioms VeryFaulty.Unit.AB.double
#check VeryFaulty.Unit.AB.double

#print axioms VeryFaulty.Unit.AB.lower
#check VeryFaulty.Unit.AB.lower

#print axioms VeryFaulty.Unit.AB.glue
#check VeryFaulty.Unit.AB.glue

#print axioms VeryFaulty.Unit.AB.rates
#check VeryFaulty.Unit.AB.rates

#print axioms VeryFaulty.Unit.AB.premise
#check VeryFaulty.Unit.AB.premise

#print axioms VeryFaulty.Unit.AB.instance36
#check VeryFaulty.Unit.AB.instance36

#print axioms VeryFaulty.Unit.AB.theorem36
#check VeryFaulty.Unit.AB.theorem36

#print axioms VeryFaulty.Unit.Density.eliminate
#check VeryFaulty.Unit.Density.eliminate

#print axioms VeryFaulty.Unit.Density.bound
#check VeryFaulty.Unit.Density.bound

#print axioms VeryFaulty.Unit.Density.density
#check VeryFaulty.Unit.Density.density

#print axioms VeryFaulty.Unit.Density.rigid
#check VeryFaulty.Unit.Density.rigid

#print axioms VeryFaulty.Unit.Density.sphereBound
#check VeryFaulty.Unit.Density.sphereBound

#print axioms VeryFaulty.Unit.Density.productBound
#check VeryFaulty.Unit.Density.productBound

#print axioms VeryFaulty.Unit.Density.loss
#check VeryFaulty.Unit.Density.loss

#print axioms VeryFaulty.Unit.Density.obstruction
#check VeryFaulty.Unit.Density.obstruction

#print axioms VeryFaulty.Unit.Density.active
#check VeryFaulty.Unit.Density.active

#print axioms VeryFaulty.Unit.Density.gridDim
#check VeryFaulty.Unit.Density.gridDim

#print axioms VeryFaulty.Unit.Density.fixed
#check VeryFaulty.Unit.Density.fixed

#print axioms VeryFaulty.Unit.Density.template
#check VeryFaulty.Unit.Density.template

#print axioms VeryFaulty.Unit.Density.sequenceLoss
#check VeryFaulty.Unit.Density.sequenceLoss

#print axioms VeryFaulty.Unit.Density.Scalar.pack_line
#check VeryFaulty.Unit.Density.Scalar.pack_line

#print axioms VeryFaulty.Unit.Density.Scalar.pack_inj
#check VeryFaulty.Unit.Density.Scalar.pack_inj

#print axioms VeryFaulty.Unit.Density.Scalar.recover_digits
#check VeryFaulty.Unit.Density.Scalar.recover_digits

#print axioms VeryFaulty.Unit.Density.Scalar.noOverflow
#check VeryFaulty.Unit.Density.Scalar.noOverflow

#print axioms VeryFaulty.Unit.Density.Scalar.massClone
#check VeryFaulty.Unit.Density.Scalar.massClone

#print axioms VeryFaulty.Unit.Density.Scalar.scalarBound
#check VeryFaulty.Unit.Density.Scalar.scalarBound

#print axioms VeryFaulty.Unit.Density.Scalar.encoded
#check VeryFaulty.Unit.Density.Scalar.encoded

#print axioms VeryFaulty.Unit.Switch.lemmaB8
#print axioms VeryFaulty.Unit.Switch.test1902
#check VeryFaulty.Unit.Switch.lemmaB8
#print VeryFaulty.Unit.Switch.Realizes
#print VeryFaulty.Unit.Code
