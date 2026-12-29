import TapeResults
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.allImportedModuleNames
  let ok : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`Game,`Boards,`Moves,`Hex,`Poset,`Examples,`Circuit,`Program,`Serialize,`Generate,`Machine,`Width,`Promise,`StrategyStealing,`DFS,`PosetSpace,`Evaluate,`Subsets,`MakerSpace,`Upper,`BitTape,`BitEval,`BitProgram,`BitHard,`Nested,`Poison,`Completeness,`Six,`Counterexample,`Storage,`Banks,`Packed,`Repair,`Minimal,`Domain,`Readback,`Fidelity,`Results,`Unique,`Stream,`Crossing,`Separate,`CompleteHex,`Control,`Sheet,`Sweep,`Probe,`Lower,`Count,`Lookup,`Fetch,`BinaryOps,`Expr,`Translate,`LinkTape,`FrontTape,`SingleTape,`TapeResults]
  let mut counts : Array Nat := Array.replicate modules.size 0
  let mut total : Nat := 0
  let mut seen : Array Name := #[]
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := names[idx.toNat]? | continue
    let some i := modules.idxOf? mod | continue
    if ci.isUnsafe then throwError "Unsafe declaration {name}"
    if ci.isAxiom then throwError "New axiom {name}"
    counts := counts.modify i (·+1)
    total := total + 1
    for ax in (← collectAxioms name) do
      unless ok.contains ax do throwError "Forbidden axiom {ax} in {name}"
      unless seen.contains ax do seen := seen.push ax
  for mod in modules, count in counts do
    unless count > 0 do throwError "No declarations from {mod}"
    logInfo m!"{mod} {count}"
  logInfo m!"All {total} project declarations passed. Recursive axioms {seen}"

#print axioms Steal.Hex.theorem11
#print axioms Steal.Chomp.theorem12
#print axioms Steal.lemma23
#print axioms Steal.lemma24
#print axioms Steal.lemma25
#print axioms Steal.Hex.theorem15
#print axioms Steal.Order.theorem18
#print axioms Steal.Code.smm_hard
#print axioms Steal.Code.mp_hard
#check Steal.Code.smm_hard
#check Steal.Code.mp_hard
#check Steal.Hex.theorem15
#check Steal.Order.theorem18
#check Steal.Chomp.theorem12

#print axioms Steal.Six.witness
#check Steal.Six.witness
#print axioms Steal.Six.noExchange
#check Steal.Six.noExchange
#print axioms Steal.corrected13
#check Steal.corrected13
#print axioms Steal.dualExchange
#check Steal.dualExchange
#print axioms Steal.repairedDrawFree
#check Steal.repairedDrawFree
#print axioms Steal.Chomp.literal12
#check Steal.Chomp.literal12
#print axioms Steal.Chomp.literalCounterexample
#check Steal.Chomp.literalCounterexample
#print axioms Steal.Compute.maker_space
#check Steal.Compute.maker_space
#print axioms Steal.Code.Tapes.equivalent
#check Steal.Code.Tapes.equivalent
#print axioms Steal.Code.Tapes.restricted
#check Steal.Code.Tapes.restricted
#print axioms Steal.Code.complete15
#check Steal.Code.complete15
#print axioms Steal.Code.complete18
#check Steal.Code.complete18
#print axioms Steal.Storage.upper15
#print axioms Steal.Storage.upper18
#print axioms Steal.Storage.main15
#print axioms Steal.Storage.main18
#check Steal.Storage.main15
#check Steal.Storage.main18
#check Steal.Storage.polynomialBits

#print axioms Steal.Family.Iso.forward
#check Steal.Family.Iso.forward

#print axioms Steal.Family.Iso.square_iff
#check Steal.Family.Iso.square_iff

#print axioms Steal.Family.Iso.involution
#check Steal.Family.Iso.involution

#print axioms Steal.Family.Iso.repaired
#check Steal.Family.Iso.repaired

#print axioms Steal.Family.Iso.opening
#check Steal.Family.Iso.opening

#print axioms Steal.Six.sameSyntax
#check Steal.Six.sameSyntax

#print axioms Steal.Six.missing
#check Steal.Six.missing

#print axioms Steal.Six.failedAt
#check Steal.Six.failedAt

#print axioms Steal.Six.sharp
#check Steal.Six.sharp

#print axioms Steal.Code.Readback.roundTrip
#check Steal.Code.Readback.roundTrip

#print axioms Steal.Code.Readback.generalFaithful
#check Steal.Code.Readback.generalFaithful

#print axioms Steal.Code.Readback.smmFaithful
#check Steal.Code.Readback.smmFaithful

#print axioms Steal.Code.Readback.mpFaithful
#check Steal.Code.Readback.mpFaithful

#print axioms Steal.Code.General.upper
#check Steal.Code.General.upper

#print axioms Steal.Code.hardness15
#check Steal.Code.hardness15

#print axioms Steal.Code.hardness18
#check Steal.Code.hardness18

#print axioms Steal.blueReply
#check Steal.blueReply

#print axioms Steal.redReply
#check Steal.redReply

#print axioms Steal.Order.allMoves
#check Steal.Order.allMoves

#print axioms Steal.redCellReply
#check Steal.redCellReply

#print axioms Steal.redUnique
#check Steal.redUnique

#print axioms Steal.Hex.uniqueToken
#check Steal.Hex.uniqueToken

#print axioms Steal.Code.Stream.front
#check Steal.Code.Stream.front

#print axioms Steal.Code.Stream.rightBudget
#check Steal.Code.Stream.rightBudget

#print axioms Steal.Code.Stream.scanBound
#check Steal.Code.Stream.scanBound

#print axioms Steal.Code.Stream.agrees
#check Steal.Code.Stream.agrees

#print axioms Steal.Code.Stream.bitsOnly
#check Steal.Code.Stream.bitsOnly

#print axioms Steal.Code.Stream.theorem15
#check Steal.Code.Stream.theorem15

#print axioms Steal.Code.Stream.theorem18
#check Steal.Code.Stream.theorem18

#print axioms Steal.Hex.Parity.impossible
#check Steal.Hex.Parity.impossible

#print axioms Steal.Hex.Parity.existsCross
#check Steal.Hex.Parity.existsCross

#print axioms Steal.Hex.Parity.potential
#check Steal.Hex.Parity.potential

#print axioms Steal.Hex.Parity.disjoint
#check Steal.Hex.Parity.disjoint

#print axioms Steal.Hex.Parity.crossing
#check Steal.Hex.Parity.crossing

#print axioms Steal.Hex.emptyBoard
#check Steal.Hex.emptyBoard

#print axioms Steal.Hex.exactOpening
#check Steal.Hex.exactOpening

#print axioms Steal.Code.Stream.main15
#check Steal.Code.Stream.main15

#print axioms Steal.Code.Stream.main18
#check Steal.Code.Stream.main18

#print axioms Steal.Single.compile
#check Steal.Single.compile

#print axioms Steal.Single.Run.lowered
#check Steal.Single.Run.lowered

#print axioms Steal.Single.Prefix.pair
#check Steal.Single.Prefix.pair

#print axioms Steal.Single.exprOK
#check Steal.Single.exprOK

#print axioms Steal.Single.buildOK
#check Steal.Single.buildOK

#print axioms Steal.Single.finiteAlphabet
#check Steal.Single.finiteAlphabet

#print axioms Steal.Single.chart_ok
#check Steal.Single.chart_ok

#print axioms Steal.Single.front
#check Steal.Single.front

#print axioms Steal.Single.simulation
#check Steal.Single.simulation

#print axioms Steal.Single.uniqueOutput
#check Steal.Single.uniqueOutput

#print axioms Steal.Single.transfer
#check Steal.Single.transfer

#print axioms Steal.Single.theorem15
#check Steal.Single.theorem15

#print axioms Steal.Single.theorem18
#check Steal.Single.theorem18
