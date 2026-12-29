import PublicGoods
import Lean.Util.CollectAxioms
set_option autoImplicit false
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut modules : Nat := 0
  let mut declarations : Array (Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.toList do
    let some j := env.getModuleIdxFor? n | continue
    let some moduleName := moduleNames[j.toNat]? | continue
    if (`PublicGoods).isPrefixOf moduleName then declarations := declarations.push (n, ci)
  for mod in moduleNames do
    if !(`PublicGoods).isPrefixOf mod then continue
    modules := modules + 1
    let mut count : Nat := 0
    let mut thms : Nat := 0
    let mut deps : NameSet := {}
    for (name, ci) in declarations do
      let some idx := env.getModuleIdxFor? name | continue
      if moduleNames[idx.toNat]? != some mod then continue
      if ci.isUnsafe || ci.isPartial then
        unless #[`PublicGoods.Economy.loop._unsafe_rec].contains name do
          throwError "unexpected unsafe declaration: {name}"
        logInfo m!"Compiler-generated recursion shim {name}, included in axiom traversal"
      if ci.isAxiom then throwError "project axiom {name}"
      if ci.isTheorem then thms := thms + 1
      count := count + 1
      for ax in (← Lean.collectAxioms name) do
        unless allowed.contains ax do throwError "Forbidden axiom {ax} via {name}"
        deps := deps.insert ax
    if count == 0 && mod != `PublicGoods then throwError "no declarations in {mod}"
    total := total + count
    logInfo m!"{mod} declarations {count}, theorems {thms}, recursive axioms {deps.toList}"
  if modules != 26 then throwError "Unexpected module count: {modules}"
  logInfo m!"PASS {modules} modules including index, {total} declarations"
#print axioms PublicGoods.Market.tax_iff_posted
#print axioms PublicGoods.Market.tax_iff_budget
#print axioms PublicGoods.Market.tax_iff_radial
#print axioms PublicGoods.Market.tax_iff_certified
#print axioms PublicGoods.Market.tax_iff_local
#print axioms PublicGoods.Market.localize
#print axioms PublicGoods.Market.orthant_iff_radial
#print axioms PublicGoods.Market.orthant_iff_certified
#print axioms PublicGoods.Market.Example.capped_market
#print axioms PublicGoods.Market.Example.cap_violates_radial
#print axioms PublicGoods.Market.Example.orthant_not_market
#print axioms PublicGoods.Market.Example.origin_not_market
#print axioms PublicGoods.Market.Example.certified_without_tax
