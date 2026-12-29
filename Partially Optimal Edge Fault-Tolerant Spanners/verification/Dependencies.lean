import PartialEFT
import Lean.Util.FoldConsts

/- Independent inspection of the local dependency graph, including proof bodies.
   The module list is copied from the preceding ledger checkpoint. -/
open Lean in
run_cmd do
  let previous : Array Name := #[
    `PartialEFT.Actions,
    `PartialEFT.Algorithms,
    `PartialEFT.Apartment,
    `PartialEFT.Apex,
    `PartialEFT.Bands,
    `PartialEFT.Basic,
    `PartialEFT.Budget,
    `PartialEFT.Chamber,
    `PartialEFT.Checks,
    `PartialEFT.Complexity,
    `PartialEFT.Cone,
    `PartialEFT.Coordinates,
    `PartialEFT.Costed,
    `PartialEFT.Cubic,
    `PartialEFT.Density,
    `PartialEFT.Direction,
    `PartialEFT.Dispersion,
    `PartialEFT.Driver,
    `PartialEFT.ExactOrder,
    `PartialEFT.Exponents,
    `PartialEFT.Extract,
    `PartialEFT.Filtration,
    `PartialEFT.Full,
    `PartialEFT.Galleries,
    `PartialEFT.Greedy,
    `PartialEFT.Height,
    `PartialEFT.Hop,
    `PartialEFT.Joint,
    `PartialEFT.Layer,
    `PartialEFT.LeftPanel,
    `PartialEFT.Levels,
    `PartialEFT.Lifts,
    `PartialEFT.Lower,
    `PartialEFT.Main,
    `PartialEFT.Meter,
    `PartialEFT.Normalize,
    `PartialEFT.Octagon,
    `PartialEFT.OctagonFamily,
    `PartialEFT.Orbit,
    `PartialEFT.Order,
    `PartialEFT.Overview,
    `PartialEFT.Ovoid,
    `PartialEFT.Padding,
    `PartialEFT.Panel,
    `PartialEFT.Parity,
    `PartialEFT.Peaks,
    `PartialEFT.Pencil,
    `PartialEFT.Regular,
    `PartialEFT.Relations,
    `PartialEFT.RightPanel,
    `PartialEFT.Rooted,
    `PartialEFT.Run,
    `PartialEFT.Sampling,
    `PartialEFT.Seal,
    `PartialEFT.Sharp,
    `PartialEFT.Stabilizer,
    `PartialEFT.Star,
    `PartialEFT.Structural,
    `PartialEFT.Torus,
    `PartialEFT.Transitive,
    `PartialEFT.Transport,
    `PartialEFT.Twist,
    `PartialEFT.Unconditional,
    `PartialEFT.VertexAside,
    `PartialEFT.Weak,
    `PartialEFT.WilsonOps,
    `PartialEFT.Words]
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let mut old : Nat := 0
  let mut project : NameSet := {}
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some m := modules[idx.toNat]? | continue
    if (`PartialEFT).isPrefixOf m then
      project := project.insert n
      if previous.contains m then old := old + 1
  unless old == 1932 do throwError "Previous module count mismatch {old}"
  logInfo m!"PASS {old} declarations in the previous {previous.size} modules"
  let required := #[`PartialEFT.Suzuki.Return.stabilizer, `PartialEFT.Suzuki.Return.right_factor,
    `PartialEFT.Suzuki.Return.left_factor, `PartialEFT.Suzuki.Return.family,
    `PartialEFT.Suzuki.Return.verified, `PartialEFT.Incidence.order_data,
    `PartialEFT.Suzuki.Wilson.Data.apartment, `PartialEFT.Suzuki.Return.equations,
    `PartialEFT.Suzuki.Return.inverse_table, `PartialEFT.Suzuki.Return.preserve,
    `PartialEFT.Suzuki.Return.char_twist, `PartialEFT.Suzuki.Return.same]
  for root in #[`PartialEFT.Incidence.theoremB2, `PartialEFT.Incidence.lower21,
      `PartialEFT.Incidence.budget21, `PartialEFT.Suzuki.Return.exact_lower,
      `PartialEFT.Incidence.sharpB1, `PartialEFT.Incidence.sharp21,
      `PartialEFT.Structural.seven, `PartialEFT.Graph.same_scan, `PartialEFT.Graph.triangle_survives,
      `PartialEFT.Structural.vertex_implication, `PartialEFT.Structural.implication,
      `PartialEFT.Graph.both_split, `PartialEFT.Graph.both, `PartialEFT.Incidence.quartic] do
    unless project.contains root do throwError "Missing theorem {root}"
    let mut reached : NameSet := {}
    let mut frontier : Array Name := #[root]
    for _ in [:project.toList.length] do
      if frontier.isEmpty then break
      let mut next : Array Name := #[]
      for node in frontier do
        if reached.contains node then continue
        reached := reached.insert node
        let some decl := env.find? node | throwError "Missing declaration {node}"
        for dep in decl.getUsedConstantsAsSet do
          if project.contains dep && !reached.contains dep then next := next.push dep
      frontier := next
    let geometric := !#[`PartialEFT.Graph.same_scan, `PartialEFT.Graph.triangle_survives,
      `PartialEFT.Structural.vertex_implication, `PartialEFT.Structural.implication,
      `PartialEFT.Graph.both_split, `PartialEFT.Graph.both, `PartialEFT.Incidence.quartic].contains root
    if root == `PartialEFT.Graph.both_split || root == `PartialEFT.Graph.both then
      let split := root == `PartialEFT.Graph.both_split
      for n in #[`PartialEFT.Graph.Simple.trail,
          `PartialEFT.Graph.Projects.subcycle,
          `PartialEFT.Graph.Projects.strong,
          `PartialEFT.Graph.handshake,
          `PartialEFT.Graph.new_stars,
          `PartialEFT.Graph.Splits.projects,
          `PartialEFT.Graph.large_limit,
          `PartialEFT.Graph.increases,
          `PartialEFT.Graph.terminate,
          `PartialEFT.Graph.degree_normalization,
          `PartialEFT.Graph.color_fibers,
          `PartialEFT.Graph.total_drawn,
          `PartialEFT.Graph.delete_charge,
          `PartialEFT.Graph.remaining_iff,
          `PartialEFT.Graph.census_le,
          `PartialEFT.Graph.alpha_bound,
          `PartialEFT.Graph.three_mean,
          `PartialEFT.Graph.two_mean,
          `PartialEFT.Graph.lemma44_direct,
          `PartialEFT.Graph.direct_combine,
          `PartialEFT.Graph.prune_both,
          `PartialEFT.Graph.split_arithmetic,
          `PartialEFT.Graph.theorem41_split] do
        unless reached.contains n == split do throwError "Unexpected splitting dependency {root} {n}"
      for n in #[`PartialEFT.Graph.theorem41, `PartialEFT.Graph.prune,
          `PartialEFT.Graph.lemma44, `PartialEFT.Graph.expectation] do
        unless reached.contains n != split do throwError "Unexpected alternative dependency {root} {n}"
      for n in #[`PartialEFT.Meter.execute_value, `PartialEFT.Meter.execute_cost,
          `PartialEFT.Meter.degree_six, `PartialEFT.Graph.correctness,
          `PartialEFT.Graph.lemma46, `PartialEFT.Graph.lemma43_bound] do
        unless reached.contains n do throwError "Missing common dependency {root} {n}"
      logInfo m!"PASS {root} uses splitting and exact rational sampling = {split}, shared execution and dispersion verified"
    if root == `PartialEFT.Structural.seven then
      for n in #[`PartialEFT.Structural.implication, `PartialEFT.Structural.hard_seven,
          `PartialEFT.Structural.attained, `PartialEFT.Incidence.all_orders,
          `PartialEFT.Structural.Hypothesis] do
        unless reached.contains n do throwError "Missing dependency {root} {n}"
    if root == `PartialEFT.Graph.same_scan then
      for n in #[`PartialEFT.Graph.prefix_bound, `PartialEFT.Graph.overview_iff,
          `PartialEFT.Graph.exact_spec] do
        unless reached.contains n do throwError "Missing dependency {root} {n}"
    if root == `PartialEFT.Incidence.sharpB1 || root == `PartialEFT.Incidence.sharp21 then
      for n in #[`PartialEFT.Incidence.capacity, `PartialEFT.Incidence.small_order,
          `PartialEFT.Suzuki.Return.exact_lower, `PartialEFT.Incidence.saturated,
          `PartialEFT.linear_term] do
        unless reached.contains n do throwError "Missing dependency {root} {n}"
    for n in required do
      unless reached.contains n == geometric do throwError "Unexpected dependency status {root} {n}"
    for i in [:64] do
      let checkName := Name.str `PartialEFT.Suzuki.Return ("seal" ++ toString (i*16))
      unless reached.contains checkName == geometric do throwError "Unexpected dependency status {root} {checkName}"
    for n in #[`PartialEFT.Suzuki.Wilson.from_lifts,`PartialEFT.Suzuki.Compatible] do
      if reached.contains n then throwError "Unexpected dependence {root} {n}"
    logInfo m!"PASS {root}, certificate and both factors required = {geometric}, optional route absent"
