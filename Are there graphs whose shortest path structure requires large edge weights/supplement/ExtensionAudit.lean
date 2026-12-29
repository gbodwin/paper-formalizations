import Shapes
import Figure
import Powers
import Compare
import Details
import Selection
import Lean.Util.CollectAxioms
open BBW
set_option autoImplicit false
#check Fig.figure1
#print axioms Fig.figure1
#check Split.separation
#print axioms Split.separation
#check Extra.pointwise
#print axioms Extra.pointwise
#check Extra.pointwisePolynomial
#print axioms Extra.pointwisePolynomial
#check Extra.systemClasses
#print axioms Extra.systemClasses
#check Extra.singleton
#print axioms Extra.singleton
#check Extra.subsystem
#print axioms Extra.subsystem
#check Extra.complement
#print axioms Extra.complement
#check Extra.tieSelection
#print axioms Extra.tieSelection
#check Extra.chooseAPSP
#print axioms Extra.chooseAPSP
#check Extra.reachableCount
#print axioms Extra.reachableCount
#check Extra.commonDAG
#print axioms Extra.commonDAG
#check Extra.commonChain
#print axioms Extra.commonChain
#check Extra.commonDirected
#print axioms Extra.commonDirected
#check Extra.commonUndirected
#print axioms Extra.commonUndirected
#check Extra.fromAll
#print axioms Extra.fromAll
#check Extra.both17
#print axioms Extra.both17
#check Extra.both18
#print axioms Extra.both18
#check Extra.integerBound
#print axioms Extra.integerBound
#check Extra.Compare.footnote1
#print axioms Extra.Compare.footnote1
#check Extra.Compare.incomparable
#print axioms Extra.Compare.incomparable
#check Extra.transferUnique
#print axioms Extra.transferUnique
#check Extra.strictDoubles
#print axioms Extra.strictDoubles
#check Extra.normalize
#print axioms Extra.normalize
#check Cycles.Directed.footnote6
#print axioms Cycles.Directed.footnote6
#check Cycles.Undirected.noFree
#print axioms Cycles.Undirected.noFree
#check Cycles.Undirected.detour
#print axioms Cycles.Undirected.detour
#check Cycles.Undirected.large
#print axioms Cycles.Undirected.large
#check Grid.heavy
#print axioms Grid.heavy
#check Extra.topo
#check Extra.Pent.paths
#check Extra.Pent.existsBoth
#check Grid.stripsShape
open Lean
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if #[`Paths,`Weights,`DAG,`Chain,`Cycles,`Unique,`Directed,`Undirected,`Grid,`Boundary,`Growth,`Asymptotic,`Padding,`AllSizes,`Ties,`Printed,`Perturb,`Certificates,`Figure,`Split,`Models,`Compare,`Prose,`Systems,`Powers,`Details,`Selection,`Shapes].contains name then
      modules := modules + 1
      for decl in data.constNames do
        let axs ← collectAxioms decl
        for a in axs do
          unless #[`propext,`Classical.choice,`Quot.sound].contains a do
            throwError "Unexpected axiom {a} in {decl}"
        count := count + 1
      logInfo m!"Audited {data.constNames.size} constants in {name}"
  unless modules == 28 && count > 0 do throwError "No declarations checked"
  logInfo m!"Recursive axiom audit passed for {count} declarations."
