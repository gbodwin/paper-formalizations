import Clarifications
import Shapes
import Powers
import Compare
import Selection
import Lean.Util.CollectAxioms
open BBW
set_option autoImplicit false
#check Fig.tiedDiamond
#check Cycles.Undirected.largeApprox
#print axioms Fig.tiedDiamond
#print axioms Cycles.Undirected.largeApprox
open Lean
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if #[`Paths,`Weights,`DAG,`Chain,`Cycles,`Unique,`Directed,`Undirected,`Grid,`Boundary,`Growth,`Asymptotic,`Padding,`AllSizes,`Ties,`Printed,`Perturb,`Certificates,`Figure,`Split,`Models,`Compare,`Prose,`Systems,`Powers,`Details,`Selection,`Shapes,`Clarifications].contains name then
      modules := modules + 1
      for decl in data.constNames do
        let axs ← collectAxioms decl
        for a in axs do
          unless #[`propext,`Classical.choice,`Quot.sound].contains a do
            throwError "Unexpected axiom {a} in {decl}"
        count := count + 1
      logInfo m!"Audited {data.constNames.size} constants in {name}"
  unless modules == 29 && count > 0 do throwError "No declarations checked"
  logInfo m!"Recursive axiom audit passed for {count} declarations."
