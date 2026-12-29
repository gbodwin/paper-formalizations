# Replaying the release

Use [claims.json](claims.json) to find theorem names and paths and [the source audit](../source-scope.md) for scope and proof repairs. The two manifests list each logical module, its path from the repository root, SHA-256 of the source, recorded object SHA-256 and build group. Shared files occur only once. The two imported libraries have different Lean versions. Always build each closure separately.

| Closure | Entry point | Environment |
|---|---|---|
| core | [ReleaseGreedy](core/ReleaseGreedy.lean) | Lean 4.34.0 and the repository's pinned mathlib |
| cover | [Dispatch](cover/Dispatch.lean) | Lean 4.35.0-rc3, pinned WordRAM and minimum-cost-flow statement |

The mathematical proof uses the actual maximizers. In particular [ActiveCubic](core/ActiveCubic.lean), [Link](core/Link.lean) and [PrintedScale](core/PrintedScale.lean) establish the original scoring result. [DenseRAM](core/DenseRAM.lean) covers concrete execution. Fixed-reference declarations in dependencies describe a different rule. The [progress guide](Progress.md) gives the new argument. [Examples](Examples.md) explains which statements needed correction.

## Commands

Run from a full checkout using Python 3.11 or newer and Lean from elan. The output paths must be new. The core needs the pinned mathlib objects. The cover needs a separate checkout of [MinCostFlowAlmostLinear](https://github.com/mahdi-jfri/MinCostFlowAlmostLinear/tree/ed429e34c6c83449d922cad76e1cb47f26d7c4bf) at ed429e34c6c83449d922cad76e1cb47f26d7c4bf, including its dependencies. Set FLOW to its absolute path. Its WordRam pin is 5e0efa9b01c6788c00b4e14df334179bd9aa7013. Use the named modules below to load the cited statement and the machine model. The large solver proof is not a prerequisite.

~~~bash
set -eu
release="$PWD/Greedy Algorithms for Shortcut Sets and Hopsets/verification/release"
python3 "$release/verify.py" core --sources
python3 "$release/verify.py" cover --sources
out=$(mktemp -d)
lake exe cache get
lake env python3 "$release/verify.py" core "$out/math"
(
  cd "$FLOW"
  test "$(git rev-parse HEAD)" = ed429e34c6c83449d922cad76e1cb47f26d7c4bf
  lake exe cache get
  lake build +MinCostFlow.Statement.Main +MinCostFlow.Statement.Problem \
    +MinCostFlow.DynSpanner.Program.DynSpannerZeroRange \
    +MinCostFlow.DynSpanner.Program.GraphTranslateProcs \
    +WordRAM.Link +WordRAM.Exec +WordRAM.Logic +WordRAM.Memory +WordRAM.Model +WordRAM.Module
  lake env python3 "$release/verify.py" cover "$out/runtime"
)
python3 -B "$release/check.py"
python3 -B "$release/witnesses.py"
~~~

The script checks the source hashes, traverses imports in dependency order and uses separate clean build paths. It disables automatic implicit variables and treats warnings as errors on the verification modules and audit files. Inherited base libraries retain their original warning policy and may emit linter warnings. Object fingerprints allow comparison with the recorded environments. A rebuilt object's hash can vary with build options. The acceptance tests are source integrity, successful compilation, all mapped declarations in the audit, the recursive axiom check and fresh kernel replay.

ReleaseAudit and DirectedAudit traverse the project declarations and their dependencies including opaque bodies. The allowed set is propext, Quot.sound and Classical.choice. The release checks use leanchecker --fresh on the entire imported environment. Repository CI covers the inherited default libraries and fixtures. These additional two checks are separate from that workflow.

The [16] premise is MinCostFlow.MinCostFlowStatement. GivenPreparedCoverHost, GivenRawCoverFirst and GivenNativeCover pass that proposition explicitly. The only compiled WordRAM stage is the native DAG host. The directed adapter and exact copy have their own RAM accounting. No implementation time for Lean simulation or single-binary compilation is claimed.
