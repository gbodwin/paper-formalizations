#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
out=.lake/build/lib/lean
mkdir -p "$out/EpicFail"
if grep -nHE '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|sorryAx|ofReduceBool|run_tac|trustCompiler)\b|set_option[[:space:]]+(debug|linter)' EpicFail.lean EpicFail/*.lean; then
  exit 1
fi
echo 'Placeholder scan passed'
lean --version
mods=(Metric Greedy Cycles Blocking Lower Approx Cut Counterexample SmallCycles Common Meet Dispersion Count Clean Five Two Short Cloud Charges Incidence StretchThree WalkReview Appendix Core Arms SCUM OddBudget Bridge Reduction Projection Split OddReduction Exchange TrailBound Extension Legs LegCount Spine Forced Positions MeetCover GeneralMeets GeneralOdd Search DoubleCut Solver PathBridge Executable AlgorithmTwo Probe Complexity AllPaths AllMeets AllThree Unoriented Wrapup PeelBlocks Support Normalization BaselineLower Moore BaselineUpper RealPowers Statements RemainingStatements Polynomial PolyOdd PolyReview UnorderedBlocks Wenger GirthSix FreeFive Boundary FreeRange ListSearch ListSolve ListBuild Ram Peeling ChainReading WeightChoice Average Rounded Pack PackGirth LongLegs LegRatio LongFamily NoUniform Segments Splice FourSearch FourCost FixedWeights)
for m in "${mods[@]}"; do
  echo "Compiling EpicFail.$m"
  lean -DautoImplicit=false -DwarningAsError=true -o "$out/EpicFail/$m.olean" "EpicFail/$m.lean"
done
test "$(find EpicFail -name '*.lean' | wc -l)" = "${#mods[@]}"
lean -DautoImplicit=false -DwarningAsError=true -o "$out/EpicFail.olean" EpicFail.lean
lean -DautoImplicit=false -DwarningAsError=true Audit.lean
log=$(mktemp)
LEAN_NUM_THREADS=1 leanchecker -v EpicFail | tee "$log"
for m in "${mods[@]}"; do grep -Fxq "replaying EpicFail.$m" "$log"; done
grep -Fxq "replaying EpicFail" "$log"
echo 'PASS'
